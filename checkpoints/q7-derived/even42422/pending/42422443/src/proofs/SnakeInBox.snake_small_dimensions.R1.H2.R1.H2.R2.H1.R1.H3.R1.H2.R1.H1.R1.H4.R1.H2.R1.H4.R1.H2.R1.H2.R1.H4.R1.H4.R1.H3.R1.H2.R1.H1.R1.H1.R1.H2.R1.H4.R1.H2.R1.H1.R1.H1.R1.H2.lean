import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s30648 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 7305757431078695960632) (lf 57349)) (node (lf 6509830173) (lf 11275567132) (lf 6509830173) (lf 6509830173)) (node (lf 6241787973) (lf 909804096918732812) (lf 6241787973) (lf 6241787973)) (node (lf 16443662515) (lf 76971182948364) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731907719) (lf 1376291) (lf 1062960569982255178) (lf 9731907719)) (node (lf 15906201741) (lf 102265856458810) (lf 15906201741) (lf 15906201741)) (node (lf 14832803989) (lf 12818645028) (lf 14832803989) (lf 14832803989)) (node (lf 16980599003) (lf 81370840170516) (lf 16980599003) (lf 16980599003))) (node (node (lf 82209907429036952849055752) (lf 92368640606224) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653869361651925142) (lf 116560715481146) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553297944732) (lf 1098983324385181746) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034785) (lf 101162049536036) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107389979) (lf 1134992876326060056) (lf 6107389979) (lf 6107389979)) (node (lf 1581121) (lf 8855401042256591503444) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 129749620613200) (lf 7315742795) (lf 7315742795)) (node (lf 3211569) (lf 882798992432857130) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3277173) (lf 909828286778523704) (lf 1335443)) (node (lf 1400995) (lf 116558702215196) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929432590) (lf 860280997248581652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664576213) (lf 828739302619283468) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13624254603) (lf 1116988376039227438) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122137102) (lf 116559507619924) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8120885333) (lf 1004413778718703654) (lf 8120885333) (lf 8120885333)) (node (lf 139105067245805) (lf 8707709960891962720276) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1220755) (lf 963862688898400272) (lf 1220755) (lf 1220755)) (node (lf 136351858475176) (lf 131955220676686) (lf 136351858475176) (lf 136351858475176)) (node (lf 876647) (lf 1004411581708681284) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 129749620490276) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569877) (lf 954858784151683096) (lf 51131384569877) (lf 51131384569877)) (node (lf 1613893) (lf 1135039055815114848) (lf 1613893) (lf 1613893)) (node (lf 68727060930661) (lf 134148204068959) (lf 68727060930661) (lf 68727060930661)) (node (lf 3375425) (lf 990889780730806320) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 92369916657680) (lf 891816085681651772) (lf 10000375941)) (node (lf 100616656707719) (lf 963856088607408156) (lf 100616656707719) (lf 100616656707719)) (node (lf 6510223377) (lf 105013293219860) (lf 6510223377) (lf 6510223377)) (node (lf 7986667575) (lf 990868890010124300) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321394720901) (lf 16912449603) (lf 86321394720901) (lf 86321394720901)) (node (lf 1369155862660497424) (lf 1135043456814514296) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 16846135515) (lf 1004423674591936554) (lf 16846135515) (lf 16846135515)) (node (lf 9445872513900345000124) (lf 1098959680724140052) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 117108525670547) (lf 136349106503696) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150620029098) (lf 16107044960) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852597349) (lf 1098986069003329604) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 882796793409601574) (lf 3326229) (lf 3326229))) (node (node (lf 121508719730837) (lf 16912449560) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023109831) (lf 891817738707189768) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194343) (lf 828737101985349640) (lf 16175194343) (lf 16175194343)) (node (lf 3293515) (lf 909834881834975280) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355786375) (lf 105564055535640) (lf 107759119499332) (lf 13355786375)) (node (lf 1400875) (lf 1135002774884286510) (lf 1400875) (lf 1400875)) (node (lf 133055269994642) (lf 12818186276) (lf 133055269994642) (lf 133055269994642)) (node (lf 8121032761) (lf 7231871355800711905300) (lf 8121032761) (lf 8121032761))) (node (node (lf 13892706443) (lf 113260637192270) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 8855401021365870575662) (lf 1499191) (lf 1499191)) (node (lf 53332555767837) (lf 122610311200816) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056439) (lf 101158828245028) (lf 2056439) (lf 2056439))) (node (node (lf 12282159239) (lf 9150548910053085855760) (lf 12282159239) (lf 12282159239)) (node (lf 16980091067) (lf 1116998268757999680) (lf 16980091067) (lf 16980091067)) (node (lf 7986798663) (lf 111057050402890) (lf 7986798663) (lf 7986798663)) (node (lf 3309861) (lf 882798990016774186) (lf 3309861) (lf 3309861))) (node (node (lf 1319055) (lf 1080980466318344216) (lf 1319055) (lf 1319055)) (node (lf 129206509461643) (lf 105012755988492) (lf 129206509461643) (lf 129206509461643)) (node (lf 111225898279995991998988336) (lf 8707773004689676255240) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3490139) (lf 129749620490288) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548869) (lf 3342697) (lf 7453367412465659838520) (lf 548869)) (node (lf 4362346513) (lf 981877088213221404) (lf 4362346513) (lf 4362346513)) (node (lf 6241787917) (lf 990868890211549196) (lf 6241787917) (lf 6241787917)) (node (lf 16846315699) (lf 7231889365801174908940) (lf 16846315699) (lf 16846315699))) (node (node (lf 11342520453) (lf 105564391891008) (lf 1062960569982451786) (lf 11342520453)) (node (lf 15839084684) (lf 927847087629516864) (lf 15839084684) (lf 15839084684)) (node (lf 134705007206597) (lf 134153237332004) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846250203) (lf 7231952420594004721684) (lf 16846250203) (lf 16846250203))) (node (node (lf 720655664502898824) (lf 963849490866044944) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558553) (lf 131953878499386) (lf 35737953558553) (lf 35737953558553)) (node (lf 794719) (lf 105015709139000) (lf 794719) (lf 794719)) (node (lf 8657838145) (lf 909834881834975268) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698127515) (lf 102265856147480) (lf 14698127515) (lf 14698127515)) (node (lf 96718788228421268019740704) (lf 1080980466318442580) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040960235) (lf 120959097700444) (lf 16040960235) (lf 16040960235)) (node (lf 3277107) (lf 909820590197129258) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 101162049732664) (lf 1409359877)) (node (lf 1315106069256880132) (lf 131951865233436) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1071978770998051014) (lf 860285395295158292) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104664461525) (lf 9002839847275296391180) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13624369291) (lf 12886237248) (lf 13624369291) (lf 13624369291)) (node (lf 131403384971407) (lf 117659019247702) (lf 131403384971407) (lf 131403384971407)) (node (lf 8120885273) (lf 1004423674323501094) (lf 8120885273) (lf 8120885273)) (node (lf 139105067180221) (lf 8117450179329202356244) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1269907) (lf 95667175669776) (lf 1269907) (lf 1269907)) (node (lf 33539064487979) (lf 14227865684) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 107764957970500) (lf 1925349) (lf 1925349)) (node (lf 3260681) (lf 7453250308979743342630) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663781805736280076) (lf 1116988373152940056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125358554259588) (lf 12818645087) (lf 125358554259588) (lf 125358554259588)) (node (lf 16175177963) (lf 666607514862911496) (lf 16175177963) (lf 16175177963)) (node (lf 3506497) (lf 909828284765110320) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1006706695) (lf 927831143100301328) (lf 990895278289190972) (lf 1006706695)) (node (lf 127005338427527) (lf 1116978477548699676) (lf 127005338427527) (lf 127005338427527)) (node (lf 14698602709) (lf 1004423673115541524) (lf 14698602709) (lf 14698602709)) (node (lf 16712130743) (lf 990868890815528972) (lf 16712130743) (lf 16712130743))) (node (node (lf 702640716170477700) (lf 1080963977066709046) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289668611578869858322) (lf 116559910174766) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16846119067) (lf 105015977410608) (lf 16846119067) (lf 16846119067)) (node (lf 1056879) (lf 1062930883168501780) (lf 1056879) (lf 1056879))) (node (node (lf 116558702747794) (lf 7896071233846752313360) (lf 116558702747794) (lf 116558702747794)) (node (lf 1548349) (lf 138554572243056) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 1004413780866187334) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 891803991053746214) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615939732) (lf 954868679756480536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13289160840) (lf 74773166686216) (lf 13289160840) (lf 13289160840)) (node (lf 16040943791) (lf 74773770403848) (lf 16040943791) (lf 16040943791)) (node (lf 3457359) (lf 1062957271447273520) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355901063) (lf 136350381572120) (lf 8707854102468317904964) (lf 13355901063)) (node (lf 10994736881380318601250) (lf 13825802318) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6241820741) (lf 107764957872164) (lf 6241820741) (lf 6241820741)) (node (lf 1153058410315284664) (lf 9002758786880050085908) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7600842263877932630150) (lf 1080980469741125716) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424767508503) (lf 1135002771931267118) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389369941) (lf 134153237332016) (lf 8389369941) (lf 8389369941)) (node (lf 2023663) (lf 111055640854564) (lf 2023663) (lf 2023663))) (node (node (lf 13745439023113) (lf 9150666003643397701648) (lf 13745439023113) (lf 13745439023113)) (node (lf 139101174472861) (lf 8043735292514105196622) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577781959) (lf 111057654505546) (lf 16577781959) (lf 16577781959)) (node (lf 3227943) (lf 6936777505910978658346) (lf 3227943) (lf 3227943))) (node (node (lf 1269903) (lf 1080981565829988376) (lf 1269903) (lf 1269903)) (node (lf 128657491845258) (lf 860280996711710732) (lf 128657491845258) (lf 128657491845258)) (node (lf 16175186156) (lf 1098953083654373384) (lf 16175186156) (lf 16175186156)) (node (lf 3408225) (lf 1098999263142838320) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 8707746009480191049784) (lf 1106053)) (node (lf 12953329821) (lf 1134999475544096796) (lf 12953329821) (lf 12953329821)) (node (lf 7315431437) (lf 122604942589964) (lf 7315431437) (lf 7315431437)) (node (lf 68727597867109) (lf 909804095509233676) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 2885787659) (lf 131952670957680) (lf 1062970465587003472) (lf 2885787659)) (node (lf 1433647) (lf 1080969474960392256) (lf 1433647) (lf 1433647)) (node (lf 1098999269653250196) (lf 1004400584578973734) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2072701) (lf 828743702276407316) (lf 2072701) (lf 2072701))) (node (node (lf 87970662154376) (lf 85771570872336) (lf 87970662154376) (lf 87970662154376)) (node (lf 1405189058262908952) (lf 116561118134336) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1827035) (lf 1098983324787834936) (lf 1827035) (lf 1827035)) (node (lf 17249018097) (lf 1062957271447273508) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698111115) (lf 119858042454040) (lf 14698111115) (lf 14698111115)) (node (lf 869299194305118368) (lf 981902372954128470) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040943819) (lf 1062970465587028060) (lf 16040943819) (lf 16040943819)) (node (lf 3506487) (lf 93465468338218) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 8707854095871248138296) (lf 2483134469)) (node (lf 30239724199943) (lf 9297978754052024352796) (lf 30239724199943) (lf 30239724199943)) (node (lf 8781650092016033906830) (lf 882786897200971796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117027414004498644) (lf 8117450174931155845132) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 15944059559947) (lf 1335392) (lf 15944059559947) (lf 15944059559947)) (node (lf 1071961176664227982) (lf 119858042503258) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120967193) (lf 1098983323579875366) (lf 8120967193) (lf 8120967193)) (node (lf 141304224653533) (lf 8707754996888236507156) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15944596496389) (lf 9150368766067990708240) (lf 15944596496389) (lf 15944596496389)) (node (lf 32439015923739) (lf 14362083414) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 990899676537126980) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 91266444820518) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230797) (lf 12885426200) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736546106338197510) (lf 860268901815189512) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980484325) (lf 8707529810309797806088) (lf 16980484325) (lf 16980484325)) (node (lf 3195205) (lf 1062950674377408560) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617368583) (lf 89619862126608) (lf 9003002003250161090620) (lf 2617368583)) (node (lf 8486322021408760414342) (lf 819750800967778350) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698586259) (lf 1062930883168428052) (lf 14698586259) (lf 14698586259)) (node (lf 16577781943) (lf 81367081975828) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154255887) (lf 1080966176089964602) (lf 3154255887) (lf 3154255887)) (node (lf 133603213631667) (lf 138550143057966) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057755) (lf 108864469516336) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007711) (lf 882796790993436708) (lf 1007711) (lf 1007711))) (node (node (lf 1237015) (lf 9298023783451228373008) (lf 1237015) (lf 1237015)) (node (lf 68723839311901) (lf 9150666024534118629430) (lf 68723839311901) (lf 68723839311901)) (node (lf 6778560549) (lf 990900782491205702) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 990883183661285414) (lf 3440927) (lf 3440927))) (node (node (lf 270351) (lf 1116998268757737496) (lf 270351) (lf 270351)) (node (lf 1663051) (lf 105012488110088) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 7231952413996934955016) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539287) (lf 990900775847247920) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13745036271623) (lf 837759151358033948) (lf 909835981749305414) (lf 13745036271623)) (node (lf 11745452171) (lf 1376352) (lf 11745452171) (lf 11745452171)) (node (lf 5704818709) (lf 111063492804644) (lf 5704818709) (lf 5704818709)) (node (lf 140754200461496) (lf 765693305882492948) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 26939175837705) (lf 119857706958938) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407757334) (lf 105565330604086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 105181121531399715726983196) (lf 891810589130145842) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1958079) (lf 129749620228132) (lf 1958079) (lf 1958079))) (node (node (lf 1677893641) (lf 10469212184) (lf 1677893641) (lf 1677893641)) (node (lf 532543) (lf 8855401038958056620110) (lf 532543) (lf 532543)) (node (lf 66528037642341) (lf 1062972121162809418) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244331) (lf 7453313361573549899818) (lf 3244331) (lf 3244331))) (node (node (lf 1564823) (lf 1117012562409111576) (lf 1564823) (lf 1564823)) (node (lf 7315529803) (lf 860288693293219852) (lf 7315529803) (lf 7315529803)) (node (lf 1990771) (lf 666609713886167052) (lf 1990771) (lf 1990771)) (node (lf 3514795) (lf 828760193340211250) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 8117459206319666413624) (lf 1138823)) (node (lf 319523) (lf 100066027552796) (lf 319523) (lf 319523)) (node (lf 12249124504285802430476) (lf 1098955282677751820) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 13724936101522781798484) (lf 1098955282677366796) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5033517067) (lf 11678277678) (lf 1099008059235991632) (lf 5033517067)) (node (lf 25841409253391) (lf 113260972736590) (lf 25841409253391) (lf 25841409253391)) (node (lf 16577650887) (lf 1004410480183771174) (lf 16577650887) (lf 16577650887)) (node (lf 68727329235005) (lf 7305757411287486660628) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3422773267) (lf 11275468816) (lf 3422773267) (lf 3422773267)) (node (lf 136902151184553) (lf 131954281152576) (lf 136902151184553) (lf 136902151184553)) (node (lf 106390194929471084095471648) (lf 990896933999181884) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3162371) (lf 111057654333476) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 138549740404760) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231119008) (lf 9150666042126304673878) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772246187) (lf 129755190755432) (lf 15772246187) (lf 15772246187)) (node (lf 3506491) (lf 9003074050948594499626) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 7453367414664683094076) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 927827291588378652) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 62128917192783) (lf 1004411578487455764) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 909804095912099852) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887580933094851559428) (lf 16644333688) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 62125695688721) (lf 136350717116512) (lf 62125695688721) (lf 62125695688721)) (node (lf 67626206978123) (lf 882810541734133802) (lf 67626206978123) (lf 67626206978123)) (node (lf 139104664395965) (lf 9002920916466635718676) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10182981046451145187346) (lf 105562780467216) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 94905178124558541550600218) (lf 14630518874) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990819) (lf 122608700686404) (lf 1990819) (lf 1990819)) (node (lf 3490065) (lf 846767994779959334) (lf 3490065) (lf 3490065))) (node (node (lf 103914654638221) (lf 14630469656) (lf 103914654638221) (lf 103914654638221)) (node (lf 15503843527) (lf 1004393985495842824) (lf 15503843527) (lf 15503843527)) (node (lf 7584211023) (lf 74772159692808) (lf 7584211023) (lf 7584211023)) (node (lf 3162439) (lf 103359462211632) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 95668450738200) (lf 8117477227315245695044) (lf 4765048839)) (node (lf 12349415590) (lf 963865989043896366) (lf 12349415590) (lf 12349415590)) (node (lf 16309215379) (lf 105014500835364) (lf 16309215379) (lf 16309215379)) (node (lf 66528440295481) (lf 1062930883167944724) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 9731956871) (lf 1080969474624847936) (lf 9731956871) (lf 9731956871)) (node (lf 1089973376620322978) (lf 9150449847353957941294) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6241869853) (lf 5369225264) (lf 6241869853) (lf 6241869853)) (node (lf 2105591) (lf 909820588183601188) (lf 2105591) (lf 2105591))) (node (node (lf 3691175955) (lf 9150512881256066826256) (lf 3691175955) (lf 3691175955)) (node (lf 12953559227) (lf 963875879816708160) (lf 12953559227) (lf 12953559227)) (node (lf 134156258156740) (lf 1062958376529264710) (lf 134156258156740) (lf 134156258156740)) (node (lf 3178789) (lf 8707854085975643488294) (lf 3178789) (lf 3178789))) (node (node (lf 188431) (lf 1117005965339246616) (lf 188431) (lf 188431)) (node (lf 7181393995) (lf 1098983321566609416) (lf 7181393995) (lf 7181393995)) (node (lf 62129722499121) (lf 8707691939896383438856) (lf 62129722499121) (lf 62129722499121)) (node (lf 3342681) (lf 111057654333488) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1188963496369373188) (lf 89620667432988) (lf 1062958370958999622) (lf 1188963496369373188)) (node (lf 15771984011) (lf 864791195288076342) (lf 15771984011) (lf 15771984011)) (node (lf 64327672045589) (lf 6375997476) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255332411) (lf 882786895388868628) (lf 8255332411) (lf 8255332411))) (node (node (lf 44533509398537) (lf 138549404860512) (lf 44533509398537) (lf 44533509398537)) (node (lf 101717107859607) (lf 136351656640566) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053717661) (lf 122607492530226) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067569) (lf 882806686598234148) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269787) (lf 963856087935844376) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 1117005965339394126) (lf 1581247) (lf 1581247)) (node (lf 1621361843598311524) (lf 122610311200848) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3359023) (lf 8117414162626811232298) (lf 3359023) (lf 3359023))) (node (node (lf 1318945) (lf 1117024657037197336) (lf 1318945) (lf 1318945)) (node (lf 5033730061) (lf 891817738975625228) (lf 5033730061) (lf 5033730061)) (node (lf 8255332403) (lf 666609717644263436) (lf 8255332403) (lf 8255332403)) (node (lf 3228003) (lf 8707773027779420438578) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 90117) (lf 3228009) (lf 846777890384609336) (lf 90117)) (node (lf 2214797329) (lf 864783497901375516) (lf 2214797329) (lf 2214797329)) (node (lf 7315529797) (lf 1004413776973873164) (lf 7315529797) (lf 7315529797)) (node (lf 2023667) (lf 76972793561100) (lf 2023667) (lf 2023667))) (node (node (lf 11342520455) (lf 1376419) (lf 1098989367538090058) (lf 11342520455)) (node (lf 15906349197) (lf 1080966176425508922) (lf 15906349197) (lf 15906349197)) (node (lf 16443416773) (lf 6980100132) (lf 16443416773) (lf 16443416773)) (node (lf 16980598971) (lf 1062930883168043028) (lf 16980598971) (lf 16980598971))) (node (node (lf 79724190736521) (lf 783705503086870544) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651826838) (lf 117660227125306) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135028616763703452) (lf 882810542673657912) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658034753) (lf 1062950674377408548) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361555) (lf 95668786282520) (lf 10537361555) (lf 10537361555)) (node (lf 35738222010417) (lf 9150548947436481200212) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315742763) (lf 129757338239056) (lf 7315742763) (lf 7315742763)) (node (lf 3244337) (lf 8707746001783609655338) (lf 3244337) (lf 3244337)))) (node (node (node (lf 729663413244969092) (lf 3309941) (lf 8707773031077955321912) (lf 729663413244969092)) (node (lf 1466531) (lf 117658213859356) (lf 1466531) (lf 1466531)) (node (lf 131405532717255) (lf 1004396185324437524) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028069) (lf 8117396131735627300876) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11476787339) (lf 12214255651) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 1080980470076670036) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5839167513) (lf 105014501179430) (lf 5839167513) (lf 5839167513)) (node (lf 139105067245789) (lf 9002857866071852417044) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12013723795) (lf 92368641196048) (lf 12013723795) (lf 12013723795)) (node (lf 1116998273120780456) (lf 136353267253326) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942183) (lf 909834889686761540) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 134148203872292) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569869) (lf 963865983540641816) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940565910645915652) (lf 1135043453861691488) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584194661) (lf 1099008059235991647) (lf 7584194661) (lf 7584194661)) (node (lf 3408193) (lf 1062947375842476080) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 10939924496) (lf 909830484191166524) (lf 13221601413)) (node (lf 127005875314855) (lf 981870487116922908) (lf 127005875314855) (lf 127005875314855)) (node (lf 7583965201) (lf 81370236452884) (lf 7583965201) (lf 7583965201)) (node (lf 16712130803) (lf 76972793921548) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731940485) (lf 864791194952532022) (lf 9731940485) (lf 9731940485)) (node (lf 1369155863667154960) (lf 100067235512366) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 14832853147) (lf 105014769811498) (lf 14832853147) (lf 14832853147)) (node (lf 9445872513899808129212) (lf 990873288862040084) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 117108525670533) (lf 138548129792016) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150620029082) (lf 16643981408) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258181) (lf 1099000917779185732) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 8707745999584586399782) (lf 3424537) (lf 3424537))) (node (node (lf 121508719730829) (lf 1080963973643681816) (lf 121508719730829) (lf 121508719730829)) (node (lf 1035945575865442438) (lf 1004411577682149384) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175194319) (lf 882780298319101960) (lf 16175194319) (lf 16175194319)) (node (lf 3391821) (lf 107757508788272) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208351879) (lf 117658683621400) (lf 1062957271447371844) (lf 11208351879)) (node (lf 32438747488267) (lf 12215189558) (lf 32438747488267) (lf 32438747488267)) (node (lf 133055538430098) (lf 105015306240036) (lf 133055538430098) (lf 133055538430098)) (node (lf 136905775554745) (lf 7453232284685629177876) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11745222791) (lf 1080977171206242382) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 9150548926545760272430) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389402717) (lf 12818645040) (lf 8389402717) (lf 8389402717)) (node (lf 2056431) (lf 103358119936036) (lf 2056431) (lf 2056431))) (node (node (lf 14429642887) (lf 1080943082923098128) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021021) (lf 1135012667535917120) (lf 139100906021021) (lf 139100906021021)) (node (lf 6912794663) (lf 122609103142986) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 909820588183650346) (lf 3326245) (lf 3326245))) (node (node (lf 1564833) (lf 1117009263874179096) (lf 1564833) (lf 1564833)) (node (lf 128657491869899) (lf 76972189581324) (lf 128657491869899) (lf 128657491869899)) (node (lf 111225898279995991730552880) (lf 990866690986868744) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3293533) (lf 134148203872304) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 90119) (lf 3178861) (lf 882806687403638840) (lf 90119)) (node (lf 6509830161) (lf 92369446502428) (lf 6509830161) (lf 6509830161)) (node (lf 7315529741) (lf 1004423672578670604) (lf 7315529741) (lf 7315529741)) (node (lf 1990835) (lf 828739301008605196) (lf 1990835) (lf 1990835))) (node (node (lf 11342585993) (lf 113260973285454) (lf 1098989367538286666) (lf 11342585993)) (node (lf 129754989936780) (lf 954868685393788992) (lf 129754989936780) (lf 129754989936780)) (node (lf 121510330671253) (lf 105014500917286) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846250171) (lf 7453313349478921994260) (lf 16846250171) (lf 16846250171))) (node (node (lf 79724123619464) (lf 79171279847440) (lf 79724123619464) (lf 79724123619464)) (node (lf 66524816023607) (lf 136351925076026) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 105015709335608) (lf 778331) (lf 778331)) (node (lf 17249050873) (lf 107757508788260) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550627475) (lf 105564391079960) (lf 12550627475) (lf 12550627475)) (node (lf 106115557171361) (lf 1117009263874277460) (lf 106115557171361) (lf 106115557171361)) (node (lf 16846266603) (lf 120953259155548) (lf 16846266603) (lf 16846266603)) (node (lf 3309875) (lf 8707773023381373927466) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 1062950674377605176) (lf 2483101701)) (node (lf 1315106069256880132) (lf 136349911810076) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 999912930287337614) (lf 1004400583371014164) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9298276040563618513108) (lf 846753701128798220) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13624500363) (lf 14227767331) (lf 13624500363) (lf 13624500363)) (node (lf 855780147877691534) (lf 1080981569588297814) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8120967253) (lf 105014501376038) (lf 8120967253) (lf 8120967253)) (node (lf 141304224719085) (lf 8707745989688981749780) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1466515) (lf 7822203192758487072784) (lf 1466515) (lf 1466515)) (node (lf 67624059232307) (lf 131955623329876) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990885) (lf 107758515519556) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 846767993437683750) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 1135002771930857496) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 129755190755423) (lf 1630279) (lf 1630279)) (node (lf 16980484331) (lf 6936642379230459625480) (lf 16980484331) (lf 16980484331)) (node (lf 3522881) (lf 101160438923312) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1543577607) (lf 954852740864573456) (lf 103361072988220) (lf 1543577607)) (node (lf 6715398561535624495238) (lf 9298239962830412316700) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16309215445) (lf 105013293416468) (lf 16309215445) (lf 16309215445)) (node (lf 16577880279) (lf 8707854071681992327180) (lf 16577880279) (lf 16577880279))) (node (node (lf 1171471) (lf 864793393975787578) (lf 1171471) (lf 1171471)) (node (lf 11289920813158002606098) (lf 11677728814) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029609626) (lf 107756703440944) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 1098959680724336660) (lf 1056863) (lf 1056863))) (node (node (lf 116558232961156) (lf 864770299735310352) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738222026781) (lf 138555109113976) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693605) (lf 108864469598278) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 8707755006783841157158) (lf 3522845) (lf 3522845))) (node (node (lf 8117414157133615939724) (lf 963875879145439256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13289160840) (lf 990896930509520904) (lf 13289160840) (lf 13289160840)) (node (lf 16040911055) (lf 1062924286098276360) (lf 16040911055) (lf 16040911055)) (node (lf 3490127) (lf 1098986069003108400) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13356032135) (lf 92369916755996) (lf 9003002007648207601732) (lf 13356032135)) (node (lf 10994736874783047434250) (lf 14228455508) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7852499029) (lf 107758515421220) (lf 7852499029) (lf 7852499029)) (node (lf 1153058410315284664) (lf 765693303735009300) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1187857) (lf 117658683703382) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 9150666020136072118318) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820701) (lf 134148203995184) (lf 6241820701) (lf 6241820701)) (node (lf 2023647) (lf 5369102372) (lf 2023647) (lf 2023647))) (node (node (lf 31337759301641) (lf 9298239956233342550032) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980091037) (lf 954876377143345230) (lf 16980091037) (lf 16980091037)) (node (lf 16577781927) (lf 122609103339594) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 7453286339975785627690) (lf 3309863) (lf 3309863))) (node (node (lf 1564827) (lf 1117010363385823256) (lf 1564827) (lf 1564827)) (node (lf 1053962173398212746) (lf 105012756086796) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140753663541484) (lf 990866691792273416) (lf 140753663541484) (lf 140753663541484)) (node (lf 3440993) (lf 129749620686896) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 9002893914660080746552) (lf 1138821)) (node (lf 12953329809) (lf 95667980976156) (lf 12953329809) (lf 12953329809)) (node (lf 7315628045) (lf 1062954524816015372) (lf 7315628045) (lf 7315628045)) (node (lf 112434676557187077582389332) (lf 76971183046668) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5033271307) (lf 136350717468792) (lf 1098999263142838352) (lf 5033271307)) (node (lf 26941189349415) (lf 1116998271979421760) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761367) (lf 860288695038050342) (lf 1761367) (lf 1761367)) (node (lf 70926889558125) (lf 8707691946493453205524) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1204243) (lf 702640713149677584) (lf 1204243) (lf 1204243)) (node (lf 106115288719529) (lf 117660629778496) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827031) (lf 882810542942093372) (lf 1827031) (lf 1827031)) (node (lf 17249018049) (lf 1098986069003108388) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698373275) (lf 11275075608) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231151800) (lf 1080981565830070358) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943787) (lf 1062972122370768988) (lf 16040943787) (lf 16040943787)) (node (lf 3522871) (lf 1062942977796210730) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 9003002001051137835064) (lf 4630618117)) (node (lf 56628540203047) (lf 7822257242551085383708) (lf 56628540203047) (lf 56628540203047)) (node (lf 6510223439) (lf 1004410478975811604) (lf 6510223439) (lf 6510223439)) (node (lf 1135041812513980628) (lf 882782499758440460) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1946263563) (lf 786499) (lf 1946263563) (lf 1946263563)) (node (lf 8781505959233624260750) (lf 1117012565630582874) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549304248956272724) (lf 1099000915765919782) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 141304224653501) (lf 9002902902068126203924) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 46731190542357) (lf 9297942718657935556624) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924949035) (lf 131955757547606) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892515) (lf 1004423676336767044) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 1062940778772693030) (lf 3375377) (lf 3375377))) (node (node (lf 121508719730843) (lf 13825064984) (lf 121508719730843) (lf 121508719730843)) (node (lf 12027736550504384708614) (lf 666607518017028104) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135039063399416036) (lf 9002677715489687502856) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260741) (lf 1098979471933243440) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764852231) (lf 1080953530431176720) (lf 1062952873401057340) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 837765199477293102) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16309198995) (lf 1062972117538930708) (lf 16309198995) (lf 16309198995)) (node (lf 16577650871) (lf 846758097832935444) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301739535) (lf 927847087293972544) (lf 5301739535) (lf 5301739535)) (node (lf 133602945163411) (lf 7822284274044454305838) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555816989) (lf 122608834625584) (lf 53332555816989) (lf 53332555816989)) (node (lf 974959) (lf 91264834125860) (lf 974959) (lf 974959))) (node (node (lf 1677910035) (lf 7822347307946563190800) (lf 1677910035) (lf 1677910035)) (node (lf 1423205656265465914) (lf 9298113878533520130106) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16443613413) (lf 990900776048754758) (lf 16443613413) (lf 16443613413)) (node (lf 3473695) (lf 91266445082662) (lf 3473695) (lf 3473695))) (node (node (lf 778273) (lf 1135012667535654936) (lf 778273) (lf 778273)) (node (lf 6107553867) (lf 74773770788872) (lf 6107553867) (lf 6107553867)) (node (lf 1974385) (lf 7453313342881852227592) (lf 1974385) (lf 1974385)) (node (lf 3178841) (lf 1062958370958917680) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13745036271621) (lf 864780749122306076) (lf 8707773038774536716358) (lf 13745036271621)) (node (lf 15772016811) (lf 16107503728) (lf 15772016811) (lf 15772016811)) (node (lf 7852433429) (lf 111057050353700) (lf 7852433429) (lf 7852433429)) (node (lf 2056315) (lf 8707628896098669903892) (lf 2056315) (lf 2056315))) (node (node (lf 44531361882121) (lf 1080983768276009050) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957927) (lf 116560447045686) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766869) (lf 1004411580500721714) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445859000902036996286) (lf 134148203610148) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3825410069) (lf 864776894657298456) (lf 3825410069) (lf 3825410069)) (node (lf 516155) (lf 981897974907617358) (lf 516155) (lf 516155)) (node (lf 13282196226605860044900) (lf 1098989367538212938) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260715) (lf 828755795293700138) (lf 3260715) (lf 3260715))) (node (node (lf 1564815) (lf 1135026961187029016) (lf 1564815) (lf 1564815)) (node (lf 5436432397) (lf 860290892316508172) (lf 5436432397) (lf 5436432397)) (node (lf 7986913395) (lf 6789068428839538032652) (lf 7986913395) (lf 7986913395)) (node (lf 3539297) (lf 8117414167024857743410) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 8707755016679445807160) (lf 1204359)) (node (lf 352291) (lf 102265050841116) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 122605478903828) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250566740) (lf 801717704855011340) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 9597722763) (lf 11677491246) (lf 1062970465587101788) (lf 9597722763)) (node (lf 61026049810471) (lf 1080977171541786702) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430036119) (lf 891817740720455718) (lf 14430036119) (lf 14430036119)) (node (lf 114852675792889672658419804) (lf 7453331363877431509012) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10134659219) (lf 864783497096069136) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897448) (lf 136352327729216) (lf 105565532897448) (lf 105565532897448)) (node (lf 843877) (lf 105015977771068) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 1062960569982205988) (lf 3187075) (lf 3187075))) (node (node (lf 33537319477269) (lf 11677319192) (lf 33537319477269) (lf 33537319477269)) (node (lf 565315) (lf 1117012562409160794) (lf 565315) (lf 565315)) (node (lf 9224444023324234301610) (lf 129749620686943) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522875) (lf 846774590507466800) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 3506559) (lf 882808886426894396) (lf 9463472261)) (node (lf 100617059377319) (lf 8855364982673246896156) (lf 100617059377319) (lf 100617059377319)) (node (lf 53331750412305) (lf 909832138022010900) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 8117477196528920117260) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321394720907) (lf 16643981379) (lf 86321394720907) (lf 86321394720907)) (node (lf 62126769446929) (lf 138549740404832) (lf 62126769446929) (lf 62126769446929)) (node (lf 51133398212635) (lf 891817740988891178) (lf 51133398212635) (lf 51133398212635)) (node (lf 139104127525053) (lf 990873288056635412) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10182981044251920580612) (lf 116557896908816) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103916399648939) (lf 131956025983066) (lf 103916399648939) (lf 103916399648939)) (node (lf 1089999768121016482) (lf 1062957277017636932) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3522833) (lf 7453367402570055188518) (lf 3522833) (lf 3522833))) (node (node (lf 121506840682637) (lf 786456) (lf 121506840682637) (lf 121506840682637)) (node (lf 13893165191) (lf 860285394489851912) (lf 13893165191) (lf 13893165191)) (node (lf 7584210991) (lf 1062924286098178056) (lf 7584210991) (lf 7584210991)) (node (lf 3260743) (lf 990895278289027120) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9597689991) (lf 286744) (lf 909834883848290372) (lf 9597689991)) (node (lf 11342758024) (lf 95668786692142) (lf 11342758024) (lf 11342758024)) (node (lf 16309248147) (lf 122606686879780) (lf 16309248147) (lf 16309248147)) (node (lf 8121131113) (lf 1098959680723779604) (lf 8121131113) (lf 8121131113))) (node (node (lf 11745239183) (lf 1116998271643877440) (lf 11745239183) (lf 11745239183)) (node (lf 1089971177395601554) (lf 9298023799943902789678) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725718605853) (lf 12818448432) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 93463857414180) (lf 2105583) (lf 2105583))) (node (node (lf 5838921751) (lf 8855391997673941401616) (lf 5838921751) (lf 5838921751)) (node (lf 106115557187741) (lf 8855401031261475225664) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892455) (lf 1062958370959122502) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 1062940778773151782) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572614215221262) (lf 1135020364117164056) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385788735498) (lf 860268902083624972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 70926084153393) (lf 882780299124572168) (lf 70926084153393) (lf 70926084153393)) (node (lf 3359067) (lf 1062960569982206000) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1188963496839159814) (lf 1080953531236483100) (lf 1062958370959196230) (lf 1188963496839159814)) (node (lf 8633913991695749628042) (lf 1116992774421282870) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135043605) (lf 120959097602084) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255135803) (lf 909808493555744788) (lf 8255135803) (lf 8255135803))) (node (node (lf 82209907356971112272592904) (lf 1117024659922944112) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135802102669479) (lf 138550679928886) (lf 135802102669479) (lf 135802102669479)) (node (lf 138553297944788) (lf 1004423675128807474) (lf 138553297944788) (lf 138553297944788)) (node (lf 8658067553) (lf 909828284765110308) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959660571) (lf 981870486713761816) (lf 3959660571) (lf 3959660571)) (node (lf 1564859) (lf 9150666037728258162766) (lf 1564859) (lf 1564859)) (node (lf 1621361844068098150) (lf 12818645072) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3440943) (lf 9002857878166480322602) (lf 3440943) (lf 3440943))) (node (node (lf 2214830105) (lf 1135039055815114776) (lf 2214830105) (lf 2214830105)) (node (lf 7315628107) (lf 891789698409218060) (lf 7315628107) (lf 7315628107)) (node (lf 16577896691) (lf 9002677717688710758412) (lf 16577896691) (lf 16577896691)) (node (lf 3309923) (lf 990889780731052082) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155653) (lf 3260777) (lf 846777891995222072) (lf 155653)) (node (lf 4362346521) (lf 954855490448949276) (lf 4362346521) (lf 4362346521)) (node (lf 5436383245) (lf 76972189941772) (lf 5436383245) (lf 5436383245)) (node (lf 16577880243) (lf 1062926485121433612) (lf 16577880243) (lf 16577880243))) (node (node (lf 92918464454789) (lf 1376323) (lf 990902975675990090) (lf 92918464454789)) (node (lf 12617859212) (lf 1116994973444538426) (lf 12617859212) (lf 12617859212)) (node (lf 14295802005) (lf 129755190755364) (lf 14295802005) (lf 14295802005)) (node (lf 16846315739) (lf 1098959680723877908) (lf 16846315739) (lf 16846315739))) (node (node (lf 88520417976457) (lf 9663873040) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653868811560468630) (lf 119859250413626) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553297895580) (lf 891817741928415288) (lf 138553297895580) (lf 138553297895580)) (node (lf 8657969249) (lf 103359462211620) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361547) (lf 1376280) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 981901273442500692) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449960491) (lf 134148203995216) (lf 7449960491) (lf 7449960491)) (node (lf 3162419) (lf 7453376411968333201450) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1089541) (lf 3342709) (lf 9002920936257845018680) (lf 1089541)) (node (lf 160531180961796) (lf 119857237147676) (lf 160531180961796) (lf 160531180961796)) (node (lf 113813078204559) (lf 105013292957716) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028053) (lf 828739304229896204) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13624270987) (lf 12214362166) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 1117009267095699540) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120967255) (lf 122606687223846) (lf 8120967255) (lf 8120967255)) (node (lf 139105067245757) (lf 7453367392674450538516) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1237139) (lf 1080956279210246160) (lf 1237139) (lf 1237139)) (node (lf 136352328261800) (lf 117661971955796) (lf 136352328261800) (lf 136352328261800)) (node (lf 106994141370981130044981282) (lf 909834883244310596) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 1062970465587003428) (lf 3318163) (lf 3318163))) (node (node (lf 85837127537679366701088780) (lf 95663954444312) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15369674949) (lf 107764958093380) (lf 15369674949) (lf 15369674949)) (node (lf 8389533805) (lf 630578719991365640) (lf 8389533805) (lf 8389533805)) (node (lf 3440961) (lf 846777889042399280) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 837759150552727568) (lf 8117477222917199183932) (lf 13221666949)) (node (lf 100617059360903) (lf 9298140883638609985564) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192721) (lf 122605479264276) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130791) (lf 1062926485121794060) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537279629) (lf 927841589735833654) (lf 10537279629) (lf 10537279629)) (node (lf 1466419) (lf 102266258800686) (lf 1466419) (lf 1466419)) (node (lf 16846119115) (lf 105015306240048) (lf 16846119115) (lf 16846119115)) (node (lf 9335178535360133824700) (lf 8707854076080038838292) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85771907383428) (lf 8855256889685120040976) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150619963546) (lf 16912449632) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258149) (lf 909835989198389318) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 9002893904764476096550) (lf 3375389) (lf 3375389))) (node (node (lf 6936696433977169445004) (lf 1116992771199516696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13356277897) (lf 909832137216704520) (lf 13356277897) (lf 13356277897)) (node (lf 16175194287) (lf 74772159791112) (lf 16175194287) (lf 16175194287)) (node (lf 3359055) (lf 990899676335603760) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 10939531288) (lf 1098986069003206724) (lf 13355835527)) (node (lf 58827831894059) (lf 12483625018) (lf 58827831894059) (lf 58827831894059)) (node (lf 133055538446482) (lf 105015708942372) (lf 133055538446482) (lf 133055538446482)) (node (lf 141303956283577) (lf 747678907372978196) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892706439) (lf 1135020366734786638) (lf 13892706439) (lf 13892706439)) (node (lf 31339772698647) (lf 1080959575597514798) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321693) (lf 129755190755376) (lf 6510321693) (lf 6510321693)) (node (lf 2056415) (lf 107756703318052) (lf 2056415) (lf 2056415))) (node (node (lf 14429905047) (lf 1116971880478933008) (lf 14429905047) (lf 14429905047)) (node (lf 12953559197) (lf 9150666030031676768320) (lf 12953559197) (lf 12953559197)) (node (lf 16040911047) (lf 1004423676739420234) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 93463857463338) (lf 3162407) (lf 3162407))) (node (node (lf 1826977) (lf 1135023662652096536) (lf 1826977) (lf 1826977)) (node (lf 119860593516682) (lf 860278797688422412) (lf 119860593516682) (lf 119860593516682)) (node (lf 111225898279994892218925104) (lf 74773770665992) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3318163) (lf 120953259130928) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155655) (lf 3244397) (lf 8117450199120411656248) (lf 155655)) (node (lf 6510092321) (lf 1080956280015552540) (lf 6510092321) (lf 6510092321)) (node (lf 7315628101) (lf 105012756545548) (lf 7315628101) (lf 7315628101)) (node (lf 2007157) (lf 846753699786522636) (lf 2007157) (lf 2007157))) (node (node (lf 756683911430455428) (lf 117659019796566) (lf 9003074068540780544074) (lf 756683911430455428)) (node (lf 129754989936780) (lf 963875884648546368) (lf 129754989936780) (lf 129754989936780)) (node (lf 134705007206549) (lf 122606686961702) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846119099) (lf 828743700665794580) (lf 16846119099) (lf 16846119099))) (node (node (lf 87970662170764) (lf 1080943082922508304) (lf 87970662170764) (lf 87970662170764)) (node (lf 66524279136281) (lf 138550948364346) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 101162049855544) (lf 778327) (lf 778327)) (node (lf 17249050865) (lf 990899676335603748) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698111123) (lf 116559507521560) (lf 14698111123) (lf 14698111123)) (node (lf 141300197728441) (lf 1135023662652194900) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906726091) (lf 122610311299164) (lf 15906726091) (lf 15906726091)) (node (lf 3359031) (lf 9002920928561263624234) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 1098979471933440056) (lf 4630585349)) (node (lf 1315106069256880132) (lf 138548935098396) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1071978770998050958) (lf 860290892853379092) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135043461982863588) (lf 7453367388276404027404) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7453250302387237781643) (lf 14227767363) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 1117010366607327318) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510256153) (lf 91266445205542) (lf 6510256153) (lf 6510256153)) (node (lf 141304224719069) (lf 9002893894868871446548) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1220629) (lf 7895990169053459496976) (lf 1220629) (lf 1220629)) (node (lf 33539064422427) (lf 136353669906516) (lf 33539064422427) (lf 33539064422427)) (node (lf 1876131) (lf 122608700489796) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 91264834207782) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186389) (lf 12214255640) (lf 103914386186389) (lf 103914386186389)) (node (lf 12027736550504854511682) (lf 860264503768612872) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175177957) (lf 7231790284410349322248) (lf 16175177957) (lf 16175177957)) (node (lf 3547567) (lf 990893079265738800) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 963859940119330832) (lf 1062952873400860732) (lf 2617319431)) (node (lf 8486322024707362447522) (lf 9298275991627431346204) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14430150803) (lf 81370840555540) (lf 14430150803) (lf 14430150803)) (node (lf 16577880247) (lf 1062926485121990668) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140973579) (lf 927843788759089210) (lf 1140973579) (lf 1140973579)) (node (lf 11289920815357025861650) (lf 131953073193006) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1810525) (lf 107764957872176) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 9003074038853966594068) (lf 1007735) (lf 1007735))) (node (node (lf 954848892909928580) (lf 8855301925681393827856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723839311931) (lf 8855301946572114755638) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 108858027147334) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 909818389563260966) (lf 3359007) (lf 3359007))) (node (node (lf 8117414155484147122316) (lf 105559559241752) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1622152) (lf 990866691188293640) (lf 1622152) (lf 1622152)) (node (lf 16040911023) (lf 1098953083654111240) (lf 16040911023) (lf 16040911023)) (node (lf 3539279) (lf 909835981346619440) (lf 3539279) (lf 3539279)))) (node (node (node (lf 7305658333200028598407) (lf 10940022812) (lf 1062957271447568452) (lf 7305658333200028598407)) (node (lf 10994736881380117200906) (lf 14362673238) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6241820693) (lf 108864469516324) (lf 6241820693) (lf 6241820693)) (node (lf 136905708437688) (lf 7231889370199221420052) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 26939175854093) (lf 1080981569252753494) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424633258023) (lf 9298239972726016966702) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718556701) (lf 882810542271004722) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023615) (lf 120952453464100) (lf 2023615) (lf 2023615))) (node (node (lf 1677910025) (lf 92369445945368) (lf 1677910025) (lf 1677910025)) (node (lf 1135012671898730652) (lf 8855392031758801862734) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15503777959) (lf 1062960575552520266) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 8707664936990316838954) (lf 3162411) (lf 3162411))) (node (node (lf 1826971) (lf 1135024762163740696) (lf 1826971) (lf 1826971)) (node (lf 5436432453) (lf 860285394758287372) (lf 5436432453) (lf 5436432453)) (node (lf 17181843694) (lf 8707854069482969071624) (lf 17181843694) (lf 17181843694)) (node (lf 3473761) (lf 134148204068912) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 7453376419664914595896) (lf 1204357)) (node (lf 105563922071696) (lf 783712103512260636) (lf 105563922071696) (lf 105563922071696)) (node (lf 12249052440094292082700) (lf 1062926485121916940) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 13724936103172250681428) (lf 990868890009862156) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 2885804043) (lf 138549740724348) (lf 129749620686928) (lf 2885804043)) (node (lf 26941189316623) (lf 1135012670488936512) (lf 26941189316623) (lf 26941189316623)) (node (lf 7986667591) (lf 1004403883113906214) (lf 7986667591) (lf 7986667591)) (node (lf 68727329366109) (lf 9002839851673342902292) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1543675923) (lf 8855139796094808195088) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184567) (lf 119859653066816) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827023) (lf 891817742196850748) (lf 1827023) (lf 1827023)) (node (lf 17248952513) (lf 111056043720740) (lf 17248952513) (lf 17248952513))) (node (node (lf 8043618171440365453450) (lf 131952670539800) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9445602264933595545760) (lf 1117010363385905238) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846250187) (lf 1098999263142862940) (lf 16846250187) (lf 16846250187)) (node (lf 3178809) (lf 8707854088174666743850) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2483200005) (lf 3539325) (lf 1062950674377801784) (lf 2483200005)) (node (lf 10847144912193109418018) (lf 864776896805077020) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7583965263) (lf 891817739512496148) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982748884) (lf 8707745985290935238668) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 15944059559941) (lf 16107462768) (lf 15944059559941) (lf 15944059559941)) (node (lf 35737416622097) (lf 1135026964140097626) (lf 35737416622097) (lf 35737416622097)) (node (lf 1549291054145634328) (lf 105014769352746) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 139104664527069) (lf 909808495569223700) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10182728842672787832836) (lf 100065222246416) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94902964506261946789871642) (lf 136353804124246) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990891) (lf 107764958167108) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 6936777503711955402790) (lf 3408145) (lf 3408145))) (node (node (lf 88521223348365) (lf 14227767320) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768159698950) (lf 105012487553032) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 74770012209160) (lf 1957999) (lf 1957999)) (node (lf 3293509) (lf 882808885621522480) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617434119) (lf 1134996725959720976) (lf 1098981670956892220) (lf 2617434119)) (node (lf 101716168335497) (lf 864786797241565230) (lf 101716168335497) (lf 101716168335497)) (node (lf 16309248215) (lf 1098983322371915796) (lf 16309248215) (lf 16309248215)) (node (lf 9150697582724241866934) (lf 909808493555646484) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301985295) (lf 963875884313002048) (lf 5301985295) (lf 5301985295)) (node (lf 133603213598867) (lf 7896071250339426730030) (lf 133603213598867) (lf 133603213598867)) (node (lf 6241869909) (lf 111063492804656) (lf 6241869909) (lf 6241869909)) (node (lf 115457138689183988937637950) (lf 93461709930532) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1677910023) (lf 927820694518611984) (lf 1677910023) (lf 1677910023)) (node (lf 1423205656064114716) (lf 8855365002464456196160) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15906676933) (lf 1004423676470984774) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 1062940778772955174) (lf 3490079) (lf 3490079))) (node (node (lf 221199) (lf 113256140750872) (lf 221199) (lf 221199)) (node (lf 7181295691) (lf 1062954524547579912) (lf 7181295691) (lf 7181295691)) (node (lf 62129722695761) (lf 828737103596027912) (lf 62129722695761) (lf 62129722695761)) (node (lf 3211609) (lf 111056043720752) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9739988966106397196292) (lf 927831143905607708) (lf 990900775847329862) (lf 9739988966106397196292)) (node (lf 12550758539) (lf 16644374648) (lf 12550758539) (lf 12550758539)) (node (lf 64327672045637) (lf 122609103093796) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615707) (lf 828743699055116308) (lf 8389615707) (lf 8389615707))) (node (node (lf 26940249612301) (lf 131952334995552) (lf 26940249612301) (lf 26940249612301)) (node (lf 101717107957911) (lf 12214599734) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733455517) (lf 909832140035276850) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105473) (lf 97861903990820) (lf 2105473) (lf 2105473))) (node (node (lf 3825410057) (lf 927827290380009496) (lf 3825410057) (lf 3825410057)) (node (lf 516151) (lf 9150566958536455831630) (lf 516151) (lf 516151)) (node (lf 13282196226605860044900) (lf 120959097602128) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309867) (lf 7231970447087142141994) (lf 3309867) (lf 3309867))) (node (node (lf 1826959) (lf 131948912312344) (lf 1826959) (lf 1826959)) (node (lf 6241738821) (lf 882810539720867852) (lf 6241738821) (lf 6241738821)) (node (lf 7852679219) (lf 7231790286609372577804) (lf 7852679219) (lf 7852679219)) (node (lf 3162467) (lf 882803388868755506) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204363) (lf 3178869) (lf 909828285167910968) (lf 1204363)) (node (lf 417827) (lf 105563585773596) (lf 417827) (lf 417827)) (node (lf 44535523139655) (lf 860278798225293332) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104933028083) (lf 7231952416195958210572) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10403029131) (lf 864786790463569966) (lf 9003074078436385194076) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 1117005968560816206) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1108007568553853078) (lf 1004411579695415334) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672658288700) (lf 846758099175309332) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10403094675) (lf 927833891879370768) (lf 10403094675) (lf 10403094675)) (node (lf 1116998273120780456) (lf 138551351017536) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 876645) (lf 891820491177246788) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 120952453726244) (lf 3219847) (lf 3219847))) (node (node (lf 33537050976269) (lf 864786790262095896) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 1135026961187078234) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 129757338239080) (lf 1941613) (lf 1941613)) (node (lf 3277117) (lf 882803388063301680) (lf 3277117) (lf 3277117)))) (node (node (node (lf 10000343173) (lf 3539327) (lf 8117450201319434911804) (lf 10000343173)) (node (lf 96218610196615) (lf 954848889352650780) (lf 96218610196615) (lf 96218610196615)) (node (lf 62127843434513) (lf 909808494965243924) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986896951) (lf 909804097522712588) (lf 7986896951) (lf 7986896951))) (node (node (lf 9731940491) (lf 16912449571) (lf 9731940491) (lf 9731940491)) (node (lf 1369129474381430800) (lf 1117024660258488432) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 104576584825608357357895706) (lf 909832139498405930) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345131228) (lf 81370840432660) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10182981046450943836164) (lf 9664462864) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001394393259) (lf 136354072559706) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876069) (lf 1062957271447494724) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 882796791798988838) (lf 3277077) (lf 3277077))) (node (node (lf 103914386137229) (lf 16107044888) (lf 103914386137229) (lf 103914386137229)) (node (lf 15503909063) (lf 860288693024784392) (lf 15503909063) (lf 15503909063)) (node (lf 7449731119) (lf 7453250292487068925960) (lf 7449731119) (lf 7449731119)) (node (lf 3293511) (lf 103361072824368) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134560903) (lf 1335320) (lf 8707773037675025088580) (lf 10134560903)) (node (lf 101166412513416) (lf 1080959579355742254) (lf 101166412513416) (lf 101166412513416)) (node (lf 133055538446548) (lf 105014769303588) (lf 133055538446548) (lf 133055538446548)) (node (lf 66528306077753) (lf 747678905225494548) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892722831) (lf 1135012670153392192) (lf 13892722831) (lf 13892722831)) (node (lf 1089973376418857106) (lf 8855392014166615818286) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510321749) (lf 120959097602096) (lf 6510321749) (lf 6510321749)) (node (lf 2105567) (lf 1062942977795899428) (lf 2105567) (lf 2105567))) (node (node (lf 12282159251) (lf 963849491537641488) (lf 12282159251) (lf 12282159251)) (node (lf 139101174472891) (lf 9150548936441364922432) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047274567) (lf 1098987173548294214) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 9003074048749571244070) (lf 3227941) (lf 3227941))) (node (node (lf 1319067) (lf 963886874261880856) (lf 1319067) (lf 1319067)) (node (lf 129207314800843) (lf 666609717040283660) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129454063665) (lf 909801896888844296) (lf 62129454063665) (lf 62129454063665)) (node (lf 3391835) (lf 120952453726256) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1188963496839159812) (lf 1134996726765027356) (lf 990902974870585418) (lf 1188963496839159812)) (node (lf 12684976269) (lf 1135007172930797622) (lf 12684976269) (lf 12684976269)) (node (lf 14832804037) (lf 120952655151140) (lf 14832804037) (lf 14832804037)) (node (lf 16980599027) (lf 81369229557780) (lf 16980599027) (lf 16980599027))) (node (node (lf 82209907429036952849072140) (lf 1135039058432458864) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7010591510958326464662) (lf 105565599039546) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510666338460) (lf 105015306682418) (lf 121510666338460) (lf 121510666338460)) (node (lf 8658067521) (lf 101160438923300) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107144219) (lf 85768349646872) (lf 6107144219) (lf 6107144219)) (node (lf 1564855) (lf 8043744303011894837332) (lf 1564855) (lf 1564855)) (node (lf 1621361844068098148) (lf 6980100176) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3506479) (lf 7453367404769078444074) (lf 3506479) (lf 3506479))) (node (node (lf 2214830097) (lf 1135043453861691416) (lf 2214830097) (lf 2214830097)) (node (lf 6241738765) (lf 1004411577950584844) (lf 6241738765) (lf 6241738765)) (node (lf 16846332147) (lf 828739301008506892) (lf 16846332147) (lf 16846332147)) (node (lf 3342691) (lf 97863514849330) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 286725) (lf 3309929) (lf 9002857885863061717048) (lf 286725)) (node (lf 6509830169) (lf 963862689703706652) (lf 6509830169) (lf 6509830169)) (node (lf 7315628113) (lf 990896930777956364) (lf 7315628113) (lf 7315628113)) (node (lf 2056435) (lf 7231871351402665394188) (lf 2056435) (lf 2056435))) (node (node (lf 9731907717) (lf 102265857007674) (lf 8707854105766852788298) (lf 9731907717)) (node (lf 15839232170) (lf 1135009371954053178) (lf 15839232170) (lf 15839232170)) (node (lf 16443416725) (lf 129749620613156) (lf 16443416725) (lf 16443416725)) (node (lf 16846315707) (lf 6936804515414115024916) (lf 16846315707) (lf 16846315707))) (node (node (lf 720655664502898824) (lf 864770297587499024) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515577) (lf 12483035194) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 1004411580903374904) (lf 1826911) (lf 1826911)) (node (lf 8657969217) (lf 990895278289027108) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550643867) (lf 100066832859160) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268288176160) (lf 8855419056655101018196) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7181262891) (lf 134155384815696) (lf 7181262891) (lf 7181262891)) (node (lf 3195187) (lf 909820588586516522) (lf 3195187) (lf 3195187)))) (node (node (node (lf 872488965) (lf 3252619) (lf 990893079265935416) (lf 872488965)) (node (lf 160535408844834) (lf 10469769244) (lf 160535408844834) (lf 160535408844834)) (node (lf 131405532717199) (lf 122605479002132) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905641205973) (lf 8707691942095406694412) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11476885643) (lf 12483584058) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971431) (lf 1135023665605214292) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510272537) (lf 990896932522786854) (lf 6510272537) (lf 6510272537)) (node (lf 139105067180253) (lf 882786896194338836) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12013756563) (lf 1116985076229275664) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 119860995244116) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 1004413780731969604) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 129749620686884) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280084) (lf 1080959575597105176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14295801989) (lf 122610311200831) (lf 14295801989) (lf 14295801989)) (node (lf 13429788193594314408036) (lf 8117197971152999383048) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473729) (lf 882806686598234160) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 864780748316999696) (lf 909830485801779260) (lf 1105927)) (node (lf 127005875364007) (lf 1080949679992864796) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396716473473078771728) (lf 990896931314827284) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712130775) (lf 1098955282677628940) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537246853) (lf 100066497658934) (lf 10537246853) (lf 10537246853)) (node (lf 63225878470707) (lf 105564793733166) (lf 63225878470707) (lf 63225878470707)) (node (lf 14698504347) (lf 105015708942384) (lf 14698504347) (lf 14698504347)) (node (lf 9445872510601273245884) (lf 9003001981259928535060) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 954848892909928580) (lf 7822284257551779889168) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227823600260169882) (lf 136355548954736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 909835982755938374) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 7453376409769309945894) (lf 3391773) (lf 3391773))) (node (node (lf 8117288054694580748428) (lf 927847081589604376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1622212) (lf 1004413776705437704) (lf 1622212) (lf 1622212)) (node (lf 16040943823) (lf 990866690986606600) (lf 16040943823) (lf 16040943823)) (node (lf 3408207) (lf 107759119401008) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208417415) (lf 131952334995480) (lf 990899677141106756) (lf 11208417415)) (node (lf 10994520702000933650442) (lf 12886278208) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1744981) (lf 105015977410596) (lf 1744981) (lf 1744981)) (node (lf 140754200477940) (lf 8707610881700160389140) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 13892968591) (lf 116559172075604) (lf 13892968591) (lf 13892968591)) (node (lf 65424767508519) (lf 1116988373153349678) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725987057693) (lf 129749620613168) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 108856349163556) (lf 2056383) (lf 2056383))) (node (node (lf 963870385950048390) (lf 1134986279256850448) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980123837) (lf 9298239982621621616704) (lf 16980123837) (lf 16980123837)) (node (lf 16040911015) (lf 111063493050442) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 1062942977795948586) (lf 3211559) (lf 3211559))) (node (node (lf 1269911) (lf 117654187327512) (lf 1269911) (lf 1269911)) (node (lf 128656686538890) (lf 1004393985764278284) (lf 128656686538890) (lf 128656686538890)) (node (lf 140753663541484) (lf 1062924286098538504) (lf 140753663541484) (lf 140753663541484)) (node (lf 3375457) (lf 1062970465587003440) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342701) (lf 882806689014251576) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 1116985077034582044) (lf 10805813393) (lf 10805813393)) (node (lf 6241689613) (lf 76972794044428) (lf 6241689613) (lf 6241689613)) (node (lf 66528306159701) (lf 882782497342357516) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1138699) (lf 11275624544) (lf 120953259130960) (lf 1138699)) (node (lf 15839232140) (lf 105564391342144) (lf 15839232140) (lf 15839232140)) (node (lf 134704470204565) (lf 860285396503117862) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298289549712696230074) (lf 8117396136133673811988) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 87970662170760) (lf 1116971880478343184) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524816023577) (lf 113262583201856) (lf 66524816023577) (lf 66524816023577)) (node (lf 778319) (lf 1062954527768805432) (lf 778319) (lf 778319)) (node (lf 17249050817) (lf 107759119400996) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627467) (lf 117659019165720) (lf 12550627467) (lf 12550627467)) (node (lf 141300197728417) (lf 9150666041026793046100) (lf 141300197728417) (lf 141300197728417)) (node (lf 15906726059) (lf 1062970471157170268) (lf 15906726059) (lf 15906726059)) (node (lf 3424567) (lf 990885382684540970) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 990893080071340088) (lf 1409392645)) (node (lf 1368103) (lf 7084369465202851627036) (lf 1368103) (lf 1368103)) (node (lf 1071978770998018190) (lf 882810540257738772) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1135043461982863572) (lf 882782498147827724) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1155085) (lf 14631067738) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 1135024765116842070) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120868889) (lf 1062954526560845862) (lf 8120868889) (lf 8120868889)) (node (lf 141304224719037) (lf 7453376399873705295892) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15944596496403) (lf 783705506442493968) (lf 15944596496403) (lf 15944596496403)) (node (lf 67624059232299) (lf 138552693194836) (lf 67624059232299) (lf 67624059232299)) (node (lf 1925351) (lf 990899682979577924) (lf 1925351) (lf 1925351)) (node (lf 3260685) (lf 990883183661023270) (lf 3260685) (lf 3260685))) (node (node (lf 103914386186381) (lf 12482723864) (lf 103914386186381) (lf 103914386186381)) (node (lf 12027664488512300269574) (lf 630578720997998600) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16980517101) (lf 666607517010395144) (lf 16980517101) (lf 16980517101)) (node (lf 3178821) (lf 101162049536048) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764803079) (lf 981874338628845584) (lf 1098981670956695612) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 11678318638) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16309248213) (lf 1062954525352886292) (lf 16309248213) (lf 16309248213)) (node (lf 16577781975) (lf 1098955282677825548) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973575) (lf 102265520914490) (lf 1140973575) (lf 1140973575)) (node (lf 102816619585683) (lf 136351119769646) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510321755) (lf 107758515421232) (lf 6510321755) (lf 6510321755)) (node (lf 1007727) (lf 91262686642212) (lf 1007727) (lf 1007727))) (node (node (lf 116558702747780) (lf 9150449830861283524624) (lf 116558702747780) (lf 116558702747780)) (node (lf 68723570860061) (lf 8855364996966898057270) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 122608834707526) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 8707773021182350671910) (lf 3408159) (lf 3408159))) (node (node (lf 8117414157133615890572) (lf 1080969471201902616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1605768) (lf 1004423672310235144) (lf 1605768) (lf 1605768)) (node (lf 16040714415) (lf 6936804508817045258248) (lf 16040714415) (lf 16040714415)) (node (lf 3244369) (lf 108857020432432) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122313) (lf 819744752848519196) (lf 9003074065242245660740) (lf 1122313)) (node (lf 12550791339) (lf 14631108698) (lf 12550791339) (lf 12550791339)) (node (lf 7852433477) (lf 122608834625572) (lf 7852433477) (lf 7852433477)) (node (lf 140754200477880) (lf 7453250299084138692628) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 26939175854089) (lf 1117010366271782998) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407855638) (lf 102266795671606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369885) (lf 891817741525762098) (lf 8389369885) (lf 8389369885)) (node (lf 1958111) (lf 6979715108) (lf 1958111) (lf 1958111))) (node (node (lf 18143619751945) (lf 783712100156669976) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 963883576398102606) (lf 1564735) (lf 1564735)) (node (lf 1108016365720617126) (lf 1062960569982378058) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3195179) (lf 6936804527508742930474) (lf 3195179) (lf 3195179))) (node (node (lf 1237135) (lf 119853210615832) (lf 1237135) (lf 1237135)) (node (lf 6241787979) (lf 801717705861644300) (lf 6241787979) (lf 6241787979)) (node (lf 17181843692) (lf 1062924286098735112) (lf 17181843692) (lf 17181843692)) (node (lf 3490145) (lf 1099008059235991600) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 891813886658396216) (lf 1335429)) (node (lf 303139) (lf 9297942725255005323292) (lf 303139) (lf 303139)) (node (lf 12249124504285802479628) (lf 1098983321835044876) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 13724918087124272316500) (lf 1062926485121531916) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 2885902347) (lf 11677319203) (lf 134148204068944) (lf 2885902347)) (node (lf 61026184060967) (lf 954876381975183438) (lf 61026184060967) (lf 61026184060967)) (node (lf 12618104422856248573974) (lf 882810541465698342) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329366077) (lf 7231970434992514236436) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3422724115) (lf 783718703803252752) (lf 3422724115) (lf 3422724115)) (node (lf 136901614297257) (lf 12885688384) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321745) (lf 103360469008444) (lf 6510321745) (lf 6510321745)) (node (lf 1157563659344281792) (lf 990902974870536228) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1286173) (lf 136350717116440) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151776) (lf 1135024762163822678) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846250155) (lf 1099000919389798492) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 1062942977796407338) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 9003074058645175894072) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 9298023790048298139676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465169) (lf 891794096455729172) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 891789697402585100) (lf 2023543) (lf 2023543))) (node (node (lf 1946296333) (lf 16643981347) (lf 1946296333) (lf 1946296333)) (node (lf 62126769446959) (lf 131952670539872) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794139) (lf 860288695306485802) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 8707773011286746021908) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 83418980732527781374738436) (lf 102264245534736) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665754) (lf 138552827412566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 107759119622212) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 6936804525309719674918) (lf 3457297) (lf 3457297))) (node (node (lf 121506840682645) (lf 14362001432) (lf 121506840682645) (lf 121506840682645)) (node (lf 14430101703) (lf 860278797419986952) (lf 14430101703) (lf 14430101703)) (node (lf 7584211047) (lf 909801896485879816) (lf 7584211047) (lf 7584211047)) (node (lf 3342661) (lf 909830483788398640) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764917767) (lf 11275624472) (lf 909834882237677636) (lf 4764917767)) (node (lf 101166412513416) (lf 954858789789138990) (lf 101166412513416) (lf 101166412513416)) (node (lf 14698602643) (lf 1099000914557960212) (lf 14698602643) (lf 14698602643)) (node (lf 2039929) (lf 81369229459476) (lf 2039929) (lf 2039929))) (node (node (lf 9731956875) (lf 105564055797824) (lf 9731956875) (lf 9731956875)) (node (lf 837769598262853778) (lf 864786792409727022) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8389369947) (lf 122609103093808) (lf 8389369947) (lf 8389369947)) (node (lf 2105595) (lf 882798990016725028) (lf 2105595) (lf 2105595))) (node (node (lf 3691192343) (lf 8855364976076177129488) (lf 3691192343) (lf 3691192343)) (node (lf 1423205656265465884) (lf 8855392024062220468288) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16443547845) (lf 108864469794886) (lf 16443547845) (lf 16443547845)) (node (lf 3522847) (lf 1098969576328790054) (lf 3522847) (lf 3522847))) (node (node (lf 778267) (lf 1080977167783411736) (lf 778267) (lf 778267)) (node (lf 5302214667) (lf 1062924286098661384) (lf 5302214667) (lf 5302214667)) (node (lf 62129722695729) (lf 8117396129536604045320) (lf 62129722695729) (lf 62129722695729)) (node (lf 3277145) (lf 990902974870536240) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1188959098322862084) (lf 981874339434151964) (lf 108858631127110) (lf 1188959098322862084)) (node (lf 15772115115) (lf 16912810108) (lf 15772115115) (lf 15772115115)) (node (lf 51132995510293) (lf 12818448420) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615675) (lf 846758097833033748) (lf 8389615675) (lf 8389615675))) (node (node (lf 44533509398541) (lf 136350381572192) (lf 44533509398541) (lf 44533509398541)) (node (lf 135802102669491) (lf 131953610063926) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053766813) (lf 97862910869554) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067577) (lf 846777889042399268) (lf 8658067577) (lf 8658067577))) (node (node (lf 84626873552489231146975240) (lf 954848888546885656) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516143) (lf 1080977167783559246) (lf 516143) (lf 516143)) (node (lf 1621357445551800420) (lf 120952655151184) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3326251) (lf 846770193803214890) (lf 3326251) (lf 3326251))) (node (node (lf 8191210140627507527822) (lf 136347495694360) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315480645) (lf 882782499154460684) (lf 7315480645) (lf 7315480645)) (node (lf 7986896947) (lf 666609716033650700) (lf 7986896947) (lf 7986896947)) (node (lf 3195235) (lf 909824988243640370) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1335435) (lf 3195253) (lf 8117477220718175928376) (lf 1335435)) (node (lf 1368227) (lf 113260167282716) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465358) (lf 1004393986301149204) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905641320661) (lf 7453313345080875483148) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11476770955) (lf 1080959579020197934) (lf 1099008059235991656) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 963886879764824148) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510272597) (lf 909832139229970470) (lf 6510272597) (lf 6510272597)) (node (lf 114852675792889672121417788) (lf 8117414150532183326740) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12013707411) (lf 954855489643642896) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 13825212494) (lf 136352328261814) (lf 136352328261814)) (node (lf 942181) (lf 891820484734795844) (lf 942181) (lf 942181)) (node (lf 3260675) (lf 6979977252) (lf 3260675) (lf 3260675))) (node (node (lf 51129237020685) (lf 927837185984806936) (lf 51129237020685) (lf 51129237020685)) (node (lf 614467) (lf 1117024657037197408) (lf 614467) (lf 614467)) (node (lf 7584194667) (lf 134153237332072) (lf 7584194667) (lf 7584194667)) (node (lf 3350935) (lf 97861903990832) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 734172510832263184) (lf 9002893916859104002108) (lf 13221568645)) (node (lf 127005338443943) (lf 9298113862040845713436) (lf 127005338443943) (lf 127005338443943)) (node (lf 7584096337) (lf 1004413777510744084) (lf 7584096337) (lf 7584096337)) (node (lf 7986798647) (lf 8707773006888699510796) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537246859) (lf 16912769148) (lf 10537246859) (lf 10537246859)) (node (lf 1369155863667154990) (lf 1135039058768003184) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14832853195) (lf 93464864358442) (lf 14832853195) (lf 14832853195)) (node (lf 9445872513900345131196) (lf 1062930883168305172) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10182981046451145187332) (lf 131951059927056) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 7010609527555859234970) (lf 138553095848026) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315726437) (lf 1098986074036666436) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 8117450189224807006246) (lf 3293461) (lf 3293461))) (node (node (lf 121506572181645) (lf 16643981336) (lf 121506572181645) (lf 121506572181645)) (node (lf 14430036103) (lf 882810539452432392) (lf 14430036103) (lf 14430036103)) (node (lf 16175194347) (lf 8707628889501600137224) (lf 16175194347) (lf 16175194347)) (node (lf 3162443) (lf 1062952873400696880) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208302727) (lf 548888) (lf 990899676335702084) (lf 11208302727)) (node (lf 12349415560) (lf 1116988376374771758) (lf 12349415560) (lf 12349415560)) (node (lf 119861130461330) (lf 4228251684) (lf 119861130461330) (lf 119861130461330)) (node (lf 8121131065) (lf 6936723450620822208532) (lf 8121131065) (lf 8121131065))) (node (node (lf 11745222795) (lf 981897979403911246) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 963865984212058158) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057749) (lf 120952655151152) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105535) (lf 97859890708516) (lf 2105535) (lf 2105535))) (node (node (lf 14429642899) (lf 8855401004873196158992) (lf 14429642899) (lf 14429642899)) (node (lf 12685107357) (lf 1080969471202164800) (lf 12685107357) (lf 12685107357)) (node (lf 7047274535) (lf 1099000917913403462) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 846770192460939306) (lf 3260709) (lf 3260709))) (node (node (lf 1319063) (lf 116554675683352) (lf 1319063) (lf 1319063)) (node (lf 120410416439435) (lf 1004384090159480844) (lf 120410416439435) (lf 120410416439435)) (node (lf 111225344864161882050265136) (lf 909801898499457032) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3473755) (lf 6979977264) (lf 3473755) (lf 3473755)))) (node (node (node (lf 92918464454791) (lf 95668787241006) (lf 111057654382666) (lf 92918464454791)) (node (lf 15906349227) (lf 864793394311331898) (lf 15906349227) (lf 15906349227)) (node (lf 16443482325) (lf 122610311200804) (lf 16443482325) (lf 16443482325)) (node (lf 16980599019) (lf 990873288056373268) (lf 16980599019) (lf 16980599019))) (node (node (lf 82209907429036952849072136) (lf 702640708586242064) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653869361651925158) (lf 113262180548666) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135028616763703452) (lf 1062954527366152242) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658034801) (lf 990893079265738788) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959644179) (lf 1116978477548142616) (lf 3959644179) (lf 3959644179)) (node (lf 1564847) (lf 963886874932985940) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 14966128720) (lf 1925227) (lf 1925227)) (node (lf 3522863) (lf 882798990822244394) (lf 3522863) (lf 3522863))) (node (node (lf 4362346525) (lf 783718704608559132) (lf 4362346525) (lf 4362346525)) (node (lf 7315480589) (lf 909832137485139980) (lf 7315480589) (lf 7315480589)) (node (lf 2007283) (lf 882782497342259212) (lf 2007283) (lf 2007283)) (node (lf 3178857) (lf 8707854092572713254962) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p30648 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc0231ac0df0c690b7e11182de85b3088c16c42dd84460b7213dc22104f50e4e1bc8392872b0de41ca439186f20e42265c5110995454e1089152a207088c88150ef86fa43ba869c04521a546e60998b2c905300ec046474390521d0a8dbc12102991d3e3a781daa36b2cb44df84ad168546ce01b83a2a36304f43a083a2a35f14c4316478f90521e3a86fd0df0595208e30b83a30f6a208a8d6c211072d46ae0e2818909f546a639f8822a34f15541d451a580be01ac1e551a380d615b41e151a181c6037c01143a387360e8a7ddce7f1f76067470a50af831e42ba8cfc37f01b6053a0d3c17b034d467610087f3034e1d2e3d6874aa3371a0c1a049e7895e12ac25089e694f317042df853a930f29e44c5830b130d29e6187830d14f1466602f803d0119465e1cd803702761d041d1518f8c16463a53dca7b132d46560c280bf0389464e38685af0d7d4646289864f077a12728c7c12b08c146362cc853a86870dec1a1518b8b060244292826b0ffa1dde3cf877694f72a4c1848a7aa31304842315187803602328c2c05f04a1460e288851308b915ae2b585670de546061378340859708741654ad985722b628bfc12108c145f63418342a20f1c34883517b8e1e0e52403c55d009e15e403c87bf900e1cae3f2872a8ef31efc3bc517981a20a821a2c37b068945de1bd8683068945d610780c502190ac61bf82b0a2e70de41088390a2e3150c2bc426784360244133516f855a45b62e685c90a7545a610d809104d9459e8b391691c620fdc7255169a2ce45a41fa8e34a2d7150c1d1516987f6459e71f8e3b081a38b28b2c409080a0fcc82c4dc19cea05c46e05163a2c64594578830f15f14596184830d1635458e4df89ad061626c28b0c6e10dae19ba8afc6f90d3945761fe83f920d1456e1bd85fd0c020d028acc21b013209b23dac7e50f69430e872813a8e7f1f9439f47f98aa61adc31647418f6e1e7c3a047718a5e14c434747378ada430a0acc70f0d85009e222820b0e0a14242dd837701a20c9c3f387ed1072205c3a68779106e1cdc40a9157054203f407f85e10bc609842af804d0122009c2c1853f04da1dd43b887e5104e1c8c3fc8769001e149411c81590c7a076c36a81790ce60d128abc5bb06ee0ae4068829ea2ab036c086515386d245463878396a29f1bf41c2514d8a121c142228518a297084c1cb46c7818a02fc3638063004545260158228a28f1db43ac5145a2561c2c37951438a2a144c1e1514182e211cc09d506f813209aa3c2c27104e60fa2088c82b0f09042e08881e102153c4e789854f0a9641ba789cf110a8e3c4a89fc53b0c3a16ca89ec12b08c90bbe1ba82eea2130dc4884513b80ca039c1e151178a2a445c652513985e6430a89bc023218e0b4c180513581420f92899c5132192008c0c181f6a26320e43bc512f8a1214640d2912d8fd21d1e4188746a25719fc33e853aa253084c06d810e849f087c127512781420f9a861c21f218544967f083f71fa9446e89190632236415a891d12307f20fdc7225123a102104471c4ddd9bb6379c1fb8ddc87330de41cc512183aa03f288fc68109ee1b0a88ec2130221446e1ff83f71c5d437628a80e721b9446605083e8885b0ac4216911780d60f0a88ad11520c6103c7225115881a104c71751139c824244208905ea223142410691090a32443e3d487ef8fe21fba886c213021d442e1b386bea21308341c451078b7e1bca882c6250d81440e305812b05b5073e2fd853b0c8a18c20e6c1cd03ba073a880c47b022e04f287fc56300b20eca87ec22900ef01dc393c75b105a1c9a87dc5c50bd543e60208144a1ef0104338c1bd028908ae10b8759045519b633886d90cd943d638d87aea1e71a5423c8618a1e3085c018822c901b209c40650ef8ca6059418050ed837e051a875c52b075143a62a7822ca1cf04f4872c75f0e7b204439e50e383c2077c15886e90605053e2e282b08293053c00a81488bdf046c0a245e98bd21b6c2f747258b3202ac1f3471d8a821c9c395871d0e4a207c40386170a4615e2870c53b0ba217f4379411b823a046c0fb50df8f0a20ac40e50dd8b9e10b2157c37f055d429e28a85cf08611b1e0d581b5017e07dc08d90a68d8b1b1436b86c6a14f087c0648023035606d485350db8a2a10b23dec7e50f791efe41c88128f7320ac3df471b8e361ee2003c0070002157c11b50d98b06160476c476d90561db2001c0070006160c13540098012000486bc55d076120062bc87898e3a20023c3c5790a46184a390c7210f111d9e3b3882d0f0d43564168766a1a7155c24783a885570dfc15547c18e4a1f02868c767105a1dba3b2c82b0ec91e563b2882b0f29433e2af857882030404866c7ed2197205c39b50c982be058c01150c782c20574011439786f20e5a862c0d1056a03fa861c06b04a10e1e1b88386a18301fc04280228c6b1b7c36d8271055d18be31a852b0c5d42fe25684ab093e27aa85ec5dd0bb240d285dc40d1bc542e60ef81e7039542de85b90230822402285bc3ff07f2404285ac1e103d2072a859c2f3063d08a610b8228a163087c29882d104a542be36f86d704ea0d12856c6df0dae061c1a15053a0a617642ea8fbca0a73efc2ee9052a1571b7c36e90a980c6429e03381f692630adc15d8930a14b010c1d450a380820532850c20d0709) (ReplayFast.packedGroup 6 0x138c28c87e90fe620443d5869f0f5a1674922c3070b8a179c36c916304760c0c0f7814ea48749149218b4aa48b0dac1625243a47e2c6c105834909c6479a920c0dd22e948f65a382c5168610fc1b58b4b16862d1c1a484e3247e2c6c1069223247a250291fc365058948f658d820d0e0a29d41a488b923ce146415b87f3159e1eac90f8838a3931c148e4914ca477075490b52398ec61eda8a0d1310e650b168a082c5246f16bc2f452358cf60f4c25e523384e6166a162c2c51685021604280c30215487e06d830722c6487c11d808504ad487e183916304760aac15882710dd2475e8638302858b2d1c21f91d7168e45041b08b0b06ce28ac27282c4866b035421042c596361c1c0bd81ff14ea0d2428c91e70fce1fcc15b87970f562b3c3d680db060e458c11d82ab056209843748335058a0bfa8ebcb47145645041b38b1b12820aec5a1844523ad450653a921f168e4504918c08b245f17a4916c283021548ae2d6853aa453030c05e8022a44f431c17e521d899611242825141a43e2d1c5158b4b1686139c37d820114ea0d244a0914116360db422080b70a32486c3f98acf0f5617141378839243a0ab28a0c4e70df608041a4835916164504912c17b09ce08043f48747016e06a290fca2b1696487c5a15223888a0aec8f3522182221fd4165863f0b6e1fda90fc4e70df6080453a8349087e169428c87e90fda1fcc40888150f561a7c36786770bc22c2c1ac8b1b241a20e415d8acf128209bc06d82ab243b08ec8b151e58b72479290dc2b501a2485a90cc0410191485e1c391f301f9485653c85eca4271a1c0c582d5068d48362dd82b72419484606d920f84de0aba906d1f723b6178241ac69f0e971d2c41a520b8116042a904c0db22e92cd62198b230b86037421783b71669481e02f824ea40b472428c5121a24206a2901c189099548060be84db0cea12f28ffc4e9204d47b610091eca3fb16e459151fb83261a3426546c9876e10aa2f2c6e90939177e2f286c90bbd47e61008518a3ef07fc8fa4b35966a129c4df51d78692080427291e723ad47d63838386a3e71ce43d451f181b60aba8f7c709070d47b68a6912d035147ae28c87ef0ef947a606d91cca3cf1c241c3910fa21e14628f2c0d3083d478e02d808ca3c33f142028e14a3bf100c70751dd835244b428c51db8f56206a8ecc46f1f4d475e1b38b1aa3ab1f8407f8acf0196034c13782af0b9e2c8a8e9c51923a31fbc40c51cf81b609bc8e6c5c5055d472e2e782aea3931a7c40887e8a38f453486680fe8eef1ddc3ab51c5888225028e1c1891679470602d805d03ed46fe007875482031114080914ca317076c3fd518181fa178439d881aa2f30064046516f876e12728b5c0d301fd45762e185eca29f037c15551418882146289fc8150bc144de2e282ac8f371e6c3f9512f8256182c16e511784022d0a88ac1a9015e042a889c69d0a8e1a7a013c37b004d1b1e02086c6885b0dfc216422b8a9a08aa888c21b2315441e1be9136a20b154c89f47878a821e1a880c37f22dd43f6100912ea1e700ac87e50e980524502871c54721e5435e1b89110a18b445488950a187fe4572837c02d22d529ee33f9106930f0ddc8bc483d86fe460241dc98714f520e61b8914e906f144c88b48318b0e41ba417c1e321c520b61ce90d6905700d487448278a9e08a2410c0372201205e32286668fe31c2c88247e58a8a08a2164c21d0591089610b822487130dc41c4429f86ee0a7a134c21b04d109b610d826c84d7086c13543db873e0f6a3f0c209218914662848518875b0e741d643b3873a0eca178c37505e108e610c8238846b086411a4237843208da150c37705410a8e1bb82a2853b0ddc14e4227842e089a166c21d05991eb61b890a0870b0dc41c243af873a0eba1d8c39d07610ed61ce83b4897b142c25e441f8a1e107a3a8c7ad0ea11eae3d687aa8f371eb43cd47938f5a1e4a3bfc7ad0efd1cee3d6873a83b71fc40ed47498fe21d223e5c7f10f951e7e3f887e08e731fc439c47638f3e1d8a396c79f0e59003e3f2800e8fc71f943f147318fca1cc240ac81710291f2640b87c8902320c441747dd90621f723e1c8310f851fde41c87f68e4720e439147db90721f6a3e2c8390f891e5e41c87968f1b20e43c647fd902220823ebc8110fad1e76408879c8f9f209c3e74783904e1e0a3eac82d0fa91e0641687808feb20ac3fa471990561c6236ac83d0da91fee41d86d48fef20dc36a45258fee14923fac7f50a491d5e3fe85248eab1fec29241db8eaa076a3a9c75303b51d463ab81da8e9b1d440ed47238e9a076a007c723001d1c7e38f800e8e331c64007422d842e151c11651bd808a122c1d4433586e60cd219bc373066d0ce61b98338892f143424b44218a1e10828cdc37b233545ee1bc917aa30b087c8c2518d844246328bec37b22f944e62b69138a29b082c8a651098e1244228acc58722b145561099154a27b182c89e51bb8a9643c287fc39d21fd43ae02190ea829f0dfc0a742ad86fe0ab2159c37f056510c628a84308857145421544298a2a10a2217c515085d0bfe1be82fe86070df4181430586fa0c121a3c37b068d0d061bd8340867f0dec19f4251843e0942126c21f0499094e10f825285af088c16b42db84460b6a125c21f04951276289849c85fb0df417e430186fa)) (q (ReplayFast.packedGroup 6 0xb148248839036249142ce8281053e19cc33b86d3868a2c2a31fc2bb168e0ad456788b716961bf493182c524fa2c2c1a686770bd216745a1829fa4f64812124cb43053e02fc06380af1636498c16288b90e1249e47ee84e324f613742678b4b168e2cb459e844f08a2008c31f8fe124ae16c42d58281159e14ec12491008c7f3f742ce840d0d8a120c7e1429f9686384c1628fb916360a7c567927d16160d345a588b7168e18fc26684dd081e073459684851f8518fe7ee914d09ee1f9c59e87db0cf6060491a84bd16460f4486e429f96361c247099263058a034440d8b470c7e1c342d785eb051616d437182610d860a7c26691ea8c7f498c58d8709058a3ee45a5834d1616138c28c90d70fda0c1c86591d514ea05de037825e825b033458d894124c628ac09682bb056a2d1c56788b7169605dc0578b43249e139c31f4177916e2d2c1628351016e38aa096ca2b019a2c6c1628fb906a20d2c5a58b0b025a2b3c137917703d2064c0c782af167a17242e783eb16460f4c7ea412d928228ac0668b1b24b202bc931810121961fb45a1870901db139428c40cd92820334162821124de2d1c8a98b4b22e60c1c5a192630da60ae453a8acf06262be44df837502ae03b405784e30b4a45343f387e90fda1f143e190cb025903b615c8acf1696142416291c3229a1fac3f387e90fda1d0c3e287c3219603b42d2812d8832105c1d083d121ba2c8c2dc80d3084203ec1d5806f079103b607680f10e4605dc0bc812d03891b4e1628211072e1b6c37a926f168e454c5a58b4324c6496c567924916161b4c05785a51fc247f414082ae8da72d2c8e1914d0fda20542d285e10b721b4c59140cd928228ac06682c5168e1c541cb89bf03ba0e4c5a1850924c61e143f390fd159e43ec92485af161648945a550fd858a0ddc0688a7506262be40ab872302fa05ec59e8b0b0d1a4a323c2d24f246e2d2a066c941058a2d0c515926324962b3c3c28a75248e02bc9248b0b02f613948a691ed0fce43f406980cd16454926926826f072e07740f09248a48f29d49258acf058a2d0c931927d161605ec05b84e523da45341a787e7169643f438780cb01a603bc1c98b231b4a173c94451b983c20e5a87ec2c5168614241b9817b069e1c8c5a5870f137e0e4c0ab831315f11e16515924b159e2d0c382926324b202bc272914d1fba1fb486580fd0196075406990fd1646437492385cf16960abc3c289bf09e646e292cca2b016e384a925c2c516861c1493180d10572496405780fd24ae432c2ce87ed229a493c5a5870f2495496615c8fb90e0a384c92c81a32299484616780228e431c548a5471f84de45da0aac0db058a22e405792531616484413786e305560d1411e818b2451054e0aa815305961c8438f529184c247160bd91c4a51f0b140bc817b16164a368818342830b060c0c28022a51708bc12e46378e0a139428c87e90fda204440a8213058a4a1c1cb8b4b0db616942f086cf0b7216ec34f8b23159e0d3c06e8636a513095415851c5869e4712943c21322a14a160c481ca8ea7432c3a947c78fba1f1a941c18302820722940c6d90dc21b0a93fc6fd069a485a8fec0cb01ce47f48c0527d84de0a1293dc2c509c6133c5a58b3d0e1a16bc88f527996361c2445c84cd036206ec28c90d70fda432c07e81010196034c5678b2306fe14540fb90c722c549de1fc8fc8a4eb192c379527387a649c62de841e8c0b1814379526f842249b638a8396a4d716f414f52698a8a08942bc92678f121d6a369c0e70b9e0ac438282c509c6169433b914d23921fac3f6834d0f1e205458d85e122e61b4c53a8307045e08ec57c89bf02ae0bc2932c26f1615498e1058b42a4c3165c13d525f84c20a1a40dc0af24b62c6c38285bb01a20b14930915704c20a2c2ce85e11032206c39c87ab24bd49863be91310e721e8492fc0ff221205d44df525b8e0a454c5a5925b015e49762d29256a4b7454c5a582110e0a0b148e192592299470e16284cd09a2470c0e552598b761f9c3f69131102a455c2f082610b3a0a2a92bc0d10b76460292ac5fb0c61494e0bd834b035149461a886fd070d48960fe924f11770d3c91248b78e1a16bc87d463f8fd21d1c0fe82c506a248940d48b0b02f205f41378b3d0d1a0d1231bd20f1615040606882b501f903369238b4b09ca45343f5878f0a2a1c1405b82c511720de43878397072626fc0f0830706262be40ab80cd05722b3c2e782b1241e08bc11f8b0b05e205ec31b90fd0de604cc8958b2d0b6218a41d28558819b055c272914d0fda205486587eb0f1e1c1405b81fd117622dc08080fd00e601c40ea80cd01a243f4567812f0b9e1c6415887ff045e0bc4369863f0bc2178c2d18578a48f13948a687ed102a432c3f487470fce1e5c8988705016e169492882b9159e039c2e7920f16160d3c923525183fa448407e85e1069e032c06885b51616483c567524f89ce1bec28c524d84de1b5c36d834503d2483a925c2c5099a134c36186811679009e15c8026a493483c3718344a48f139c0bd867723da4724057859d058a0a2c1309157159e09bc585817b238b19dc19c42c5858a471453a923d818a482a8e2cb43238a48f2921c7150bd948fe1c3869f10221e8a91ec2c512822d0c921923f16360dac5a5835f161619dc91e82b5159e1c241058a750692) (ReplayFast.packedGroup 6 0x1e2e2fa811718b20b2c3c581110e7e207409d830f0c2d3166185830918b132ae8d4813a98b304ec8d48616976f2edc62c4ca796320ad45664ca38c020b6264fc34b1619325e2c19168983b436c1e14be586fa0de418f4bb7995615145db8c9700721f943b087b50746119c238846908de30746538cb1024217fc8c484bf193e0fe45f28c93837e428a647c6b50c5d322e2ff86b50c652ede65592db19261bc41be837f06f2323c6578ca3176e022c18f8c8b0c12175c58c8acd056a24fa651cc8f195e32ac2a292db06fa0de401587e50eb61e24974857d0baa328a647cc8f1926096c64dc555259d323e655854525b60df41bc846725e2307464780350fca1d843ad873f0f1204ec18f86570af215740b88c9b078a2eda50dca1d14360d3451652f199561b7c376848f19624bbe33392ed8cb60332975c13b21ca1f92974c657063d4b9e01a813b21ca08a2972c6df0dda19ba971c55d22e14b8632f80cca5bf00f424392dd8242052a96dc25919254b6636f86ed0cd54b5e114861725ab1ff43af4c9386fa324c53152d3a58a0c72649c37d06f20c6c64952d18aae4b3e01f83a8a59b17d430b4c8f86f60df4089811705ae323a965c5ff2311324e1bc8c93259326141848a66a58f0df41bc831aa58b1b7c3768666a5870df41bf92c180be092a8e1c5bb23854afe1b986770fed1e363c687a0a42f1c1c10482bb242d4af691c82289cdb00e401a8e6ca577088410f82ac8c131c442f346058c12181295cc6770d3d2c6e01191a116354ade01a8224a56b02dc0fe81a8a5671884314916ca5630abc1588273047e14ea938c0d524e14abe36c86e90bcd4ab603c92ab8e4e08a2954c0d701b2008a953d1f307110cde0bd8677066d45de1b09176a54b133c1e9843320f94a8e1b28396a1571b6c85582b0a54319040ad82f0a53f084c94ec319252d4a6e2778834a53315441d152978e260e6241ac34f10694a56864849c967b080459e5293861a055c947c63b05e14a2694490350cbe427a944c65b0cc240da93ec4a9095e2dfa82cd167214241642089086825304a409281f6a4f711442804a4589c613942678a449303138c272898096f3138c27284dd147d25665bc8965086625625bcc441086e2de23eec0e50b861f7293cc1870689499636b85eca4c7498c5cf896908762dea931d263088a10f45bc526392ca10e44ac525b8b9e039c2175259878a096a926c3c504bd492e045810ea3df08348f7523da46e48f4923d24712ca10fc4b45249830e45f2923c44108862e7a922c6010c61487e10491570e0e44c43d08388967b05ec33d84d306722cf40d44b2d89de169437c8201087e493c5969124a42307f437c80b724b944860fe87390e924482902c0b703fa110492791fda19a03f238fc1870e3d04b6382820b025947b6071824505611d4e3a980fca3d7154c31651e7809a08e2860c5cf2181475615581ef0609472e33a869ea3870ae42f051bf8b4a44928dac7c90fd946060c18141038d44fe0b2849ca24b1bec9025117856208f41228320a1fb468415850c181ce0ac25a5c01b02892d1e26581e921b52d0e0a48ec0959f0c4c1cc86d90db62b3a3a5c74b03512cf63a48798966b16ec1178986906b05ec33b883503512cb63f686cf227d2c8e026855f237d2c6e13882ae961707a42654af98f12149253ac23b055a0aac3748a74959f08ec1588a7583de0c0a515c359249126fe137894181ce472a45cc00f0ee9206e3c487b08213073485a81cb021200f404081848deb010c8d34673807a4704046417983d2043a066c673168e2d0c0bc8b35019919ce066843f168505e60bc8940858b1d1c0d44179819a11045a14155841a479a066c2c502aa0334062820f22ea07a40e288b901b2035c085803d004605048da415582f21bd45a18673058a03340bc928716360adc5678a750e0e206c515911709ca1464896815490370b1406681790ce64a1c58d8a2b222e48dc5a387071686139428c8b1b058a0adc5968acf069649941424673968629d416280cd02f24a1c58d87091456139486b830710362c8c05e834b16161a0c45c867304bd1bd691b8b468da744947e14673a182458c0c582cf068518de29485350c6105e65158b4b222e13bc06682c502f20d441a78b1b1616084c8a5839124922d0c37a86d7159e142428c83770fce29d41898af9137e055c045928f221a032c3914179968628ac5a58637168e1b4c58d86fd058a13bc82491170a3214043f487f30e8e20443d583850ce602bc0d4925302f22c2c3468345050217a2339cb1b0dfa033416288b902162cf434f86730cee2c2c53a808500fe458c0c98345068643ee13a9210967b16742f446378da62c6c37e8637222e0334596924f16852cb658d91170fe61eac59683848da7445c27780cd058a452c3908b2316861bd436b8b47015e14642d287e9209a1d1c14081a902f205ec3694637a22e03341628fb906a22c6c3908b430c6e2d1a596cb1b11720adc53a921f159d2c8e066810b011629d240dc2c51f711f761dd842e8fb70edc1e341a5826606923c2c7dd0fd11d0e1c3863f83520a7e3a487a8849348e41d1412d8b72034c8c040cd819a2c6c4a09263058a04b412482bb056a29d45a38acf116e2d2c31f874316160d3414f8b428e87171492685ec853f2c6c45b8b4b0dfa49ec28c87f30f56))) (q (q (ReplayFast.packedGroup 6 0x4bfc6808d5d19fa183e01c82290aa61d843ad87b50f120e8c97184670cae167e2ff863087670df41bc92d284571f4497f822b1a3a34d46348d3b0aba0ecc5df802b19fe08a21d9d2ff1a3a15749618255199a340c2eb865d044e499c2ba422b8fa24bfc2cf85f5105a08ac6368d591a964bfc6ac83f71aae2ec42c18bc5197508ae416822b190a00e41d98bd52586095468782290cba1d6c3c492e2876700e42ae85f5043a0e6c0278bd9186a1c6c3fa83a3076211d420d83d51b1e35b425f92fa845720b42fa822b0c1e2ed42ae821d07360fdc6388bc518ba160c1d987548c1f183437886df0dda0dfc1bc92c304aa179c6308c650cd2175c32e8aeb16ca022c15a89688b3f167c6588cfc8b3f32c4677422b8072085c2ae839b045208ac3b0875b0f6a1e241d192e30aee183c2cf87f48fa31f446518d4499ff1d6c3c485770bae3332677d2ff19da33fc6774ca3a5fe357465191a919ff318c67f8039045215743ad87890aee175c66251a986f60df41bf8d7b85b20b5c298801b04a535761bd837d1ab9328e1bd837d1a7e328c6764d5d99de328c6ae4d4586f60df46cf8ca319f91f463e8882d1a6932d60a6836b0c6531ee04f827a975b070c143482d9b32100c6bd47d18fa220b463d8bad1a7633342eb8793044d2eb697f8039175a2f546ac92c304aa343c3f2875b0f1219849714bad807231ec1fb8bb1178a2eb42c18cb50bae2f2e3c98228975b0fdc5d88d570be22eb25d8c03918f62ec25d6c03906fa0dfc8d482290ec21ed41d1840d0822119c5e58d45175946a601c8c7b06fa0dfc02f82530a5e08a43ad87890aee175c206841119ba4b6c5f54d5780720e6c63d821d0eae32263b1822898f74bfc1be837f0ab61574129805f178120b63e8837d06fe31a45da8c89190a017c129853118f60fdc63847d1a5fe20b43e88d1d18da35646a5c03925fe08a43b0875b0e561ed43c483a31a96175c6684d4b86fa0dfc2bb857d0ab6094c02384af00f11f463e88c69190a0fdc638855d073a08745e28c5d0b060ecc3aa85f118f70df41bf840d082231ec5f0847f1a8b12fc050846307d2006c66ac52f04a50ece016855d009e1ef439587b5076601e425183a28fa31574027802b0fa130d601592bc97b300ac3ac87e4978b0dec1bf8bbb8b3202ac13d4bb184521d6c66a8789138b175c2bb482d9a7e357464480390aba013c3e8c2290eb21d843ad871b0e561e241d98079095215e2059cbb725fe0df41bf80b30a4e14ac129801b074a2f123c9d2670aed1cf62ae857910121d8c6844613802a0ea224bc17125d50b7e08b8729235243a2059cbb71a8a0b7c0598d4b092e184c5d88bd10e7a120c5ec478b86f60df4651473d8aba150432d8579100a1ff43948cb117751ca62a092f88c270e746a28d4b08ce1b9c0f5804f0f16120c3948c4b17b631542ae85410cb615e43ff871b105a106c658847d1852311c10e85f50c261fd4265857f224d1ca60278467005205c403c87290e7a1e4c6cf90e91962045c67e4793805205c44038cb11a024bac644478b8dbe1bb42418666892f2edc97f8bc109062edc97f8c3502e200a46ab86ed03e2127423386df06fa0de43338d5d0a82196c4f589c513a219040ad8cb1092e33bc3e887930f164a826a5c4851a89342601587e48c2715042bc88050ffa184c27184d717350b7e16f92ff258609546a58d7b1a1231dc2ae8661188315142bc8bbd90121d8c11340b3976e351424280b292ff0d2c0aa4965895212c44ae496192c2243c253896481672edc16f8d4501663102403c5410cb6201a059cbb70de21b7c376837f06f202cc961808b04aa17b466d8d7b1a1219bc0b9866113a224c44fc40b3976e02cc5e8897f02e62ef497f8bc10aba00bc1be8379176a1514114875b0f124ba42bc497f815e25fc0cf847d179525fe5e881e30dbe07ac376847d0906071c5ec866712fd02ce0178bb708ce0dec1be80b302e24c2402780790e521cf4981930b02260b5c631530f8cde458a986c50f01aa076a985c02f02754c0e0179302a6134bfc6365303822e01e4394873d027525fe32d897e81674bfc1be837f2606094c02380b302e2151401792aca60f1d6c1145303a60602ce6ab804f073a00bc2338cb1090602cc67e53038a6200bc233854526064c1c3b08228a60f013c017872b260b05c403c530386f60df40b892eb05b233ba975c11725d54be62fa92ce8167085c08b80b30fca08a42a78d9e81671d643b087190e7e02cc09e4d45a5fe0df41bf83a9002200541298531178933d69808228978b07c4376849d08c10b7e97f837b0de207cc1be837f085e4be41d48011002600540128045007e010c129852f0a6209ec1f382df26060fcc61d8d45197a2f146388cf5073a086c048804f022e4c0495b5303981a2f6c5fc8bed17fe2eb45f08be9073a087408b804f01321f94980c00f0ec14be697f848325f14bfe1be837f25fb15b40358252a5f31b7c97c86ed0cce0f34961808b04aa2564688cd110cc2197c6cf4d119a16196c68852fb86fa0dfc1f183e50a5e006412952f98de207cc1be837f085e0ee41dd8252a5ef163488c52f58cb6185a979c01901914bc61248228875b15741d652db897e4462967c65b08e6185a8b4c55709124292658c37b06fa04ac16b4caf8b1a16ca62cc80d0b4d2d365b2830d1699) (ReplayFast.packedGroup 6 0xbcc85882da92c325944b04c718a824b3a636c059046d319e32d84b298c7439c1144c5d8b1a0f9a627c65b0ae5311e10b882a985b14bc1274c078b320fa25f9c53f19a22fa6933822897b713ec0c4850497a31d7c3fe92ce97530bcc128489d8abe479a406c55d0af11da617982da8eaf05c46ef4693878601841e7435384ea063c19f429f846e0b043c18768846b08d45f642658aa200e41144235846a0a7c5f982cd180e0d4c636846904c90d4e37381eb07a2132c96542cd86f60de40e08756853f154401c82290eb21db42438c21053e31b42348c070bfe0d4c609429f865245645ff8469180e0a562ff8263897e4622119c0392531066e14b8233033608d62338c208467066c2338297196202cc1bd837d06f233b45fa8c2f006a045c11982e305d60bb4681823504c60a0c69d82290ec21cfc09e8197052a34fc1b68625063d0a5601a8cb119da045c5fa827d197208a43b0873f027a04ec0fd875d0f061d7c3fe87590222160c1a48ba5016608641b7837f06f217d4166861921c60cc41998693053e06a46668295113a1d1491082be84c7152c1418d3a846b33b40598c2f04660b8c68192b71a2633b46178117006a119c1be83790ec21d7c39f87fd027a0684697847f1a7e0c7c2a785f517a108ce08b80350ece34fc1198d13044a045c23387610e7e04f40d0847f1a5d08ce01a81170166203411a419b833608cc13147678a9e17d411482cb02221d6211acba90eb208a428f851b05961d9c11a4ba98eca04446a5480d84fa3402131cbf506fe098c564827d197233fc0594263985e11cc2368d3f101a34ba119c19b052e2ea45ed847119622fb41318be9022e154401c839b06f60df41bf8af316022b2416382290eb21d8c1194c1387ee304a131c11708e2098a614c7230f41098e059837b06fa0dfc5798b0104c62b225d4cc2108d230842388c47101a11bc62a4af183fe1d0a14fc2cb059a0b8c19881a9053e20e2131c2630aa200e41cd8219046233d2132c55100720e6c11482650eb120361bd837903861d5e35c836c83370a5c0cd8d130072154411487610f6a0e8c2388c2c8bef4c343fd43538d6a09a62a9863284cb02cc10c837b06fa0dfc5798b0115920b1c132419b852e32c40f181eb03362fd45f68bdb038a00e42a882290eb21d8c1344233816608641bd837f046509a608b839b15e209a42fb832906a62fa22fbc39b016608641bd837f158a08c438c808f17b10d4e059821906f60dfc1bc82c706962b1c119c23304621d5c38c857f011e09ea134c4711441066e14b8cb1175230bc6588ced01660dec1bf819b19720ca467f8ac48337045c01a8bc519de31ec6918d3b0afe14a429a839f0a9608a43ac8763022209a4348819a84d302cc10c837f0c6634fc2fa86970eae0b2c1198ad0833700d45d2854b04521d643af875d0eda04443ce880d033632e463d857f199a169c2eb8d348337045c059836f0652160c134826d059a0d4c1aa82c90b4e0a6c14c80970bee17e4383819b05d6462a5d4cba9184315445db4ba9975211c46144ba9975211c46104c3b8aa6322a610cc21178a33bc61d83f7189d2ea62a8803901660dec1bf832904522b143ac875f0eb60a4c3ce8789184a0ca41bd837d15de02cc1bf8ac505d60b8c14c829304620e6c10c81170e32025c663837b06fa2bbc059837f158a08cc1bc8afd06de0c7c4d78657040a04cc1aa86fd07121ea42bc8ba903b50a5e1bd8d5718ce32c46318c6917c231c462e832901660dfc6a28ac4852b02cc1b78295052e462a638cbc519de31c41fb8c849aaf355c6344d598dbe0df437683790cce0c7a6abcbe1050632142018c7695e30dec1be837915de2bc41a58a189aa3082493f4d4b846a148c1654d458526318268ec765046d346e00a801d019134562388bb69a1f0df41bc831b198d099611982650fe931ee1bd837f18f5342e3db87630fc9092612487e49a0332e467fc293199933be1bd837f0b1e31ea668c55d0baa15da65dc55d194717742bb4c6d97d22f145ff4c358aba15da5fcc2b905762672393c727256d2f661bd837f17692f562ff853a97a3195c30b4bc18122024c65c8bc51a452efe2a68bb780724bc25dac28f050a163c13d47778b0e1ddc8ac43838cae45c2115c72b070502ce059822b17632ec42a2854318d12ec669a8551190108ae059822b176d1d363c7874c95a714bc2d947d18572470c3bc89868eab0aec15c8ad286af1634893422ba5fe08ac3e883ca845708ac97283568c1f4b24531435786fa0de48b1831f18c908ae11586df0dda0d5c3338be48707013c03c43578dbe1bb43348d11019908ae115835700de4bfc1e543578c1a0d5c3aa855325fe0dec1bc8bb10c1e2f043e88bb519a2341435b86b51a2a35441c18afd0652103c65d828117f12ec62a9837b06f22f443e88bb519c6342c35b86b51a3636241c18afd0652103c66182811819183e3078357a3524bfc1bd83791a3a34d46768bb10d221adc35a8d131a5e2f545df87d1199a340c1c1822715fa1d7c194879d19720d5c14081a317e92f562ae837d06f200ac114875b0f1215e432b9163063e340a5d8cd3525fe34742a98bb5177e00ac5d84bb58dbe0df4376837f00be1f4412985310cde18b25d8c55d0aa608a43ad87890aee15e42e986570b6620b629a862c8fa309549614755a352)) (q (ReplayFast.packedGroup 6 0x4b2a86fc1dd03d204327a4c55d0abe3d2286bc43701a6082441c91f301f542fe0488d8d8b0609aa6afc471074535762a683a29aaf12fc1f44d4f8a72432401183bf0939042610781089a8b194c89f4d4389ce472269fc211254534e631d82ee9a0f0d7c1378cf49a07027c04d82ae99e714648da842099a7079c0ef81c6996701940fb4cab84820c0a5efc11717bd32962af8236846b08d45fa4ca18c0a0b7264ec51501ba07da431c8630a7532660ff8209040a23fa477c8ef094e23da64aca1d162204cc4d84c918696289a5cac34b144527de85f89f7217e128c5ca4c8d8b3202ac27b83e898df0d9c9434c638b8e14ea62dc2b901a211148fe914c98af1c2486b4c5381a610f42dc8420989f1b6c37186bc988b1c2c3334c33899e453260fc2110729306e0ff9252892f4bc424b4bfd8bfe11925f3c6010c592f7e01a8c62952f2a5c550843915452f465b68b890876256a5dcc0010745125e24b83ab078d27c608b85f521be1ca2415c2171056451c41847b184de45da309c4351531117e22f89f108e211cc6a1445f88be119c295918288bf119c28985110c26117a25dc7bd0ec1125e24b85130a2a34e224bc7b1177200ac2898511227a12ec5e88cb31a7e2f7c23384970a492f462898511227a12ec3d88bb91a121d7c3fe87290f622ee42898511227a12ec684875f0ffa17d42a292f51aba14925e1c5572149208e8728be68f631ec44118d4e849300e42a284710491208e4118c1b0f6231bc669803503da27ba4f8c4671a7d1ec628a85132346316c28a851323460f1464c89f10a4a11c42a1803707461ec43c48ca503da328c64649f197be208e2898515196615045e189f123460f1464c865b08de208c62d4bc38a2614442fa913d097527c64f885311786355c2924bc398de32cc01a854117a208a24f8d2f918de313c01a81ed1a9e334c4f7c54513d72fa465144bb8a2614544f541ed8abe157462289ef03da15742af851b0a46156c2898511227a2f7c69f84830bfe307c25d8465006e044c00d83a3232e450c3d78171193a2f0c679811113e12c9659484a716492f9e01a813a93e32ff461f49ef8aba157c23389ef1a7e32ca4f7c46b08e648fc6c6852483db07b461985250abe157462986610a36148c5ef92e31a0632cc25d8467104700e441141ed8abe157428985110a2a07b408b913d13d733cc8d18c9083db15742af8c5302e61bac36e866f0cc227dc28989eb093e14444f8851b0a4614548cb84bb13de133c650923f226a07b45f38cb3005e32ac9674bb98a2614545e191a31771314e28985151a0e468c64a4c4f98363044622ccb30dba1bac9774be78a2614545f34c3f84aa4612619c5130a2a357a615c1f50561309e02692ac9847308c6a589ba9847129425889b6983714945efc4871a05149661c8c1117be306c6278c530a4a15146118c330072342c28892f7187e0e8c1fa84671a8a3122611c51125ee45a49898c448a4b315c615851118722f7c6278c5325ee30fc1cf8c111836151410b8c1f188a308c2928789184e328e2a28ca29847144461c8bdf189e314c97b8c3f0b0e0a046114c4f98722f7c28885152636306c10b9315182215146229319183e315c615839f0a4a1e242ea8c4ea63316042c18c3f2592308a98acc3917be4c646199169262a312298dd135187d4c662888515226a0fdc61f4c2b8a2614442fa913d185515ce3ff8572a62f0b6c1a353158a22145489a83fb187d4c4e62483ef187d4c4623f8d3ea61b00740a6530b803a05126a4c04d21e530e661c8d0118724b240578288987330e46c68d48a613047c0a243b1883a0ec2981c03d230e052a878c55f009a08da6c6c4811a05357e2af855d1a73316c8d18c6e83db14442448d3903d9352661f83f31889348635c8632987334848784c1f8a2614542af855d183e468c61c4d219b1a0ff42048d629943144c28a855f0aba32848d18d488977144c28a855f0aba32648d18d20897312ec25c918a9967144c28a8cb32346357a6abc5130a22355a6c6cd6525c6363293ec045234d48fe28985150abe15748d4cca923463552878cc4907fa30fa6cec54521e136361fc8d329aff047c16e4d6b802600740cb81449a5f12c493e41eda2d207940f6851121a634ba69cc6b909f50ec602c8563076130a661483849823304469c91a91ad60fb46bf4c119afe363460883f3081648fa6c6c5110a2a44d46b583f107de36746c692fb88fa1bd291fd23f1ad54be60309142a5e3120c69f4d458a223512974c55523794b8e2428d02a5a7144c288851507ca0f8c00e853508c94b262888515015616641f552998d7213fa93fc60105b948fe6808d9c93df144491f83d313dd48fe28a923ea4d710fc4eb523f93aa12944ec523b8a26144489e49ef93de12944f8522181aa49aa871d0e30a3104de3a08136a3cf1f543d851a98a22145489a8d01182210446ce517186d61b0a873c705088a4534871d1d10bc542c6955807c9b1f0a4c11b4d5d88ce340a6abc12108c9352e2548b309a8b1ad427d4d038a2614446814d3f8bfe460a697c1c509f9340e090845e97fb0b841654be797fa468c5f34d018a22145467fc58d07c51d0e2778443016e07f437c8351057648ec3a14cf58d1a064c1a24cef8dfa19d491f4c8b843e0962642c7110cdd206e40d857698f7150c330857892cb) (q (ReplayFast.packedGroup 6 0x24c64988ad8920f253c4b44903939e2fe448382b712052b5e15c8ad6939f273c48682b5134d252e4d289f50572242a497c92f056e252a4a7c931129d4ede2258c62a76b0a1c1cb809f03ba4f62571cadf15ce129c5714adf896212a456f53a5802e007c064406d877601b2979c01125e54e7e00c8a468547035415153938b5a17a29c6c6f716c50a7e02c829ea68b3a442ee8e8c91f7154c2d940d9811603622fbca2715962d1458f8af50bee2c1a46dc30104aa0c12053c0a7148d17de0fd837702f619dc31d850f0bed228647d88db056e22824e8c7030709036606c89d10b5a042c04280bd04b64d1410f8a79270711646a7534584b6170c9c649d181b216249de85d101b2042c05e8085079a0eec12d821f00464e0c6318453273d036636d89d12726443406c93ce93a3042c9cd80850bd21ba44e89191093a0edc1df93bf0ba214dc914844d07520f3a5ccd34517324e944fa4b99896212a45c94b5d984603324e8cb5d13a24ed49d293ca93a32d749db8b9913a12d765ae93b5279612944e582b713454ed625884a927692d769db89d1094e2d729f3c56507854f9682685d720954f8e37186db0d7e4f043184ae9856e2ba29f0d3e10bba175c6f353e19bca17646f753df8c020b6a9eec0dd08554eee9dd8b18a7b7132c2288504a7b31b8c13e8343148d4f5e2ae89c496a3270c18589ce969b2d445a653d5841a08041038972948f164c13d4a35948e28d29e9c20f018a041a9e8c01d05b927464e889f8a77f149c9df53cfa75a096a4e8c9d1056e26a29e6c6e30db6188435f53cb93ea273415b89a4a79332ac883539b83be4e6a648cc91160d4f1e4e681fb14694f161108288a787152c9b053c18dc61b6c27986c296bb2b8c15b8b5ca76b4ed456f53bd8ace096a523d3bd148d4efe29485d0a77b0adc50a53bb94520d2c58453ad8de21b8c37786db27594ee62c883e6a76f2e7c5b082b715cd4ed65c982b716b14ece37886ef2763027404d81f6923b1104219891ca75f004400980e8a75b15ac1295379a6f21e824eec4a513b9218e252886282f307740bc53ab892217fc31653a983d20d1a9ccc1df2731492e06e924aa74f12c452d53a5894a27a212bc30704ad4756110821f04464752349c693078d4e8e3e587a8a7430ff4938539f8dea0f3a9cec30105fe0584127539b83de043a9ccc1ef02194e5e0ee8396a72b087c11182fea6bb05948c8935c80ef00ac03b8d08a7270c4c97a4c638b96318a9c8c23b062e4d329c7c23b062e09729c6d1a307994e2e0b28305159f088c305853a905f0c4c567823b105d4e26110821f25d54e1e225853aa70b03a40fb53838aaa0f3a0afc15f09391f1e8cb87c723914e060998a12a6ff10cc679537d816e0d4486b537b89ee480a9bcc63b257d4dde0b28304a6eb12c44805373945204cc595537180de096a8ced19d0a314dbe11d8258a66b4cd455b532fa65e0332556c4a7155931b6030842a8ed71dac6364b51861e0c245a8415f82be118a9b6c3ab1a894dae55b84b1132934e60ab8d38a6d3132c0c68460a21f1c2488787aca6cf154c977536584b608ec18f825ea6c715749344b81894e2e029b0c02b21614d7e1488252a6bb35149adc3b70ba14d66863830126af049c0fb50b7a16e389c70e83f71c3d4d5611d831e876b158c1da53538326062c2315351a5f208a29a7c02b1a12013c03b534d82ca0c0a68ecd1d0eb14d2e1b186c2a69331643ae52f9a5f21d62866d0cd01f531b62b18c6c989f070c62753078f024c1a8e5c1ff06a220e23a5c17d0e96472a9a3d1a322760aaa9a2cb9f13f22e662538b98a6872c8449f843b16814d060668af7061a26f285ed0bd2056175c8144a9b953610cc55b533fa25e0c1299ec995157a12a4555533b932a2a8c2568ab6a67311340114b8fa66227e45c784ad173d4cde0c98346a66b12c455e4f0d9e1a3c6c78883f51e494cce035824ea643019c990531581be4c523c6c703040a1e324abc9570866258a998d33113ea12ac4f05331896212bc5c4532f968212c44de532d920a4cae49e932989620332993d0970bae4262992c5d720c54c8e99185dd0bb23b22991cebf0bae3af2868c6db0dd219ba3dec05f00ba0c1211bd0d1046d1dae3b587bd21fd4c8617c8250a6374c842ec931aa6433c9c2ee8f20a63f0c1418d531d87fe107a98dc5d71e3d350e33b8d42a63312a487f478da5261e341c25315813e0aaa989c55f0aed4be63b68830a5eb084c1cc52ef8db61ba43334f178cce0c92786cf171e1a0fec7844f1787ee103478b52eb81b60aaa967c30f13794b2e201840b1bfd4ac678584111c014a8e0ee81e9020d49ce09182daa4cb083c0e252578f12196c2be5253841e041a363c21f0d8d10b689d842c8eef0e7c3bb4b1ba5762c6a928d16d2561493e3719264a22f038c88b523f8572495a6a7c64b1a9d08d66588234938b14fc4e25235806a4baa3e8c5bb0fa104b621e812ca423110c908520d8e0e483290dc209243527de4f389f698b7082c62d5223806a08a28d9c543236531ee2af8c7a99a314fc668521f8576487a855c0e32155472606a9272a32f060491a4101841204028c2c20b244530ee23f8c3aa3071c541cc4cab82c232aa19bc34f066d1c7e1b0871ea2ef07fc928506f8402493a1cdc39b20dd20c610d88308f5b1c243d6513f890e) (ReplayFast.packedGroup 6 0xfc480448ef881e100471048698cbe19847f6486593c62e2a431c86311de21a2431c86310ca12a447548638962218a82ec40107de3f02653cca708de11c474243e38b220f8a71fce3f07e6101482e4e3f9c6a0fb471f528d803e45b290ecab9155212a44c951dd9dd630847e149e193c22e228edc46b08d241928e9cfe51fd23e844f88e7ea3a3089c96a861a9c73017c8224b8187ea38e254dc409081e3f0a309ca9b08f310fc309447788ee3a1423a8e7888ef11e423b8fca96c3036c08349e196c2278424f89e896c312b45c049cd939a2d828e4c70523a617825bbcb77151d47164ca898b056e260a556caad132e12944c74aad89622ab24f3c9e70711464e4ca9171894e2aaa8b3c4a315512a0e5418a90a23f47d44f3d1db13cd442e110828696e3129c5b8488d90ae2234253888e80eb00ac95580749bbb37741f684031bc1438e2a485431e4d42862a2854b0aa241b282cc3ed1e9d41162b3824ea07b3fbc23d8e82a0730fdc7744dad8abe49a26a5c5f50c31329e7e584731cf12e0e0208481236d2a0e541834b14192dde55b82b714b52b6e1a58ada96bf1c148714aeb8c162baa5adc0351b592d5e2a5822894730fc42018fc093cb279451c4af1a36a49c256dc17b15e12b5671383f3204528e69ea93c693870c2c18789c287131c1c1c449cd96b212a44e649fd822e1d9a4f3c7070bc1177e8e885de834b07ec0d249e39706129c4f146cd8d9a0ce24eecd2f13ce27744ef49f393e610041f7903893e741141f6903c93db09c405e828893cb4f5410281ff12f9276e137818706be0d124e5c26f06c20a1a4d5c0af05091e6e837879b2389267e0c693da853f158c14f499d8aa62f9a4bdc3f9203925e62b2935a92ef0dac88f40a78de21bbc2c9827b014e028c0fb4975933a0aec56d496f89e61af24a3c20b12e922ee8b390592142104c207905c8bef204495c40ed86d60a3a06cc0ed0db634fc06c40ed947217dc06c80ed0b5e0d9c45d86e315b24f142e085bf12ee13f49e6853a81b303644b78947120925d605b84e523b925be4b78975019925de07685af0dc622ec8c985ff27c525d625889ca92df0364995494793360ad44d848bb8b5a0a3a37bc221050917de45d89bb1472251c45d8b450b86033437b86db0dd217dc189839307320d640ef912f060117de37186db0b6a2bd40ab85f706b2276c1cb48bb928e28e4994899f1356033422086fb041622ec4b785c312ea1294255897912ee260428c87e70f8a11248e4897a917741bc36d86e3117626bc1ac8393072e0c4c4edc1dd251926ae4cf820b147227f44d584410e02170c4ed84a5095627b44f289810a321f9c22487c5239227ca4cfc0d91209251e06c932d1396036451c85c3265a0334994894713622d7c15a8ad512de267c3d4843b0fde41ba576cbbb0511290e3cb92909473036499680cd2216285625893bc93a7169495c494793560ad44e940ed8db603b469f89469397272c58b47338e064e32076c73301da26ea4d0c03b01911cce4d085bf0b86449c06c92f3128e03b405786e3246e03345ab8913142a28e410180d1086e2bb4037803b01f60324399809d0f8a4724521921d095229025abc947019a03644d092370b7e170c89380ed0dc602bc49e81fb25e62b2c58f80d1086e2bb4037803b01f60324399809d0f8a472459c921d1a952bb69e78add8626097a4a3c0ed162e03b44a389cb856a2b2a4e4c25f05f2096a4e3c43716ed25ce2ee85d9213d1d563aa897316ad268607693bd128d267656d82b515d925ce15a8adc928f0364076893c925724ac4a3495ba052196c816492b92b60adc49548598b1216ca076cca708821b6c07693d910b24f6491b80ed0626329c10586db1a7e4f642e185c1019a1c0405780d909624bcc4c082530a32096c3f6806f21964fa242cc39302ef0a0c2f440eda7b2170c653844112e6033405780ed018e02fc42c87ed219605dc9f448598416170c38086e30db612c428c84a5099a21642d7917081db033425284b101b208549ec85c3194e11044b9820b0e0202bc12f93ad00de00ec06493e92766432c0b287ed01da25e24b9cca727b2170c06686e30db625cc06380bf0962129425588590b5e0dac36184f913420ad44e44859841616d43748859056a034443089d3138e272c271899c90b3082c2da86e910b226ac4cf89a309c6034c4ced29507562b824b9c0cd094a12c4653820b27b2170c38085b5063e2d6c4b9899d138e272c27280d126da33ca9f4c20b01f612c406980d1133d0f2637a83c892a30fdc83f4933926625429eccca72652442a653c0d9194e033295ac4e525694f2e2d8853aa75b097c12c805f27594efe408869aa19b433428c53bd95960ae45a0510b93360ae44de4ca7896224125fccd1b21f12d9e1db8d4496cb12a44964b5f861e2d6e15a899a95d704ac2314ae5819a24e4187890495b72d9c15c8ada876b01641da4ae18df633ca56cc36702b12b5e4a1835112212b5615a820913a225bc1a889aa92bf257c49449cf994e0aec15c8ac692bf24fc15b8938929f1b8c36d910a926724cc15b896a92930a4c4154931920e24bc2588902925b253c4a4892c925f24c4497494f929e0ae415a8b5a926324c415d8ad6929f2b5415d8ae0925f24bc4b1494992920adc4af493196be0ad45724907920e24c45b282b515d5))))) (q (q (q (ReplayFast.packedGroup 6 0x1c741f887dd0806101c20584471a4a34c45fb84bf25b614d46d18c31191231aa223c71d081617543ee854123121c7420387dd0cb617542a087cf00860ea41e2847d179a111c66f471d8fba15043e78b6917ae1f645b983a90dea49f4012803f17c62f745d7865b08e605c438e8079001a4b9a5b9c47d0fba119c5b987cf078a2ecc01f8c670fa61f5438d881f075a12145fd8c370e5233c4111812b0c163004639844925ee0fbc6a34c0198c610a421780a117df03940114b738fba119c63387d30e360eb43ea881f0f9e12145b98c0917ba2fec3948bef07de088c3058c010b1a14ec1de83b918e52dce02183cd187a2dcc228844f089231cc1dd8c63281a008a639c50f0a1a14245b74c3d8a1e142c61e83b70892237a61ec50d0a1223aa3eccb690fb21f3c3ee803f07520f14233840908fa2ece6a983ad281e319a3eccb6917ae200c5b487dd08122ecc2338bcd18ce1f643b1847d1a1231f25e6c47d17992ece5b48bd7079a1f3c3ee83a9176614342848c3d076e2dfa61ec50f0a122daa5d9c3f300262ecc0798c7318ba11cc61e4c738a1a14241db895d010a2aa25d9c473176531462c6853a97af31446c88b690fba1434284865b08d612cc3e9871b075a356c63983c517ad31ce3ee850d0a1231446c8846b0cb612cc3ec87631a12321a628cb690f9e1f742868509237a314432d847309661f643b1847d075200943f28c8696d3333c2028ccf16d21f7463983ed1add31ce20083d10a8236446b984bf0a6a368c628803723cd2da63ee840508022da42a083ed18e611bca018bb718f92da61f68c731812150425f846f23ce2da401b848117b931ce2a0940518e5333e3ee854118d6333c2ee93fe8133143c28580990b0e0f6a5b9c50f0a1614342848b91076e2dca644c54108e600d46338c890fb1305605d820f02191f3e3ee853d0a5236846ca8c1519ce17549ff87ce977b2ef42be47cf880e0fc463e92db18e5111e287850901f2111c3e7857c99cf30542aa853d19ce177432d92570afa1f5c402525798ce11ac2398d9117063142633c50d0a12319a8c4d25717c530562aa8c15190e102c5f14c158aaa14f48c48c150baa495ea008baf0056495c5ab5401878a2fec2b9c55d075a196c38d8572a3131554a00840b19cd36566d08d95181e15542058d9a9b2b36842aa8d9b0a52101c1f88d949b431f746d09188a803143c28485dd1b3a03dca00518998d634dc29e9411199e143c28485dd2312111aa08cc6b1a6e14f422193ff844e495e92b875aa3134ffc1134da18fba36848c49410a827100c6c854118a7a100463e94058072479e286850908de196c8f383a2a31310148c48be30a524b6c1f68c72a3cf479c25951898fba14f42378bb696fb01841e34b698a1e142c2868b690fb62df26d1c4812311098e24082629b43100420283ed0a52303c6cacd8b25b635a26b9cd91182a4b6c6b74d41820a3272675c0a10045306604f80228fbb1f74a028d408fbb50446d08ceb2826306402183a908fa365420383ef1b4635cc2c692f7224e028422884490fb9504e20583f30812368c6b98d950b1a11f46ab801307511f762868509172623ac3ee54118a5215546d1840b080e0fc460c8d9525b635caa07c7d70f75503604d80a121b50eb6287850d0759502e3eb84b499d7177467554098242008aa03c04f075d1f763ee80229007121493e47cf8f9e200aa02c4050802100c1f68c191b2a368c6b99403897e4bdaa00c44727ff1f3c3ae53fd8e1e0e4a9fdc4e706a246129fcc7050a31443e106910ea497084c92553f78c3a188c63153f586fa1924379522b8b5248aa9f9c5c50271301e0558c06a15342a412953f18c9e127296bc54f25ad038e0718250a7df13bc26b8a24a7db181c30186f28c97192c30386f2a7d7037c15753079b3a1d743c182be8bfb4c1c15f45fb8bfa17ec37953e98282050c8d053e38c8a190c29d53cb8b564f2a07fc20901fd4f6e0b2933ea7b3191c33352a7876e45bc0f7842e81ff4a9c07f438985760e220afc6810cfa1b8462286250c46057c1de912aa7ab189462253cf8e161af29e6c61d1889297624183a880fb191c24e407b80fa000403d492b9236297449282b515211d563aa892a87d716341f553c78ad21bca4afc9cf12bd246e48d82bb056e245a48dca550572246a9d9d2bb0046468402f82b08567087c15953ad8412447a5fecbfd09211de610483868bc316ec2f0877905414e4695380fca1cb00d41148135a1ca04d28f9c5ff08b90e1610480fb23e60e1223bc4771f8a3fa423d8e7ea71b0d948a5537b8c4a1b1627c86c4a6db44bc877535b82ca3514924933ea6031b5c37086669cef414c7dc44978f961df209fc497182104e638885ec800b04fc0028138941b4c041124a0393fe283415b8a0297b72f6c93285048347067c0d18e76a69b15542d94a7f94062a541a78a7ea6670a9c71c532b88f6308296aca5f056e2a4a6afc0291abd484615c9210a1c715448714b83837e2e0a399c7010e6534e63249390861b0c3469c43358b7a0cd2955c68126f54a46329934ca49315b4999436386c6492225cc50b09714976221925c82a7055c0a9528d88160fc470f511b8aca14ea71fd11b1c7e100c20583f11c593fb67f6928d0806102c70e528d9c4210448054feda05640442028e269717173c94693b893c7) (ReplayFast.packedGroup 6 0x2eec6918093016602e415c8d3517624c4a07ac37f06f61e445dd8d2301260e7c1a480b30432078c1be8379185e46540ce811701721c6415a8231145d0156634805106f60dfc02a8cb917760a046918bf5012603d2133c37b06fa0b5a07acbf5199a0dec1bf8ac500620894381875d0f061d8439882bd069602e202ac37b06fe32c46768329158901466668d1304fe1e4465c80b3045e2e941b78d3501ea0a0c5fa8c6904b22f040188d9d060e14743ac87610eba0154028876d0e621e0c1338703057a0b0405c85db03fe05ec614470381ee34a207acd1301ea0a0c5fa40f5999a02cc69a8d1304fe1e4465c80f51a4620c43b7876d21aa1d646348585800e1f9207acbc1015e33340598d350abe2e941bd81f303c60df41bf8379178a32e43c88a5314a231a45d880310fca1d643ad876d0f1209ac2c2810d14aa24ac48b891b0b5e03d42ba8a6106161c0c9bc89d08a3b32e4059851d0f2302cc1498cb88a0f0e8486284050802392a22fc11b073b00f40a541a3840a08244854199834637c40d08e0c801f003c63f40578436024438c400f982215140078d790bba3382007c00f1a6607b42bb88090ec608a401a92e31891014e3c98d08801f003c2888515226a35e41f68d64801f2e6c5e78c0b175634cc1e28d55001e35946808d9323761d6c3c48c1119a235e2007c00f0a8a3042007cc0b01262e6c5e78bab1a660f146aa8031042e08a461c845f1796365c5c8803104521d8439f8093073a085c5d38507172e003c973813d25ae016402b805303f606640ed879125261d9c5ac4bcb8ec20f146aa839d18722e5c0078059027d2eae60583f91aca10446808d929737302c67080f1173635549a78c1097372e6c01885130a2a468c6548bab1aca4b24660829312b92eae1f98d789737144c28a804d009e46a25cbc11716b12e462fa8b59a47633ea5a3c43f27f12c2e2aa8cae9483010c064495d812214764ae851d0a3608de11b826a92bb08a441987590a42254e3b6826a8e7b151439e48339a3a08a23edc03517951f3e38a85e68e93189c30f853a8c570dfc2e686f28397083c06281ca832317fc241862a831b06440c641d38a12143c0e98b1e888f00ec67544278c8e1c4c33743df86ca49b21eec5350c650f0653c81388777084c1c841d383a6111c5cd41d3877617fc0e983bb0782155c3ed43c183a60f044a985070a120f7422488e687bb318c1ef8be30d0a14ec1ee90db03e6126437943c18782254c1dd850b0a1211fc5c243c183a60edc1dd85ff0a1614241e088f103a6254c5c2874918c610bc0f7842707764fc42418c0f17991d2663383ba884f142428583c111e20eec5eb8427085217fc6314427876e074a1e0c1d307820edc58543c183a6254c1dd85070a120f040f98427084a17ec61e864f0892239c62643c183a60f044a983bb0a1217fc22484c711ce30c436541d392a60eec285850d0a122e444758b7f03a61d245cb86210d0218a46318b4707ba14ec3e783b9085d1f3e284850d11d6254c5bf83bb0e922e5c31486210a162e440e9868118c62d1c2128483078d1d26286850922ba2e4c348895316fe0eec221895d01ba1d2424187ce8e93254c284850d16fe074c8ae8833172616943a4869111d6142c5c883bb0a0e0f7421188fb179a2eac2ab85fb0a7520ce284850d1726110c4ae86910a162e441dd93dd07ba23ec2418bcc8e93142428685cb088625741dc8bae8da30c5460f46cb8d0a14ec1ee84ca83af4adc01a81172185074e8ae850d0a12254c5bf850b172213d452084f3172e0eec266860d0da21b2c5c985a508861a6c4ae88330e922aa40eb81d30a1a1424925808b16b20d4488a4c0983261a341a1495392a62e6e28685091661254e60481ef12a6314428585091736191c8b74c51981207bc23383bb0cae0edc633925522dd2dce5b983c692a730244a98c3d093210a425f864f0c8e07cc28383bb0bf63142633c557078d314623383bb189a14b43184c4d877630c45f14c3d83e6141c37983b7098a10a2618cc0f0aae2f366188bcc986f248c2218ab6979b504c69847cfa1b61f3c5eb85c310b22f32618c401080e34f21e0c5cb078210ba607c55318a130264a983b7085d254e1dd89530aae2f5c21183c692a70eec2ff85c70b96254c29d4bd78776154c2ab87cf179b35bc1f68d3c92a7119c00b83a90fb51f7622189528f9f0fc42018d24888f1b6c36c92a687bf14c429983c117c50eee5e6850d0a120eec1db8b3087770f1c5e68bd70f9e143428484470fba0edc1dd88eb16fe114422783a70046318c1ef80e121b51f7628685090fba23ac5bf8451089e0e9c23e8c63161610bc1ef8bee8fbb115422488e717c5111e3ee87cf088e30225e6c50f0a121f3c2238bd70a1a2dbc5e6844916d61f74604c46b08e6362c8de8c4c980311245b5418d831a008a5e6cbcd079d2fee009930a979b2f5c22387cf17f634dc5e68403080a366c1ab8c0e97f7143c284850d16de00fc5fbc44907512f8e6318429085e0f740f78bdda7e214ea5ebc50b0a122ce2585c42908561b8c5854bcd9ad20fb469b46858d0a1a2429d4bb38b86436a5d7c0dd085d2da600b8021028d1c76009930c8ae71c342f544478fba1c7420185d50a821f3c223840716d215cc68f847d16e70ea401f83cc96d315042b98d528fb3010c05080c8888f)) (q (ReplayFast.packedGroup 6 0x5cc5e54df18116368699a889e9b3705cc9914b65920e2d944814d97920e240c25787549b2b2d0425389bc9b2724bc6c8c903094e24b26c5c737056135e66bc8e9708de3a8a6bcc47108e640fa6b9d0c10e4935be50784b112d935ae338810c922f245c50d835114fd356e82993e4955745c455b4a599556296415b8a8c955b2ab490e492194b20ae44904d5594be0ae44934d3d8c8e194c1904d0b800632d600a808c983301840464bf58042007400a922693d73ab42358ea8913f022c4ca4003800630642018c190006018444f84051c0a0fb42008f1b1e4a111c05085371aad227e44f8c190006150c01c8d0b07460fb4200846708de2fd42af89ea97eb3d3c7ac8bf51eb9306644f80030a8630647908039257a150c00383a30076119c23884691d7e43b48484c198a860f142eb8c191da6157c2bb87ff0eda1d946148edb0ce24ac260cc5d70a8600e411483f7081a1d843ad87b50f120e8c2bb846708de157c7ab8f4d17ea3d424a8c5690c8e0f0a283c3c50ce22542003c5431c8a00cc1fc83a32102141c233846f17ea4262001c89f078a000c7a190630abe001c7c186711c6a3c445c5cca324ce3672003c89f078a000c7a1855f20c60a4c78890a119461ffc40487650ec6001c11446718442018401d8c188007000c1e2867104423c2c5c58ca587e23c22338c89f0bae000c338853f0abe15dc3ff876d0eca30a41e28ed698530a4c2c18ca5001609aa5c5c3c51e16018422392ca92a302ac71f4671878a3b42001c89f0bae14fc1e2800304521d6c3c4857d0aee157c79e83f1080e196c79d8f3f18523d12001c03500c20f1444f89510076175c29f8b8b1e7a3a9c2af86710aee008c3ff809f0eda3dfc1498002971700d403083c5113e254401d8b8b1cc219c401180bf028919c601d82210ce20a1a5c5c3c50abe328c3ff8765000e0fc41498b8b044239b487b8286971700ec03084470046027c7be49518a7e25446ce82291c0e38bc012855f19461ffc3b2800707e20a4c7168d551c1125462eb853f0eb61e242bb855f1a7a3cf244fc3c50a9a0f146ad90a100c200ec6b5802312a22edc11085e920c241b444f85d927122504429843711c5254611085e9196a0ab49c4895120c241b42ec8853088223d24a8c5390a5a2e2c4a84cb588ce14e42968221113e25446b7840308e211bc75e8cb5212d35be233846917c6426a44fc2210bd241847a0906d1f021764149889e9ad702844a88d6920c125464a88d4707da42224a8c951212935a66a3906c996b32d4143454d8a9a39346b2c54d1aca390a6a3c4031a8d3406680900e9acb15342018e329ab70f147878f1f08063c9a6aac2210156008a1cec1210739351e1f8905a9a7b102c7034d3b8c920c1268fd0df1a3d34de25f85009a6b49ec2824d33933e1402618c535186134c61de93869a5307841584d25886e2a624b1c69b0962271c4b14d2381ba035c1f34d1f877a0edc29d8d132552008c22a8cff0159344e1de8d129a3b026c86d4d1388b214ea680d029080a389267dd375124533c62ff8c0e8e3b02fc38e4ced8b8a0362675c28f013e0a1a673c6d90dd217b2670c5af050d337e1f090da99a3492439b894121de468a667c6b511f53336258898499833f7c32d8fe29973440c7cf4ca9894e0edc5894c898b864f9a643c9b1095a2c5a63fc70b0d7e1b846224c7d9fc611bc7e14c6b990a1ba409c4c6981b60ac2633c0dd176531464d880cd09622c5a626c74927b1312622191c2987b194c9bb4c3984ee1a2c1a34c3184e64402617c725051130b6009808c985311fc5fa4c1f87d230b4605cc0712820f923ddd40b0f7508ae115876097eb17fc5f1c4bf08c51d360ab874d0619290e0fe80b7247d1d162778835179e16743a28a43050d2f861a591f697af0c2415b89e6979f05ec1a781a8979b136c3a543dd8a520f725e5c9050116261250fca1f209e11ec81d4a1f979638bc82b819d143e0f4c5124bcb88f6391c1fc908297830aec49d4bb1839245a40e24bab852643c25d3c4bf227d1f7e1b383968f9304fc2fd44bd8a2649d20e8c52b0b6506061e9867b0302465c25e87df03a21f2420f43df84220f7a5d2cd5709212e6e0b2865321de0c1411d8324972f12245c8c55707512d665a689f8959b00f4a044a8786ea055c3a849f588da11ac742469b8c2227d421a89d48c2310cc93545a18c22168434d4785864a0c0a25ec5190f0a12f2528c715072505663418158928f11044a34a2f86ce4ff24e9c6f913a5274638a92f492f71714921491b8e2634fa2efc4450bbe4532368c7130da1245e55f8a9514220adc1a58a6104de2a1a3c8c3150c9219ba398cfcb1c3210147f147038812101c71a45db8a8a089a2a6c54d080a104484a454da0da102c83045498dd238e4181451d8b1a0fa211ac23517c1126e24d8e1d1c420fb470f449b8936402c1f99008893710144bd436f8806141a16bc26727890af62a485430a9a427a159c49b03ed099e29b852d0b6508c611082b2844b3514924929081eb0df40ae935701271924180405594f2179a028cccd00aa1e440288d3b0de21b7c1bf8d350bce175c566405580a234ec1bf837b1776348c1f88d2880a30144666837b06fe01543c8858f050209ec5fa8c690062007411287590ec21d6c398878904ce33b407a8d6b18d200c41bf837b0f22) (ReplayFast.packedGroup 6 0x24c0528003003a38345cf8061176e11c4566932281f717a407d8ab70bd203ec4ca9171012602942f480fb00060496226933a81f7024c2f483c5075601bc0458125071e27a44d38903121a0edc068831913ae252c4fc85bd0876082c380842119e61f34266873b01f602bc862438f81260e3c18c85e9265d0e3e2f4808b024a024c0528003125a24bc256844d0ea9049604580930bd2124c09283191b25049624985e9173103d60958c3c814b095492440938bd20e3c092808b12be049412c823b01ea0294216801d0126115c6054093814a10b409282590476022c1db8093071e17a41e28611089a4cc2216c061024a0224706802304b208ec675827106920a24223842d01eb03d485e442d824a0964117808b014a0edc049838f0bd20f14308934112d210b44a2890d0f1a25324b4c9d7169e1e345aa461196f62d644b4842d886e402c815829587ee4072092c0a5024a1cdc877812b24920184897829504de20a414442959c1a0184043815d93da008a092c0a501260e3c03080032522005404685e9107642f46d040a581260e3c7068061014a1ba49f385cf01b249240018015003a10b2052c093071e383403080a50006096400a801d024a184414a837d23ae2fd40ae8569059e049c1e190c11a822bb2308c125014a09641c785e912564304283c725055904960528003003a005412c8093071e38342f48061024a0f0c2b4842da3ae0a562f4883b217a4cf2092d0c121b6037449540a5814a049209fc4031df904960498aac814b024c2f480a5047603d485e8b9881eb024c1c79162814b022c049838f0bd22d92049ce0d0bd20f1433690d11c1208bc2b6813f01ea022414a8507014a18448d189fb0256049404992fd085a25042cc874913c127ee0308023088e3472308c0f50c8e19bc38583b7014a141c1e2866d01120a542f48d6b089a115c5b68b89226a13ec9528b86814b03d470483c50bd238341c7866d0112022c6b5867104760a542b680a50c220dac6ca89628c232bdc2338b93076e115c27d8b41095a18448ff89fa9b2b09cc1434d6b8a0e03d40448e0d00c2008c05f80a48a0f19b407a8089011638242b690d1071e38342f480611ad6008c2838d95095a17a458d892e9b2b008c1448b1b04f21d243aa45078bd2240c28393ea9ad70f1433680f501120a541c785e9025604940498fed15ef2bdc4de830916312e4e6ca89e9095a2e4a14acb9f2636328401c853d26462edc233846904521d843da8007080617741f6909b052a422229ec471184103d63368e090ada0e3c706924901ea00ec01e8087051209cc3a485e90a7a4cec6cd90bc8a7b24044c582bb132903d67048737249219b4117813f21a2018404680db23e214f410780f51ad514f6704924921a2018404691f101b619b4117813f0e6e19242b68e0d0a7a37fc01191070c4e11348c6842c9c13018412c8003002a38640469175078a0e3c12c8003002a01840468b9f0bd2387c7044e198006005412c838f078a2e7c2f480611c32387c0468e0981b6382270fc003002a09641c78061089a17a404680db1a153866706800304b243441c785e91bfe0ac45bb91c5094e113452c4e0d843e00840014dffa1a2029429e8e0d0ada37fa706d0d1014a0e3c1e28b9f0bd20ac4704cb77238a4cec256931b176e32826ffc061228643448b0838f24921cdc9fa870b241e37fc704803b06da0a3a704c38f06da03241474dffa1a245849fa870b00c2021c01180f506da04141474df58cde1c2c3194d0b96ee296425391c48a7b0184009801d00062c6c9244425889a468a052c2591916022c044838f078a17a40308d0b014a008c0648df5076e109429e4df5a346115c1f28e3e814b096405280e12345342e3368259045e04fc10a8c8b1bea342c97f8129004537d612c90d121b6468c05280c91c7d029610a80a49a17028466f467192060ace256892e814b19b412c822f027e4bfc86886711c7e02a405282b299bf02ac1444bbd81c2337a5cfd0a121c63c4429f8f0e92c71874311853a8ce34bfc68193b102ca4bf229ed0dd1b250e3e1e280610ce20e3c0448c8b04b215b48a189630cae19b494e871303c208441c987910cde4bf437486470c8610b415780ab0b3246343a4853d0c462e7c0a485e9019214142a6836f0bba15f449f880901ee1d8c6fa92231bfd2e7e13e845d097e43124b1c38f011219c41e28d0b12c62e7c5de4e0786ca45ca5cfd0e30bd22e3c2338b9f176e3bf43308f1e973f27e49948b9e977b402c7859061214219845de4963878a19c41c780891a1617a44b14d659682110449f496397320edc4b192629a1717a498d90a1194200e411487610f6a0e8c233846913ee11c41db9323000e498c257869a800f328400385d71aca2e0c8474007a12a424409091b7037e001a650cca10bba4c92650d0610bb241b21c7c67100c2342c39b838f07231c4c3c8438f8e6e19c42f48061071e194c0468e0717310e3e030856d22861cdc3388379071e0e4c1cc81df0602023400a803b05124ccc19d8ca0871f1cdc33885e91832381c1c7816517310e3e3388c1900760a2439b830107220e3c147439187220cec8974e07807a42f49918173130919c61bc80870116084c97a86d90db61b743898e07043e492439b80db22aa47c468193590ce1381e07585e9000637c485e81212646))) (q (q (ReplayFast.packedGroup 6 0x138c2da85c319e62a72397d3b1270910b65338919056a293a092c42d0146000c081828122ea049455c8ab7050602bc2ce87210b5e27943998abb151e282c1a8874509de1d2c5408cf515610496081917500060a0c14080af014616740928abd132e283c39085af040e13945498ac10e120d443a2874b150a33d45594125820645d40018283050202bc051859d0e0212c444f896d0e4216bc10084e51316266441a835113121d2c67a899081470094001872f0f6a028c975828122a9028e39787b50426021c001806113ae0eec1cb86d713f22ae44c9888f014648a42548aa9089a04924fccccd0199028e14282210502437c08680a325522ed41a182cf0641275e3da872f00060d242ce8c6f06b20d944eb89f9150a26242588a8093f329c46b789f38cee139c100843f224927c615c8a6114b6294c6a189fe8f6b1ed46aa89ed93d233ec15c93a693d3260c15c89008f6b1cbc01280030f6a1c3c8608061145e16c42d58367072e078415886e90aca4f9c9c583208f6b1ed44ebcac1157612c44cc47b5804a43042e983ab0f6a249c9318a9d157216e4069820b09c62b824d3cd29072d25a62938ad28e5f1cbc01285d312d2430400183c500c2021c9c492eb01b605749048271050209fc158895500464f9c2a980f50e4a048422b844d0c2620ec1919345143e29aa4b4d2d512d20c942e991c5044a12a452c49698ba6471496a8003078a20ec19184af12d217748078c211e01210644482bb108125a677e900b205215145db84690cb6119c8138c8f205925568608061010e4e2497580db04e20ac40118d1327cd25361de84598ca64e2a1c7d33513290096924838f116e1cdc012894b0e1e1e44486438f8006116492485c50bda1c44066897b071e308a22cc02508b2252e3978a72928b154c48bc5ff0c65116622c91a30e6e4924515912f21de0c54486c0cd0f6b3334538445980c2009404680152332000c22c9249078a0edc86e858d0b6623ec2958ba508c11cbe53382bb12310e3e39b92490b8a17b4388856d071d1166030802518590fae8b6853b0b1e0aba1c7c5ad0b522b3c5cd40b994162a649be8aba814b12ac0524093a6e626f2012c0610ada450c97f821f00060f1407580870116492439b80db02ba1f6c04990df07d6008c58d82710dd21b6c2e285cf015a468c678866708b200943978b8f071e087c2b68cf101721ed423c890d23b605cc4c6490da0be14f478e472f8b62347a05cc73705c20e3c3da80b90e5e409c849908f227227c47fd472f8bba392420290668173023c05c846d152d02e6486819f005e02e439787fd081e402c830906522721ca47fa490d8e6e0b847108e431c8e44e44f88e1a8f6b1ed44868df7081e3a9a486c5dd081237e23dacebb0bba3b0a22cc44919fd0fae1e28003011649240ae83eb21ba018400e821f159a15b46788ba5121a47c413f808701b6483c04990df22aa4bfc8a187370fb6355c60f845b0d9648ac2d88459122e35e222cc08b14d50fae030801d043e2b34001808b249224348f8827f010e036c907809325fe15b48a187370fb605741e291a3089a116422b8d1324560fac2d88bdb22aa022c48b87b4921b022c924809322aa087c001815d0dd21b6c15385cf234604ac6898cd10aa63c5a049c08b2492087c030809324511f6e0c2820f03ee043405d90c68f6b27cc824903b081e38aa2a6c64909ff1c2c337438f897e13fa0aec5890b1e47c20a3c993157204962578aa0814b26342588aa4800f3114192400380c238340528003010e001c0ae409380c215b48a180db06fe04140944007800e024c2b68c3f05f601848a180a50006036c045837f1c1a04a41098105041e0c9409291f1241e0a3c139814706d904961538288800f001c052800301b6022c2f4806121820ac409293e6828f258c6224025804630540a340078006021c1e28b9f2636328401c8025176e08a4233846908de1d843da8007080617744b983ed21362e9c8444025878a0e3a001c0a50126009400187db00c2023401280030bba0f1401d854c8fb709548608611887e110c21a89548007024c05280250006018401e808d04aa43042f493428007009404985e9000609544928441186d000e01280a5078a2e7c001801d0c22141c3ed8f1107da3c6a3edc4031949184600e85070c221f6c20183f1106f3cec75288298abe206e01a89ee8fb71f6c1f68bb708e23ada3edcf430fb63aaa308c6111ad1141e86093b90a0d18462018bb708e23b22012c0931c1a0f145cf80250112095400186111052206c416c82d20c2345475e482d905a3cf475387db8abe1f6a416c039176e08a43ad87890aee11c42af8e649037395c7698f0b1e3e11c401b855f10360e8a414c01d0f9301845664611973e4c6c650838f176e00e42338469045248e4003402580c232d421680a5012638341e28061000608bc2b69139187e20dc170808d2332004c01282890c2209cc3e4854d0cae17a4414931b1cae3bd4785847113e22a8c3a48f2290532e7c1c7822924ce15f23e4c28f07160c923c6c5291059184661f82fb264208bc1bf828f051209cc13782a5266607dc3088365071a065426486f28c230a3c1928611188a0db40d990c48c2319944b193f50f920db40c4868e885b0184414438f973e4c6c6508d15264503ee555889e814b03ec98d83c51942) (ReplayFast.packedGroup 6 0x47bc60788cd0326237c26984d110ea0d8c4724c0f8f521f2c39c82bb22d6314c118c06f07560f32096cbb704420d2411888cd0dee0a1c057859d02590bb61ba8223043e088415d870704123e7c7b28f2d06620bae19982eb05da462a5fac21f044244da46ac17b128d218643084a711a92f6e06980fe887322645db8bdb087221425edc899176e111421e88e097ab46140aa84398872212219fc4e702a908c61118221067e0d040f486e304612f361a68778976f039c2e78230973f05c491a4b8984420a1c142859d015e2f325c3c59d27892db62d793a527892d96111822106c2466a0c3c22304420d7c0c34b61887e2d56272815495db031437b4ae186ce2b4e1108ce0959b088442b93a505092a0610f8f2a90af0884637872104cf099c14341dd867e077442b83408327064c5404ac18cda192418d4abf859e0d1a555c5cf27712aa60df80a124312a9e24491a68a9317142a445438aa2150c7774137806e04da54bcb29088a24ea1d1c9f51cfd04d66238035026904de09b83a2952307840f480c7038d2a26544905d1fae0fb47e24a899faa3f741fa8fc2833306647dd4a85869e2c72540c22304421a341a34a618402139422080b72199296e9d286f694b338447e084111fb5295630f862724a1294e1058a43888a48fa50fc319145d283e388866693ff1b8436047b588661ed24fdc20f018a2d820d3c34f034d27e69df87e88fbf1c3c3ef49f38e8e306a4f8c28f05120d6413d49e98886290a4f2c5bb056e10fc8e449d7816e316a4c8c64905fd1a3e33680cc830f061c19f45698d1e15a24aec03112b925ee389839292ab1b8436b866a924319a43e3c6e10d7d1ed626787c686b70d6c3da48b79c0e34fc3898320913f082c8e4488b84224a72443c211252d0da6108836922f521fe1fb907c90af1b5c1cb48418e1e0d749cb917c8303133c0c04835869e4ae2416c0e7214d1ed685691ac8f23149c29880548c0f181c22e474b887e16948e4468f86a2286a2b4cc9f1435132634093d508c50f7e9f68462871f36642088c0c867b10441fc8d6c829f165c19e827a81f7138c26e8aa6814715a45334025912221fc15b8888800701840018025014603ec38885ed0dd217142c485c11912170c86886670aa64e2c2d7814f010e0c6c2a9871107560f7c8a5827f0506347c43f88951116223c42b89450892291406ac6fb040e03520a7c00301f6028c38885ed0dd2199c2a98061191216240468017098d03ee0518025000603ec385838f099216c42d591c516ee1a3c337831b129a053a347c647111a4f8a264c38f01f6028c001806118de1c2c3c8808d0b6216ac1b38013002a005c01d93e3176a0e5c9e681dd05b645f21c7c0a301f61c2c012800300c243044a88c45279a154c35086b7071e4a1c1cb808d03c2079400b862b07d50e3e00180fb0146018401290c112a231143508553279a1c2c1c780db0d1e0ac21c7c38f279645b4615862a871f210444840fb814600941c780fb0992252a347c6e90db6162486893e70cce154c4a6831a8993000c06d815d05624d9c4aa438f81f60e3c264892b010e2ddc8e28207018a49048ba85690196083c1d58a9114aa222454485bb255210e457084cd09be460454544c981f60e3c50184c90ad329cc15b8a4e89932ddc27391c514aa1bec10383ab094e2a341db80d515110e3e5308abf056e2a520a7c4a714b103ee051802500c21c4c3c880fb011a004c00a803b071e0e5c0ee81e1029e1b84374864305620b6c1a18bb4829f000c051871301f60184046803b071e0a142c7814e898f0ef45ea438f86920e3c03080a301f6023400b801500261c4c1bc80250006167469f827f06b2132426381e1073215a433386e90c8e0ab434789e9124227c425389228d1f464c55b45698cc602e43a48944898f0d643898379098e0e2c336866f21a217ec3238c0f1839131e3898d3f0f220de426386e90b12053a263c5690c8e059c1e181f721b6131c0ca45698cce02e437985530bf61a1434744c9802e0054389879106f2149c298856507720ef42b491010de64ebc0b3866f0ee20e2c26481f6871f028c07d8713004a000c2ce81e503ea1bbc1cb82b1069234fc1ac8a7313e2246207dc0a30e26000c109839701f607d42fb40fb80c2000c10980a30e260e5c07d874b06f202e41c7474b8ad20f0c06e85f7850604321c7c00301461c4c0a7c8fb0ccd03ee001802501460de43898213072e0d2407d859d0a260ef41db86470cce154c05c938d06b22554870888f112a21ac4f9888681f7224455b8995095a2a8c07d8513077a191c62680b98b12162c37940a3829e028c6f880b8829f000c2d7814f1126223c2588856829f000c1c785f713262ab425783bd029e2a822fbc38f0e96000a1c7c0b9004a467c1d58ab9132e2b0452f82070df6138c06a8a9d024b0edc55640d581aa16f49bf40b98146009400183ab071e17dc60c8017078a000c01280a3024a00f41c7806f19f602e43a5caad014a1cce1de814f889648aa05cc14f132602e4547414fa4860f7c2e18a0b153202dc21b8e2f1c8638042a1882c817316bc15a830f14b643040a79137017207a40f0827f038917de55c892704161674220873312f622dc89b8a9315821c24271826f0a322a143f4834d0bed1cce49384410416297c15a80d10b5e2a4c56092430df6)) (q (ReplayFast.packedGroup 6 0x5e42182eb025a22d400f8017116216f4570856103020d242ce85f30e6a1d1c408870910fa19dc37d84e30d3d1c260c0834902f64ad22f9c20b0196034407e80b710d916f6193812d03020db40968b6d11690bae096886d1162210c45a82eb15c2489445f42eb8196210c15a812d116a2db491288dc825b06041b285f303020d2406582eb10922144423850f0b7a1c248f781550f521e843e58335030e215426f84d11096213c0c98845089204b495f42eb83020bac3cf87a306d623e23d1c1810f460dac47247a3819606041a48709243647bc3d487cb274205523cfc18106d62372175c1810692032c17588d70dfa1de43d487390fc201bc447821f04b50bae0c0834905d619d6271815485d7234c44486fb04161a4433a82eb0a3119d610f87ed21964dc48b545f38196231c42182b51151158606493c48437032c2de850f10da07f445f818106920ddc1b688a9064e064c15a86fd22ee22bc3d487a10f4619d426d8cef0f3e1f2c89887f710221a742a39201066a48842b085f3043523ce05b921a90cb27744fb886491e301a465948ed8e0a47e2475c0b7224123a62718b4691cf06140e348e38d7217fc9a9917c91bf111410591c691b30004006813a854716f415148d18dd21b6c33448cf842e28323a5c4e30e9523361b581cc8afb01140908485029515ee2ee80f900f61cb4404851b8afa146c2bd48c980524c12431c565278d14e686f80ac8a6714e429685370a66218a463c365030123160c08b6506d621c2461c035114317d496b48998446087c69d44b98df212e243dc6fd179915a61c0856890f31a044b743338a720cca198c539066121de0c58abe90df151491141a3841a068a1c4c2090711190e32193cc8b8f171c5de41d383a6310a433c1d31a5521860e98bc890bb074c6be485783a635da429c1d319ed21360e98cbe907f074c63c47f183a630123bbc1d31b011d160e98d608def074c6c2464183a6353231cc29101964682279c201233912e615c925c82a708740a9439587423772199c64d2791086e10d877686631934883406d81ca01b217ec941268d0bae27188dc830f0dac0c0c18715da060214cc0dd21b5061e3a28181030e454c17580cb044222c442188b509e60a62175c2210196211c46c86f7050e02bc2ce88d705371c145294299841a1bdc14380af072906a60ef830483032b34454886d044608840c3919b03020d2c45341818442061c17e8333030221bc5668ce11186032c0d488c883030ccc1118221030e466c0c0887105322b344654299844608840c3919b01961d1446881a9856e2d820c0c223043e0a6479a818106620ccc110829b050e18e40c385af14b61bdc42b80af10e6214c46c81a9225a2d1a14dc2991502032c15b874511690a660c083330c7212e40658299053614240c3837704420cc41758ce109e518e6106820b040221cc42b883e89e71c1445a433385fa06041118221030e466c0658377043e233c43c88c702f612e452d828710ae1d142ce88d711ea48340ff87070b760adc0e98f2b05320baa17ec181044608840c3919b01960bf427988d7119e21e43a288f50b760adc3838be10f5626ac111821f187a23ac2868221030e466c46780cb06ee2b6c26684eb09b2239c47886810fe223dc31c86d5066612e2279c2fd0446087c61e818709e6442c2ce85af10c2190417e8223043e30f4426885d01960a4445082b7094a23b242ec6410446087c61e8b611731213610680cb10f616ec15b884c90a7139443944f385fa13ca426c43f223d13ce065829111121d1401284f28e8b2b4c0c342fd8446087c61e82fd111906060c38181250e296a279c86b16c222420c0c745030e032c110818111ae21e41a582871ebe16bc15b88f483031d140c382210dee0a1c2d788a9015e032c279834b10f60adc21f818089e7061c065852d0442005c7af82b710f62cf427288f31ef21ad42798f7b11d20ea42378f748e8b088c1108187233621c446782230442061c8cd88cb0402088c11081872336032c143859d0b5e234427289e484cf1d1427382668e8b21dc268887884cf136c478418784ce22fc37b8745018a061c05780cb114e210c06882b51aa2110445847458dfa1bdc057884d10da07fc5c488af03261d14453484d86a221b2320c223043e0c5c4c844b98196088c10f82211ed23e6c1498f34892b074c68b426784ce22a220fd1fd0a31099e42b8221083e099a1cac59d14850bf6111821f06260bfc17e86d903be0e5221dc31912f510e61089284883f1c5469f8a5a85db02bc5c3415b8db646e2096c4951099032e44c88b101964e2421c88cd08762fd442940cb9132032c9c488428197220c44c88b1019622a4110821f0556078494e932910b9032e458820b0a1222645db821f044204b40ad82bb083e47bc60792bb05561ba42da80cb23aa0bb4462441f913222c4096815b0576060611182211f3e0ca47b2415b8e122edc11088cd17ea056c1a4834d069623f443d86f7050e4aec1ab85b525560604479415b81a6082c10f822125760aac37485b50dc607a40f791d51192056c184886682b71c241b887ad221e1ea426687cb0842107c1d583d1093a132c47688f30c82056c25c412d913222c40968223043e088495d913705561b8c9d488d0919b2edc10f8221226e238a096c20b176e088c15d812d02aa) (q (ReplayFast.packedGroup 6 0x157c0f64add8e420c7a56dc851080a0fb47084ad3806e3942566cce706012afe0b981751b51244e1018912954b07844734a9f955a11340524a8d9316129c54649a5934a2b7c5734a97a702266a540c9611d8d29f609590ee94f71bb40f8849c94db4f8c3334a5d87da38ea346c68d266d296e9f18a0e8b7f16fc4c841678032059a2f7d1a504a5041e0f181f3020d051656e825281d317bc0a283d5003a03a22fdc5fb0c62149c32a4a53841e071a526c54521c9292632886f2948b0dfc15682af00c6275a470c01911c1290e18d90d094731c2c3bc4a0d930a29c42538a6c93ef171414880cb06fe1c449f186f293cb0c2453e49dd80060f1a4ebc56b04a11a1e2c586870a75238600888e0897b12f4327853a926b24e4482830912690ef61de856e935703344e0929315f5269e26e910e8d17484c1a3868b0a75137e52684df14912586238847308da41aa328c6510c9a14ea1ecc96107b1265e0c684ca8b930a4406585cd0b9226463a492ee931f1c2c14880cb0cc618ac4b1498d819a26d42588b2892df198c33286f2922f163c29d4167803a059a487ce250cb638a2484c43f127923f60f181f3021d23de47b86610cbe415247cc6df0de2179a47bd0070cb6401247ad2a324c923463928e3e8c13234430448f3a5fa0f2a478c70b0d7d23961288185218e07da470c01b276523760f481e10391236e0dd81b103ed145e006813c826f11c40b88d5f026e1edc006851691af2a5c59548d385aa14ea465d3e30e51231e38789a6918b095490348bf8426043245ac2f325f922c62b58252915f022c12f48a9990a19b42a993e2914f047c011488980b631b243ec5570906245a099c93b120a04cc488487590ea381429f8e0290eb15142a58e4c9047208c95b487383c607cc086484f909e2802438c19503ed21b65a68b5116b1181630282da8d0b1a142654863a25e47ec89e48558de61af41bd836c909f293c5348a77109e29c2428ce0f1f860fcc7e046d38da628e47ed83ed1f91213e578906e9097019c03181f6909304ac3058768908f11fc8f948458a82433a410c55714b91d0623d88210e823572246c48d1925210e01e85ee9027194c0b2935b01ea008c954818f03ed003e00788f08feb003c431472f801e1cba05cc00f01710f7e00783de8fb7003c3ed462b801e18aa22fc00f08bd192e007864a8f9b003c9d847a3801e4fb22fdc00f0bf51e7e00790a88ef3003c9fa4605801e1812094c00f025119ce00786728e77003c8e04735801e29ea2b5c00f0ad51b1e00786c68e53003c8a245ef801e17ba08dc00f02351bce00786f283ef003c0fb47098e121ca455084a7153d1ca625691668e1326344c7849f13251bbe9f1866a8c0714c4301830511b6481a375c351221d1b762568b308a27196c4ac40538eb61e2461a400f8a26014c00786dd0dd64c4433346e58056309a292c9bb093e26da28bc72d1191144e2898b5c8a2b0d9419245118056013403c43d992162424252890e87ab00445a5414d8916053210ec03d028907d62a78d4a83db00d49344053a5a6014c1f783f51a5a4b4c02983ef073e30440f686dd0dd6144428a92f11b0e199c2a0865b25c648ec2928cf9043a17d4394881d0fea0f541ec8b7483cb196c406405380a6349c2008d6280a71bbc0fa86dd03ca014c29785290a6a14dc3848d630812300c372851705060e5c66b83eb16ee022c49746e58dde358c2898515079a468c12d861280a730440298d630bba335a029c6ef099a1b9436e8053178e00fc3848d630aaa10241d485b318060a0c24186c080a730440f68c750a8a014a377c6ef0dba17b2133ca4504ce2d12384c709080e0fec6b147099ae20fbc6c1469f89c6315a33ad3932429051e0099178814b051c0528aa5095a265a22cc4590b7b49246a244db89c6135c59c4267944e136c59c40179086005c45f85bd116a06041b388a906d6099c43645bd83020dac5b640178b7a032c42182b5057222d400b88a88b7b210c06580d103020d2445885bd240a22a41b2886c8be7104c7e445bd888219d2176c6f90b4a3122133c70703020d24065844311e5005e38a915d002d086e10580fc825b1c142f14017825a005c21b844111c104b642480170866214200bc1810692032c00b85bb025a099c15c80d105da086c9d6921708262f52176c20b01a20ae438287cd0f8a1cec3f3881301fa1464175c4132385086e133801704360bb48f2812d01961c14175881923860fec1ff8c5a8ac313944eb42ed85da0602175c0cb03020bac176c8e506ce234a175c20b01a20ae439c80fd0e0a1fbc28c83fd23c9099e10d818110aa099c1b3884684cf212409680cb002e16ec0c08349056e2f548f7820d223e1ea43e583fb24e1086e4218017025a032c0c3c2b90b76082c3a5412d8196005c2dd81810692210c15c80d1030e04b446b4187830e005c0c083650ba64e9416b418783020d9c10d8181030e0dac43a41878196210c06880170572086c2dd81810692061c4398707275a485c3bc87a90f960ffc8f2421b90a2060410d8367002e22a406580d1057216ec0c083490259086e00b88f92422032a096d3ad05da485a00bc12d002e210c458818104ce0bac10d8359114d086e46988cb16ca086a175c1810692032c15a8b5484cf06041a480cb10e223140c9835910fa21cc13382b502a9) (ReplayFast.packedGroup 6 0x339c4e841258bd216b403f8147002e049438883c10bda14c42e193b90b7e2dcc1e287bc824b17a42d485ad024a11dc19092430b8a170422c8aac886f10dc220895913aa12a45b74477864a049208ec21d023a19ca1e4c505079211dc469cb7915be28f2092c07f028e049401f8c6b19ce01fc00b89d08f0b1e147d5412580fe17a42d48147024a0f9c428c3c70f7b000c398cadb10a23f541fc8e12824b31ac09283c687931cc473f8fc526563bb214ac3c908060a521e4d02307da40aa1a0c02305a7062c469412788d2049a13ac96113d505de1698340824f11bc540407f84ea05dc3248711024e01fc2f493f30bda17043de922f02164e6c0c083050b7e49241e447bd82ee1c442f685e904ea1924093807f0f7a021c5078b65017a0a0c082810303022dd2537cb45162e0d445134a0f84ea05dc3248711024e01fc2f6939916ca0c12390d249079915be2068fdc86770c049ca90c682ef15bc05e80c3024e01fc13a817703021c84863833a82ef05dc2b7c56f021523e626588a988fa14122b7c12700fe15bc13a453980464aa429c456fa732339c180830516ca490c192454988b641f472083f920bd116e5b688f886770c9456642258512089413d43338666385c8ef8e1286670ccc7e184111fc10cce20584051f910b4e5db8401080e4042112c28906760a3a093c5e908b609d41be8225017a088c06190c70b5a16a4328807f05061c841928303024e0a042b78a0e824f088c082810300be049c0fb4225844616a419988a9044a0ccc2d68275044616a4328807f2732042c181854900be0a1404390fb14de2c6c06d824705a60faa537d20704f614c49e8422584fe47a4199827500fe08945564a0fa6da2ab23c2cfa907e6382a199c275066616b411185a90ca20f043008a0e88b71c442d68223078217b430092ee866709d417a82f30b5a088c2d4865100fe1e1438a911d117e48540438a6e80ff09d4199920b2462060460a8c6700fe17a49c980c3017a431c2d492f70ca20c1412182412456116c914407f830201fc2f44c1584ea482c06180bd246206048638333011617a4673807f060a090c91583cd2706468a03fc5ad0b52194405e80c306260c5c859825b020a040c03f8b74866709d42f485a90b5a482c06180bd05060ccc0c0922b0ca2090c8eb4c11a72a475a093c1272451303e23e868497930d848974bb7a056402c206902696b309e429d45f791de2edc2048e1c84eb09d42fb88ae8c1316bc3044b55962e26ec1848af484eb48dc13a4a5d87ee407a469c18111a60d124e8caad014a4a541df9338868340c48068403204d0b5609381f6853f33942088bea84eb17a41a0829f04ea0b54140856fa49e29721a0c17704e90b562f482830502493c0c08341068a049c040922884eb042c2fb89d104ea0b549578c8510750b562fb89d1107617dc44185d2831f00740c7931684eb17a414f8b59050a09d40c0924f21be0d0c67385ad239e4b042fb8081010e008c16a922b14f215bc1e28b5496b30a7c927827f21be440c1a345d38b5222a214fc5f713a203ac5ac8bc9018a0a7c1b6883b13f23bdc8028dcf0a8a4d3c80087371a923cda14fcbc9018a2d642fb89d10ba603ac2f48283050247a496089f910763dbc79b8fa5053e000c8004bc9821617dc4e88b5910762d642fb8ce727322d541e2849d15592d561e3800316a92ede477900c93cb27944cc4b598bee31aa5a6cc91162d2b7e27584ef171929760bc83448f230c641b645f78bd217dc3c8808b050247a456f4791a41617de2f48a5d0642042c3c8887321be0c6c109873b111e1c442f692ef0b8617dc9f38b4c91a709dc4698342950b2a1457e4adf879a2b7697e825a8f231e445ac8adc8f231e44045825b15be0f325acc1770216022c3c84a7f8042344a4fcc56914fd1e463c883208a331bec4fc851894bb0a0c390831a8f232f2438885e90bda17043c8810b0506060439085bf131612b45454a438b7e2dca47ccbb722ca29723c8c791110617de6738a0f010e17a42d685a90e2217b45218b4d2296084c5ac85f68f23339c50780810e2217b42e193e7111a2d3239ac64709fd1826645870d11f24abc3c886090e6a258a602c6b703010a7e149829e98070c3c06644bd897a1bca5fad3e327a92f769f18c4481834f8c53686a10de502a605483e4817702ec060802297ab34dc2484bcd9f723ddc8218f391e0a413c4a48e9c97930e0418d4a438e22290c2f646cb87721b2a5e3c6810de52ef637186c290270df44094b4d8b82021c5a683c68ad702cc2b545bd8b7a30f25dbd05f22ca38c25c4c44b27cd079e24193d8815b079c05690c6970f133c2728a08960b02ec0608b749417138c5054aff960a2c1c9528afe8c0b0d140c58605068108d611a819a96eb0df4863802303ee049c1824a8d951a2a3a557caaf1332129c55d4b6d88120fbc2008e2c836712440d984c30a01281627284dd140929be16992a8941713bc50547b594ca29a45388a4f0f6a29ba325c64b17b92ace29d83bd8c9e0ef254eca9d254a2aca477c8ef204e10147114b658b8a38e25accd1325512d567058fab080a3e9a5a8ceeb1f8614f473e4b4d8b7e2e425a5c18112c61afa59ec62507512cc61f88e3c95e33d5482c8f4295db0efc0114ae79e7a0fdc7a64ae182e2395a56ad28d15a92b7e9f992fc83db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x60463180c090e71664144485198ba02923edc2890b3227c22e5c70f178d047608e8379024a0f8486f93990426327430943e1824a165a08ec11d014a049418d86490b964e64043889907c20f143ed885101ba10bc2c88b9125dd1f6e585887318890f864ee8877014a222405585cb063604749cc889906fa021c04080dd0fb6007410e83e10c920494219488993ba0c6c08e85cb27322264043808100460df443b80dd0fb6029409283330b1a14742288149078e0f2619983b9220a2f541e44877824a184a219c333050a10cc62283c88b97051c08e80a5024a22242e5930311ae23441e2803f075202342ab805b10ed235e001925b12552346199858d078e0ccc00b83b9220a235a2e5c017014a23441e2803f0b22172a468c0a5024a2564199800311a125660a3858d124a256401e8b7c924b189447d411d814a0c941bc899f064a0c840528125028e222408e89d7124a2d9c43249d7878a35145b84925824a02940a38889002e24941998b7100063512492c92512b1047601e8c19023926461ac8bba91af329c46b45cba3c610ba2c8c5910b9626424cfd39921be084c64e88bf01ae22223a4c0dd117d04763a48379007a0874046821100b6047421786db235924962c688fb0aa61c3c31086a118c62922444c72518ba0a2243bd2ef085d21ce2ab8b3d1615214661780a48c231e3447d43fd9c5e0ff482b4597986e110421f89248a7318449a144338d6e23ea1eecb4108662c8216bc3dd11f5053e7e18eeb1fc64cac73e40a58b2e0b5c63780a50b2e21444eb83c505ae455414488bf01ae1c4c109839706b2053c01f93c5174a0d949ee899f0f690b5e4eb82d70b2e4e640528851078a01f49ee8873024a14e43858289051e0d241b5888910ee282c5298a02951b28e418d4a5396ee184c2728709151a189488783070cd9282e634827325de263c868453985ae04942cb885113ae0a241478539273202941e28a0a93af165c0528851078a04944eb8c6f0e26084c1cb93dd22aa0d941ac855521be16cc2c588f90f69275e428855505ae00fc0528125004a275c38585ab167a29b24ebc1250b2e029442883c505ae2a742aa9399004a275c505c07d1a15275e06d815d18d22d949f192ef21a2180498f42d785ae0fca43bc05f266621da444c6a5260121de3bc89d68a734824137836c85af165c9cc80a510a20f1403e803f024a14e463787131a7e15549ee85b305ae162c5d28d33141514e64288555007e029429c83a927aa18945604539824a25a44448851007e0f140528597024a0b5c04085550b66163c29c83a921be162c607939900fa4f7443b90d3172e294c505caaf0c26282c7ee48778cda0c6c43b87b4953b21442aa8597024a2af42d949ed8c4a19b2444c8510aaa04942cb815d10e602944f585b30c8645b4060478591423e7a29bc12104390296444803f0f0a000c2cb81250102029445f80d70a6e2a7c9e280228a6f15544708537153e2e92052d399004a029455683a527e21134225802316b214e2470cc6f0b6522264ee87858b2e1cc41e29399155a351424e83210db21e1497a883a9027204c1118c3c8b2f22242cb803f002e0494046805f11c2016c4f685570752187c5b2895693db1d240a3812525de4ecc4ab48e1824a2ab401f808d00ba000c24e86e911c1255e53989190572293a36ec4a30db922264ee8596814f10ac214925b03c207bc053459787e6049439883c5007e023444480170aaa165c5eb89570752384c7ea83fd08fa3f722cbc555155a0ea46a284490642120c23e8869153a2ae22c9c5970b2625ba4e3d2c712dd192e1be8649017106b633281ac8bcb179432543f3938e27b41f98e1693db102c1f88e10938f384c7ea83ff1fc10fce1f98fda92af1a6c308895713da271a5b8c3d908862e6255ec52f02ba481a4f6c43316e1238601f808d11c227b455e4c1f9c263f541fe8fdc98131414224850094f729ec25e4a4986fa2922468c92b0512496c46849f59f4e3b844fa8c2093db27b49b54841897643fa344c68924ee385a1adcc0910820d6c2804bd58c864f2a54ac5b101811a261fb8a9487cb4ee41f383e50d1225ba305d0491c82417c75d90930c163fea1e4c73117aa0f2260ec6ff13d12a561ff8e0e93cb279454a4a5584e6295260dc0ab05152df65be808c982b39f47758fe31f3e11cc4614bd78c8e01f494a9399028d2ede6038c0917752e9695488be8c170674305402593d600924fad1d91f65030638580c0874727d41d184731fd12dbe1db870890d321a47d7865b1f652af66aa8abc96db318c2174b65a2da0ac256fd1ed16352956123853a929b23ec2c7828483a314d40e84749802a461a339c5450bf906b633180b90e91047608e81ad0ce519f64f58a54899319f426443eb93d60faa3a0c205129916fe2e085be8c1700dc3a046038c16180a471c47f11c52b6e95d90fc950314a46184a4393d6494251ec9eb2201283e21e91e493d74e2400b49d5897e11f429483e9003a14ac23149618112020c0458017004515ae117856a898f131c03e44c98dc213224acc58d17491d361ba874c929b16ec5eb47bd88ce024a2d0c94d1a8911de37f85a088b3088c87d4109830204221e0ce751f4e3b849958fb2824b01fc2f480170b5a049401d808d00c2116438883c10bda14c4521445980fe051c092803b002e) (ReplayFast.packedGroup 6 0x19c43aa4a9592d2094a549c5c905592a16980834694bf172452ec639055d06b60d691ea94b30de41bd8a1b8ad22a1450d4a539a62468a508c5bb0ff5259e4b384431741282e0708bee93ff1b644ff4a039932279a4f8c56b2795248e49d8b2b0886248a27ec45509f9278e32d8dac9067157c419492392762c445648b2b0412248a4f0c0cd144224ec5648c1d1655277625580cc93af06042d8912b0d810c1686383048c0f1a0430343bd8dc60ef2275c4eb09d22842268cb2f09a22c9a4cfc4cf164d24964d789c1069a26c210ec21d162d248e2dd89e6923b136c5a2490b89ba135459c490995d633d489748ff8aa616ac959808091df188435087f527950cce331833291af28a45a4834f16110dbe1b78d6491a335e481d8c211e091cbe0dd81b10e5d22fe5328a010696299a44cc65f0cc2393a44ad12b0d7d224641d8cc6911b27e48244889a05a38a42029012902f446440b488395ae24e2439c4e30a3102b60f780ac8f471e8c439840f082240c2439ce27081a388a435c0cd162e0c3c4dd481790d6205c2068a5c90e305040d5800f004521ae808903107ea408a428c1fd1215213e105820111fd174e427885100fe005c2e9485184ba2432427c25d255e3214486484b8c4218a429d4843818e02fc6084817a01a0fec8044813842a1f3406447a3a02240342098e1c88bb1e8c22e459b8b8a2b7a13cc27901910ad654982b514bd09e605082790b351f7634685008fb7247469289228f6b0fec8134703819a187e255861b895e26ea30ad34904510a5614a901113c6402a2fbd0210cb640922a4c3ff203914ce6ea81711d1914ae55f8dc0832b00640ca884a85ff194417f4529971a12bc5d1451f8c36147c30a445b98c60a6221bc6b910f90ff62fb88ef20150dbe221890884eb09d428242d598c610a213ad1ab0a650876583834d1689049e0938274831743141b7818a831b10dc1ec418b8e0641a42058e30804b116c2a4802507f904a621a87dc824710fc21a8b1e820b153c84f41038cb607b2060cbd50aca0302046c5ab1529020635586a11491017e2e793e680bb1c5c05c4025881e2e02010c181037a2da200fc01f0076243402f805d010204140108713072e0094001808d018a31bc13e835925d6040c5b985050a5214ac2ab92ef2602199c5d78647224e4da43da4103818a120c1d2807f25de205c5d78613109e220c3da83d1031a303a046c9dd004b01744868021003e04143898397069202041bc810318de031403f81292452223c44a886b165a2242010c90d00ba007c0818105010201fc02f803b0042009405e808d0636434463480a2811b19245ba4021921a0174040801f00fe017c32b8021078a048c86892e5175e184c7ef8f2d031602320c9c66d0c8e13fc43e4123921a017400f8103020a020402f803b063619243ed80bd111a2dd2010c05d0102007c01081230316331c1be860e8317040c08282d48247017400f8021121a020403f83c70cda43449728b510c260ee41db82990e120314081810500fe1894313861f231a32bc143836d110648a4091818b0d15008600f805d02060414040805f121a0c6c1be86490042210c58281bd03010086486831b0c92017400f8103020a020402f803b018a02f45ba8223187a1c240c0802127aa08740c9836c8fb730f440980f504464c54011478586fa0c6a046ceeb03da39f202ec90d003e00ec046806100ba01f45064749837206bc0fb405f80be007c01d808d043e48a49618105020604a2344c3c507911a1629391ae8cd3381c06445f38db20e4a16ac11b108606f40c080ba806f00dc8d8412382460b521dec3bd2255159e10484b88a670d940e6451d97262782219cb41137a129c59943e786ce0a3a1f0c66d10c90f266a28b5c866702e449242259aae14d45f1421d8a022ff2107c37907160d644384147828e383c2f98fc4828f051c206840f1c2d051e7f384111c2904968c68288823b1a2452c40d78d0a2ff2052c5670181021e23484711cfd007e052801f19be021c06b80a522aa007c3ed4087814a021c00f80d710e64e641e283e7175e496c37486db1c720894182831b0cde243206bc0a5003e021c09280d7028e00fc1448599011a017c10785070fb5035e00f811d1fc2021c709803f014a104c7ee805b88fa27541d4401f810e00fc05281250b1a2c2c2aa83a9003e016c4708081004a035c05582850d661adc536890c81af1474228802280b7049404380a5161600fc2aa83a9078a016a00fc125010e0294585803f0aaa0ea42c683c5023a336c02d939901ae007c05582850d661adc2f28a6d16b9035e2aa851d18ba11242278baf0906318c977853280b7005c0a3808d0a3a317402d8449085e2ab49fb92ee810f277419983e1010e22fc06b874910a1083e0a388d707cd04363858668810f277408e8087121a0c1c70980a5024a0ccc54d858d1fba333c3364087823a3eac1f080a506661634691810d041e0474192831b0c924e6444c8125043a0ccc77586571c263f0c0198087078e0ee41e4910526123f8c63e8784843b0ccc2c68c5d0e4a007410e843287c3051c08e8e13014a0ccc54d858d1aae3f7208ec889023a04941f083c511a2184a4acc869019923465d790d1121922264ee83e1023a029409283330b1a2434309833321a219b45d7892516dd21de2a986b70c3a)) (q (ReplayFast.packedGroup 6 0xbce01289e112d20f24431827f1616269c7b28e7d1fc63f54775882b12d60a4408182f325fa23141e649a7804a218c183847d06922b5c5018a8b134e12b44d84a03927a269c49c4863804a155452485b30b1e162c42c8b0b1406017432b83c9002e0a140218a6d12be28548818863225e04ac3bc8d45077e1a22536cd03055e23740644a499406017438593010d8128561b78c14940700942aa89e10b66163c97d828493c300942aa805d002e16ac5ee40e38b6625a40e88a8101c60faa4e6d04b0cb6413a1f4c01d08a20fa24d2d0930cb6423a25dc91109ca24f2072d0dd249203921d8c4bb0761017602e832492f3165c0814689a15e008a081ce7d1fc63bac7ef81031e590b7614280c91a3642bc16e405d863e009402e868904b525ae6608c148eab14e466d405d845e02cc3aa8017004a155418f82fb048601749e5896788962d7247dc8fb005f00bc01a8e0091f7395c0188df68eab0c943aa80250aaa0ea401f825b045e02cc00986f5063e0bcc11d82fb00ba0dac1b18bb491a341f478e8f8f212620ac75d487196062e545894755804a15541d4803f04b60c7c11d875480bb01742d947699b8e03cc70a47558b3a1c0c4f047318e623f9239ec23d16351cc66e38eed0e7a3f42338cb1b04a5162611780b3050a2fe40a086c68793200c01242d5802e074465782d50a7109d63b485311751056e137895e829f259c21f844112d503d6505842e804b00941e3408d889a2d7202fc3c9063d00961e7808b079e007c12a82750b121b8c36d86e9011a23ec977805f12f20edc0a7856501ea113401282810506056c18f4565811225841a0c27109d9009600f8255004a276c69f93db063d053e5968aaa804b1414012405f84ea02342c488fb25de0f3c00f80890aca1bc4030805f01b20d043988671060a053a338c08d04ea162447d92ef0c1509d61e7808b011a09d42a98017035a0b5c65781f300a2119c86d8c210a7231da13ac3cf003e09d418c8255011a1674183875510e219c430dc4670c3521c686082ad056209bc29c827f0502071450d88d08eab02344b48275079e007c04482550eaa21c4233801f0632186a438cadb089a2cca3aac39d079d09d604686110c1609d43aa442388460f6415c8b988eab119c066836f23ba25d450a932c8c171c0c4c6414f86de053a182c01717f202fc2e84275879e007c0448255011a0ab41588adb04fe0a0413a8ba1060a071469a4305855a09c44384275879e007c12a82b103c20ab4140827f04de09c4860808d0eaa0c4c43881c503a214e4182827505b2182a438c0170f911d561e7801f04aa022456d831f01ea25a459946b19e46308483244a3920624b42518754877b09c44b0408d811a0f1a055c0171a36111a046c3cf011a02aa070c5ab0b62311460280c0811b1c2c2d585b10116190c00b911b27962fd40468a6d07720de41bf80510d6a14e466d8d7508d21d52055c3cf0156022e045801e81570ef405582830d762a6a055c0ab079e0ef400f85b10b56005c88d85650b6a0f3c030859d060e095404480e1015e0a04438897906822a2435886b507b22e648a9844317f2053a358c3d910ca108c5cc84f90536110c50189cc81c3159414280e106821cc2070c05f04e229fc6a740ab802e0ef407080ab06f207cc66d853921b62f1414286b1064903862d585b106ce1aa43598a4881570f3c00f83cf0b6216ac1de88ef002e018404480ab0d6203841ab8a8891df095400f46a78d5623ba1dec3cf000609542d585b10112022c00b83bd04fe0d9c35486b3134a29221dec3cf0006022c04482550b5616c43538281134a0ab41de8379126126962b2887101b10ef61e780030116005c12a85ab0b622d742d083bd0e1e0c7a358c3cf0116005c04482550b5616c41dc940d2256258406482d322a62e32353c3cf0006022c00b808904aa01842d585b1050a1a9c5f280aa8d4f036488d82712706017a055c285002e16ac2d880ab0e4a0094070c6a70d6212f43fa869281570a141dc90c1225602ac86d80e114160b4c5da49a3871a1c5a15bc2b7159125d64de89050572266a499c975126521c62768a7f05f904a60948bd08c370dbc4af91dc8ba306d4438415b8556056c15644df86ca072a211c9a515c6268c4d4430596f2234c30d84de85a30b44182434188461742055c181177602ac1a04ba1824212425c9c05118420a5a524ca49063d2e3600b831f0ca2431c99f4b8180a230846304b7d9ae62eea3cfc37906261e7c12d4b75947a114c2764b6f92e212c45134b699d762d6409944ed8c720aaa26fc4df09c213b45d14b65935e12c45834add86262b721dec3bd09792d667ee8e4101e2378a4d1c4a50962268a59ec0cd1596289c5a08c1d12792cce89d82b08f0b1e140d64b2d8e4a453a465c221047e0a9c4654b218502042a551c25b062e4bf2545cb1705762d0252bca7314ce246490f8a4e923f295c5458aa3243e247a582c31b0b421c22574c905057626c256bcb2b17822c42560c0bf018e008a55fc2f31af506b60e88969035a0b5a052c22f016616ac2d880a517a90d4e5748ba081cb10ac21480e520890c161a98304957b08ec12d48cd89f2233254dca9b23c23f7254dca9b1c1e10047094ab9987a219254fc4a5125907160f481e10389248e12d83170f3d19c63388ca712452a7612d83248ce3) (ReplayFast.packedGroup 6 0x7444b4864d050a32bc00b89a11a360b7404e90ef1876035a134c34500be0b5c134834500be154c2208489074e123c0e8896910b21934536828484d317941a2805f060a18bc134897b0c020a6c495860f1f4a200c52b826122b50c1600f85e5068a017c2338567091e204c020861112f624ac5c083050795159e2f2834500be154c0e889690c2219344bd8285015e159a409c345129a017a3b4c23f04b11cce37a82848acf007c495852b1332260c4c589010ace26522f2c34500be14de43e802489b7120c02f4441803e0f3a1a2c05f128a005c1a285bf02710d1602f85ff23d50b4626d84cf167d06362758b1680bf21cc02f81838b5e060a02fc89f0b5216b44398017114e017c1bc926d14a21c540ef82d1003e09548ae834508820f1492185e519da040e0c68102888349bc2d688e0868b49bc29b42d1913e017c93681e10e2a49bc45385ad002e0f3c1d382d125e603240509243079a48545d98b8885a3229c00b8873113e16b42d4805f0e2a29442208321079e0e9c328828524860f3490a85c30b8a2e241a282d1273d110644f805f0e2a457445385a90b5a005c1ecc25b14a60f321a2ca532492170c56f845314a9017e02f88731219017e453889f10e6005c39983a707b2017c14087690fb2032404e809b10262ecc9278345143611048978255063e30f40c68bcc90270e9c12d822f0166097c409831e8ed30e9c05f8769078a339c94a8b5c8ed3096c12f831f048609043b4922a91a7138c2778a2680bf234c399887311ca0f1402f844188820332472c8a7113e16a42d68873002e0f346988b5c91a71ccc45383d908fa07321ecc8a7090a1cca07bc0f707b11cce44f83c7114e005c39988d291c34eac280844916b9234e4398b5c916b050410e48139392204a3b4c0c7017e114c01140f796b203dc3b445a1a4862dcc2e285a11911229e439860a913f060c439c01709ba19b417983190e264f6450644dd8b5a16a452d433386662ca42748b44866713742718b2e81c315541bc80170cc60ccc0d680e116e521a65398a77149e280448c86f913d114460b88510909f4f8c337444191ee0b6c441844114dd0ee61dc8b6c9007299453b834d14cd1e4e3f285450f251f464c0897c8e031cac00680788d130b3c34446c78c421a8435589f089a3134426e84d509d22e72055d2f301551a1e03f88e08b970de42e5465d93d62a02111c223114d193611089168bf7087c472458f8db217ea27dc70b169513462688b2888cb112c55944638d0e49e207bc0f901ee369a22fc255079d0f260b981751b5d0f06103884e877f033459e8701265a12c44b889bd13d2266a1dec90b133e2ca21abc23b25210a6e298864d2739077631c81b7a2da0aba0c1c1dd078206dc01285550b66163c2c582f304220f248ca8b0b03a2005c69f82850db2031c37a847d0392480c0c1818508ca0efc94a421d845e02cc36341b783ba45cc066865d07820dbc3e883bd1a0e06dc10e8463205a400c34c9026843b3e947d98fad043a1a641ab41b78fa207741de837f0cba45cc14d92e9037e06dc27a828513ea252c12f8259054a117a1dec7d106de07748b980cd0cba0a6c1e088691296118c26d9027037e13ec142825f02820ef23e8c65d03ba45cc06683c10536257c7d28fb30fa23eb434c880290d31f447d684db10070d5c5a247d1a5d227d232ec1dd0b3a03348b9890d15ca171c45a84af08861bfc3e885df845e0962257c96b01990d5e25889c085370f040ee80cd053645cc1b7886912be0d5c2c7934d10c50a6e0ee9173078216742e38ae5139e033445a84af10d6133427181cd15a202bc14d44af86de03344358ae5116a082c2ef889f0cba1b3c2dd887315a10f060ee83c122a60bca1e0c1dd078212bc1b485c7100603341b489f5134e4cb42588a8a895f07741b483c10b8e03341b783570502233425788688b8f24349b7916289fb21ac2208ae4878307741b483c089d7082c49c432985b603320eec1dd12190b6627588d283bb256c27e80250aaa16cc2c782d903a225a4189858b05a6077442c8b0b0792167400b82851a364bcc37a804306de19c40118b75179a171c04e8b3d11f2165c2808aff1f1e0ca47fd4a03a5fa09724adc0cd06de0b6e0b0895a85b30b6417982da82c3197c330909680db020c120816100d92786343834485b30bcc16c936f0781275e8778b5c85b30bcc16c83c1819a257c43442d9a2c60b6417983c106de0d5c1388b5d04be11344b0435785220a144a08357203a3a3477e8f73105640b21e0c2f30a6e097a16cc14922c60bcc16c8089095e469c1e044af895e033216dc9d701990b66179825e85a70b6c16982d893af252c43444af934e12bc56b49a795d226f2484c90921dd25ae563830f133522d69678b1890c73a348168efd2656402a2d0c5a11a8a22d42de44fd85e61f7c0ef870f0b56005c012855516ba464429d89d7089613f2345ce9f08e641422cbc4cf09ca2892231c94316920aec58e43eb878a2a8a179c02500ba218c4f08b0b0506165c1798c1f004a0174431827f13c20f242cb82f30aaa07444b488590506005c1f583a708c6257c4a58a3d055e08f45524463802e0db44af8a3d055e297c42481e90d150fae0e88969161615541d4801508c62a441f5895e88c70db48fd84628b2f2c2c2aa853905aa43741e28aa30b2d))) (q (q (ReplayFast.packedGroup 6 0x43ca0e6ca2d09ca2d12091c12307b906b62cb81ac820b08a45ab8104836741447838e9f11863fca0d6ca2709b22ce20d1c1a309d506a67e48c211de1066655b85a5157506560fd8850831f09dc143413980360a3a081c1bd17f1038e00d85e881c310047e440d78a863b942a28fc68173351488140ad964a26d2052c23b218101a67e28c211dd9017e7e58e791f3a27f4772401b802e017c05286b70b5616c435980690dde017c05280690d521acc2d886bb0b561adc1b385af0d22006c141827f002e02b405c89410ed214e49e585f10b8e40b477e8e21204e153c018846b04521d7c3fe86188173493405c895f09fa038205cd24d002e038c483892f01b229ec54f40ad80be0a0c05285af06ce1aec03483fd01ae2a6a052c01b00be0a0c13f8017015a195c05c80a504be493404180890cda45848688aa702722c2c4cb8103055e07845538555002e434c16a88fb11ce099c78e908f26c641d2081c05f003602e4052924d015a434409c8b0b0cda097c0448aa7010609642aa828312d20b5412983911a8a364c60f40a5803602b418c801700be02e40c782f305060b5c08190d303c60dec0528790831f15549f9813907d616fc5b94161966e129c5a24103802e06b417940b98036017c13f80b90aa6040c012896910b2097c04483c702c20bf452e844d1289058605c80ad0206006c012825912d217bc1c8861b05ad040e0568711002e02e42ff867481d33f0c2388e7c817302b405c80250cd902e6056801709b902b605c80ad0c21038e7d58e0b08123eb2070ceeb1c263f8c7d58fcf0a9e00c432f82290eb61e244068fde8173006c05c80e1249a02b42aa82d501720ca2070c0e101722562070c0ad06de02b40e880b900be0a0c07080d710c60ff4131849a81c30a0c1b280e125c24194358847108ce2d0a070c86307fa12040a440d78b8e257a05cc0ad0c22182c05682f300be0e341c5801b06260d641b28379004a15542ce81d112d216cc42c80b90caa035c32e83be81af08bc05983a7089211340ca8670815b006c056825f0112038496e805f003616b40708b73015a097c04483a90c5e0a0c06b80e310c621941db88890a263402070c0e10afa005c00d80ad01d1038602f80e112ce1fe207bc7dd06d9038600b805f003602b406b924f19ce097c04482590b5216b4141827f01c203a41e28b5d093a11f466940e984b20f1c2b689672455038600b836d01c20f145ae844b252a35140c740e389fa058406640e1878e06cc2b68acf068d035e92180d719da26744ac40d7a49e460c38a924303be171456680e0815b182c07180d7063e017c13f801b04aa44dc00b85ad01d229e404482830b86113c1f180ad0c0503a600d80e304aa16a42d6801708ca2d72071c0d7063e006c00b825b048648ac225805f05060f3c227847d018203da06bc0170e2a19d4225805f00361c548ae836506f2490c2e2838b002e16b42d480d7011203a412a8ced0cea17fc08140d78e2a45741ec40c185a2247200dc01f0036017c00b80c10d6e16ac2d886b30dde2432060c90d003619b443e83ce814b12240d681eb038d01a62d78068810314141f48d328037006c02f8069002e02041b2878505e5020600d805f00d2006c220855510b216cc2c58081138e15f42208555003625a400b82f3062a038c126895712f102062208555003616cc02f8321064a0df42ce838d01720bec32e886880d30d9c35b82f2803711042aa805f002e16a400d871100d20d9492785ed13ee17042df83a90022093c582406980361c44220805f002e17b42df801f0e2217b493e85c30b5e0a0c28287db05b22da200dc325064216a4220855500360ea400885a080370c9438a805f0a2a11042aa801f002e490c90a844b079a322400c801b00d20194227820e80bf005c0cc805f0aa6035c2d586a10d56029406080810b3e16ac3b4884a8103005c02f855301ae16ac35086ab014a0204060c96327c618aa040c01f01ae0664052805f0b56154c00b81a90182020431885cf0c020bfc87782a723461ccc1e540c1803e017c06b86a10b5e02940d4819927fa1ad42a9883b0c62180441e80c121a61bd40e6894b117e3e92060c05f01ae1ad42d7819927fa252c06041a9814a0dfc134419981ae017c35080a50b56263c2a98017033206a418f88ff0476491455c41a980be035c05286ab0aa60e5c0f085ff1485066635085ab131e16bc01286ab0aa60664040865111fe49143998325054e06a41cb41998d4216ac4c78320814b017c06b85ab0aa6005c05281dd002e017c06b80a5121a154c12c86c70b3d038612f8259010615ac12940c190763b847d68fa708d23082052c05f01ae1aac35085ab0b5e1ad42a98017060e0094869829b0cae189430e80e1014a1bd41d48733039a004c01f826117b2096c48f887701820f9418d892b1a8a4da4398819909aa282214dc0d700be16bc012855309b6167a134c0d700be005c35383cc83bb4f8c27f40d780be21f413485e504be022406b8769068a017c2a9801703a20b5c521864d03ba039c226869281af035c13485e5068a017c12c829b0486154c0e882d70c9a162214dc25f01062a5412c40d781ae21f402f40d7868a017c16b82690bca0d1402f8553002e07444b486110c9a0a1412f8259011217bc32480d7017e118c897833a81af18442a985b30c96) (ReplayFast.packedGroup 6 0x16e0408dfb1d96016c6d98e5b078a022c7598ec100363b341f88eb90fb2050c2038bad1d8d050e2ae87251d0a106c6518bf300131ffc38d800881033b0402d8db301d2102c766405b9d0a3b0476581431bf60204766804307e2101c75c805b1d8d020603780e318aa155437a81cf08ea3acc76082a31d2a006c00380810b66057472d92490765050e2168ecd015e050a23ad34f1cb5050e0378142885b102c76043d388063b021d9c02b1d8239a42af89ef1d090b461ff907e80cf157c3c94063845e02cc979806300ce236a0cfce21033e3a3215ec3130be60cea15acb83015e0ecc6588051085a0a5c01c82b519d2331466e8475104e1d7c20687fd19ca07d4141869919910ad615a81bd085a1b9c37886df0dda0de41418854856b10b415e82b506fe0de44af80c51a321b7c37386c114b10af636f842d0dce1b0415a837f06f20f4c24d82bd018a0b4224dc3b300a21034200837906fe0ad436f842d0dce1b041e9837d09c6139406287d11462285c51b874114950f4e49784e312650ece1d9842d00820f4c191c37d0dda0de496283231a2202f444989d087a70ecc15a842d0dce1b7c1be837f06f224ac67483d3037e06f466e8cc90d821a644f28d0e87a70ad41bf8379076624ac3789219281a1d521d9c3d317ca0eca1e9c42d25890ece21692d9076612140f886ed10ca0f1424e43b3a51602ca15ac42d06f20ad41e985df01650ad621683b30dbe01fc1be86ed06fe0de43338d11124e0ad444844978dbe0df43768379261d10b6057842d0903010496e442d88ce123c5c9441599aa09ea1f5c46d09e10da658e836b1439028e216807f01450d5625b8aea866b133c26b8aba800f0a0c1aa9287066a022c10989ff000d0d564f6808b04be243219ac08b08fa0f3a109c8fd04250c0e0188dac86032b5481585491c410b4e006807121c903960728ed8854705d4330857a81cb0a8c0728dbc85470c0415188ef1e5103961518f2905a603947c3807f0c250b4e1698f7d1f121514037830101d632f4109936102e2434c737430186023dc47c4802b0a8a03ac0ba90b08603022c6de42d3811636f42a883a100fe03ac7c3840326c23e2c0ba80251ee1011e0759229008e43ca151c08b1b7a3e1c7c4802b0abe27bc7b1424388da068400241cf81d6006a029c54500a634220d1c54500a6488a0a1c10b003504ae1df8024821b12fc60340e98116006a06fc7730f3a0d5201bc0df006e0424076836b01d2031c05f810d0e6a04ac27c860a82570604940929515da115c2268637102d043608686d906d6037c084928112ee211a086c037021203b427f886509f205da074c037021203b43d18037021203b41b583ea81bf04241b586c507fa0434305403786d204241b5812b22c61c2c490836b06d204ac8b1861d0c46050c33f870b02121b0c30780df0c1203b401b828b191a38fa01bc4cd0a5e0b4c57b8b55032e02bc06281bf0346257c5a3843f0fd21f0c36983d1082e10542d18e7d1f3e045c0748036828704241b4812b22c6188c1b5937b0302073a06fc61d0c46290c06f836b030245b49bd870b12ee302c0a181cf839e13fa0a1c67f246504ae084836b03020a8c27c86c50c524a04312890d19560c0c121912b0d86050c06380bf067604ac011414386d6042427c92810302233485c814306021a248974303908642e4181430f818a1cba151c54d06d20dac486886b061e219425584ad16ce24241ab92911a8a48f44ec89a904c208bc1d582a3092e0cd2187c9b5019a0c3c58843eba16e323414541c594161b22084c01b0116006c062810a81db0dac076801b018a07149748108838b03b400d80c506d607144668c9b27a503b624080ed0aae120c1f5448186d6119636283fd188a182a231c2af0ae5029e29c83b7014d0ff636c87c687d7031c1d443e99df60fdc78143e58c3a01521f1c54b0c290f76341934a87b3096400f41c792aa1af2054d1350152071a1e9c37d258a0c7a1dfc07f0035038e03f80e2872f0f4c507435393ce1ea439c87cb263a03f21a3d20b068d043e00f810e868f007c08543458b0609b219ec33d18262ffa11bc563046d0ca6831905707f6417a182c40d10fd0bfe36d8bbc85fb0d9c46342fb80564ab2179c5af00490b760d4903d1f910ade98093ce84cf0d9414742138426042a120c6f305f622c2109c081018a02120d9c1bd010b048487c408182160314040825b043e02140d993010e16190c4f888f0836731bc0d94085810209f412d8c6f03660c5c97791f1010906ce12d821f063e0904914808d811a182a040c25b10920202042d2fd07990206133818100fe096c0bc808103660b8418b8abd04820bec9148717039a34d416e91d301b21bcc14c8595098a4462040d39b02f202140c0807f04264a7c1cb9129221a1e7c64e81cd0dae4aa4297808105b906ce18f8657260207341a18a1b036622a41e741b38d1606ca133c07f02f209f415b8313062e0db461c868d068e4464371829901ee099c16ec0cd0246269215bc2b722522b741e642b7856e0db216cc55500490b5e23e83a885ab175c6f542d189de28d215ec35316c508de1498059046d0ade542831e855f1b6c37186be8537356c73b42699bea19b2131c1810ab22252126cb11056e2caa107c21f00d6008a0fdc18113c107ae15e8f12839b234c0e641dd8a9e)) (q (ReplayFast.packedGroup 6 0xa2222ec3071c0d109622b802285ab37b416a8dc687eb022c109430f8df24a6a082c7e5020908ae684802b045500c6018830e848300c412043df8062135a1ecc0310d4d0ece01884da871f00c422e43838062164a1bfc0310e910df601884bc86f700c44b74379806217ea007c031001d0d4e01887f4868300c41ef433d80621f3219dc0310e750c8e0188728860700c489942f180621bca0fbc03103ed0b8e273820120de44b45e742d984120aec2dc80d306a60e22142cbe90ae9004e009801d05090a5e0098296859b151441942b58f4a1e843c787970d9a0bc2151c01b050d0a7e33e866c852f00741a042858e7a2b6a13fc4e70dd5096630e862308ea0c6a00ac015059e0cea10ec5e90a71046e01881b517762df4152811b043908d616c908107ea4242023ce9d008e3a8411a8e9707e2101c74d81291d3d08e63b68765185103f68a080fc846b011c75084031d39077647b868e808f006c216801b011636ac03f80eb0302394c11a8e970dea08e42aa805b000e07742a78b0b10b2013402780470532397c2128e988473006c075808b1b5608d474b84830de908d672983a10aa204ac9b081751d0d086e4e0835112e107ce15d917683e30ddc50841e780ea3c9a0f1c23d09d9066e67589a1051d04f67ef855d1f9d041e2a585451fd502ce77883f11dd1014615c80d1043500ce2509234806300cc01880b3045e1bc436f837f06f2041c1d9825b011624bc0288930820f00c437881f30dbe078c1bf8379021e0962019c13d006200cc059822f03e21bb41bf8379020e096c92c808b093a128a083c13d006200cc1bf83791256007c083804317220c8a09ec6f10dbe0eca028c0330dbe0dfc1bc81e71b2100c6018865700a100c60188c2518c200d40598dad19c500c609e803119d104f6630813d0066155c230403198c20ad46718beb0062278c059413d8166338c15a8beb0cae0c0a028c05117ca331a028c307092d00ce09e8239046a331c0cd8051006604f40598239046a331c63087e50eb61e2463d4235850a01fc012823504fd0a1611a801b04ff08e414f8050847308d413f808b06fe0dec11c8bbb00a2006c19e427f820e02cc117825b0de21b7c1bf837904b309fc495423980a208e414b840518ed08e611c837d06f20c7c059813d0abe0144132875b0f120e0a11cc285016608bc12c8239196e2fc4632800305260a8a142c30705090a8e4ae80591a090a16059822f07b208e213fc01b0bcd08e6059822f06fe0de412e85d3020e24aa09ec05106f60dfc09e8235181a0fe46b38bbb050908d6057849a844b0efc657413d80a2089409e8235059a103c6c4423599c602cc117837f06f23564151413d816601446718c8104ca1d8439f8c4b044a02bc117837b06fe0de411a8d9f0f1633f408b80a304b204f41b682f3071d04f60288033032e08e409e4235816601446718c8104ca1d8439f8c4b044a00cc057822f06f60dfc1bc847b01460e3c12c827f05e6330c1b68293032e145c4ae4225893630320cdc0b30abe01446588235052e066c01c87e5056a1d6460b8bed0eca0b8c1124235846a126e15a819a89271a8c356856a891733b43e740f39c2e03cc7f044618906167a1d4c04d1192196c3df884481f303c407c8e4486bb03e403d42d1833a384a11cc47100a108b62dd82a0844b1d9c006823882971804690412993aa11f41d48013002a089208fc11f008a052a072c2d100eb01d41fb808107e24182040c12908fa01d41f8812922d2425c072854b17063af423980811bca05c409ac035188e4b9c3808760810301d41f8812922d2425c07290eb17063af42398035214a149c04583c520ee02042498d45026a412c0e1827d25e63f7c7c8894910564d7c7a94135a12e08b434b87590ebe1c6c3fe90ff0a3e3d4c61f82da810311cc0408461231e346c7fe8197118634bc09a42af99d60322094c07507f60fc484740e580ea0fc478f4075a0fe351c1688407210a039409480751d6904a624581bf0a0901d66a382d1080e42148b4908b0a8e11cc09480eb1e32022c01a82291bbe1d840b8873f11b201d2094c3f11e3200d41f88d47080e42148b4908b08e603942a380430b3a08a43b0873f08fa43ac15786570252065c0e18005208e12c434b85288253005c68d8461038a17a409442af88fa45a4845854704521d7c3fe851f11421a5c7fb904715d6070c26184c111f103961f88407210a351c24d807f01ca0a641578eb501161d5c34d42af818a0d72072c69122d2422c2ce82af03863c641ae8eb50a8e09f46238fd901ca1d742ec858318b1126e34883f11a8e101c84291692116151c2ce849b055e070c13e8d1b1fb23c647c485d90b06169c4078763188e3ad424590a2893715cc07680430192503429c435d89160522168c2d108162cc2168c2d11c850c16374849a85b3100c182415986ba05620cac201032909462d682d884970e8436941b784a214c410f8527036e092a26dc92304bd136656e825e89af01042e844d586fe232a262caa304bd12de1bd860489371bb42c7447584422952216c28f039e0a121e9c1d5128d0ece1df85ea854709640514223890a46da0e7c08b1641057647790c082872fec11141138c4e19b2040c11308c1016e0408ecd00b60f4c756408181c6016c0128e951d5a396c2a8801b01d6022c6d9817526c1) (q (ReplayFast.packedGroup 6 0xd43938078866b0cd41b18ab487d3039484d40fb81f62aec2748aa08433086459143e5806205221eeca8d06490efe02180c9003633aa1dec03b051d0ce60bd811b0f320ce2142c54505090ed64de85a513810ece4cc85a513290cfe1a8833e85033a3473a83b305023a221d9c4051be6100c74983ed08023a2ca018e8e875f161c11b42819d1a0a0474983f1080e3a2c0948e8e8503103c74682811d160fbc7479169075e016a140c2810aaa3a4474685dd0b1a006c97b80c505061a1c03f88af19ea2a0c74343af8c1a3a4433692ec80bb198c02e861d0c4645b21d6c6a30d5a0bc2162c44f079e0f341d286ca82e70b140b9438f839e47c209ac54102690df632d8035188e49a43af85230ffa31c21bcd1a300d610921b1c4e315610ca6043846d1cf10c161df871100fe005c2df85e685e7114c31642d787d23be20ebc17103ad03e60158b5a81e703e40794235846a0ca2167c6230c3a45b451c42a9819a289c2528a2284b309bc1434233a1662a720fbc6310c920c5c13441f581160f3a0cfc19f204d07c6068847483b701fc00b8a78801f003c4a841d38dba1492065c291019645b2010c02103e1071e010918a838300843a641bb80422a1a0d8c021257d060e010875282e700843a7411b8042076a084c0210e450266010875080db008436a406580421fea031c0210fed017635786a505e100de01b8ad31dc900de01c80351cf100c601b805d02121a8c35684f909ee03b4179806d00ca005c8a9803100c6149c2988055125618ac32791f280c7042407682f306d60a1c02e86a300c6454c192803181da0bcc1b5828700ba042435184f900da01948a980990062018c06c85731b2d018e1c184fa8063026407682f306d633ac0328017051e031c08481b10376018c12d833b00460a1c02e86a309f2149c297853104f60d8c1679273248a00c49fb837a8133018c12d810901da0bcc1b5828700ba1a8c35684f909ee019400b82730132149c2e6837d23e5026608480ed05e60194031805d06d60a1c3518ceb051e031c0d881bb0d5a13e427b809905520bc41c78499078d0266860801706760c0c3494063821203b4179836b051e06ec0d880c7050e33ac02e86a30d5a13e40368065002e124c031811b04e60a94153898f01320c0c178823b0609046e12788c504820ecc06c410981da0bcc036836b00ca454c17f85730236070407682f3023601741b5828702e6454c3118383030604220e0c8ef064a4d944af411b81da0bcc0e0836b05fe15cc0768065002e1c7c15690c1056242d446e93e9023614e49558235077a417a0e0c36b01da01b4179817305fe15cc02e806522a60a1c084893082e702fc60d88ba82131c2c1c183dd04f501b61b5805d00ca454c084803702e60a3c14380c7191a301c17f868112ee0dec3928017064a0c7c0528bbb176e01b434440e183823f840708fe6838307047e184071f890706201856e8307135412c4173821203b436941639cf239ec1fb8e8281771c2c0e3405d806e0dac02e828f017601940c1405d86d6119405d806500ba019400d870d08c6313c2f3405da2a6017205dc109188a0dac1fe4099854a0de2032c0c500ca02640e0842c8133022c929836b21690196045836b11e9010672185d71c8900961df87110c4601fc00b83e4804320fc010853d075900860e9849503a607d401284870242008405d81b5214500860fa8025090e17fc8bf8021002e048489f80410132026c50580230982019423483ae817707d401284870bfe45fc0108041017602740d580c8817707d401284870bfe45fc0108017008207dc38e90c88043048402091b7004206ac0da80bb2552058c0fb409982e611f438d87af075a07d4012885d10c202641cd81d308d204842468856813305cc1d6847108ae02645e9417382e6009496f81d282e70eb4238809919060eb423880990aa208cc16b87af02e61c6c68683b511de32b21d6c86703ea010c4108024844b0edc21841f58fe20eb401284110eee154c0fa86b507f208943a241f5875a0e840fa43ad892a219c3f88025075a215c0948c3b0e8a0ffc3bb43ad8fe212cc430885d107e0eb43ac8d9c875b1c6c1d683c50c8112ce0e9846d004a14240b8848313bd125601290d310cd11f61d684bd17a5026604c91b288af143428481710f7612f21d7cb831aa50b5e287850d0a1212d43e987d70e361ecc1d740258dee009423981d309861fc45c18494804b125426187f1004a219c021850f0a161434284812908fa0b5c2968b6b170a2dfc22b81c4804b125437b80250eee130c3f8883f07ee1d1425f92db0a6a368c99581d2892b215c24a80250eee1bdc42e86950cb6143428484b30fae1f54402881f0f0d130e01287770986104c42b44c3804a1ddc261841110cd130e09483ff0e8913062878509180231ca1dac50f0a1a0ed224ac46b0ded0ebe5dc83ae804b0094207c347003507d63f88857081e219a04cd0f50759009600d885d107e1bdc14184950502213406283bf0a12176c3ac87610ebe1ee43f187fd01321d142c692f719ea07d4399802507762d320fac50b0a12119c96d844f10ae1a6427881f50342214c6bf81d2800f001c37a44bd8a1e1434a034031837606c419d803089473bf46fe840b1e05126e77c84111e05125e072909488f70e249d18c5288eb08249c84461975a) (ReplayFast.packedGroup 6 0x47c01880fb030a138c5384185830a0cd20c4c211031210e40d581c8813f03ec19a809f030b1124557409f866a03ec08f84cd09c6062426f808b00fe2adc4c98199111e06245478185040a027c3098a990b72447c4fd8b76830b0d240e5411f94e213945c38a0512da129c2248a0681bb1bec1e99204817b13bc8e583510c7d01ae045825f079e0f340858043017a01ac9488185155901ae035856d041e037453e83c281bb087c04580dd023e0f341e7806b076e010c0da90dd128202842cc924d0e6e0cc429d8557074a0f820dac08b079a097c92441ab8356007c12483cc835706f40da81bf09024a0c0c081ab04960cec560424b890222d412d4249890206f40c080bf07bd08de26283cc84572e6c18f422196320d345844023804608f456d413d844204f2028c44500a1078e21a82d8829b00440f1411f8a4e047a07cc62506c500e65e48be6803b00e407c4015803a005202fc03700bd050e0c086888227044c427411f8a620ee2081c4e3237d02ae1ea803d0285027e04582c48103153c2a5909880eb169418740018002016604580aa8003022c4d0809f00020a0c1514001803e000404580590336040c03a83f70a7a41b202cc9a100360f1404f808f0102095402c4081810240d202cc05900ea41ec8448f97075e3d6a02cc0811fd500ce10e8c208003007c02c803300b2022c4d0809f0002151400f811f04aa0a8c00d810304562b9c0a687ff101208e43b182651efd08ae83182491d7d05362eb931315cd047e0458001023e0a0c14a411f9342027c151405981162684000801f00b20fe404f82550546006c081811f0072100c4f7855f15e1047e41b83f11e8620a475540598116000400d86d28003022c02c811f07e20f144d0809f0a8a007c0a68255077e00cc7a48103138a1ffc40487650ec608a491180011ce2363c732414d878a26845fd859d04560a0208fc3c5011601642a2801b023e406c2ae8fb1205600264f78cbb083a002208fc9a1013e023c00d8545003e09541df8103023e3a0c7f08f331fa60ec4911411f823e41e47a588291d61047e2ae811f075e3e4c40d8e72823f3d5440d8e6680b3007c08f83c50116268400d809f20e6408c7c58255077e3f6c7a7810300b20a4c75b80350599047e1e2803b023e027c04580c8823f022c00f89a1011e047c80e8f8720e209542c18033046e3d3208fc9a1011e16742a2801f0baa053412a82870206047c91181a30eb23d1c7e682391f09047e7378eaf1cc6047c73d414d8baa346c01d90150346101c140814d203d08ae11590bd07e2068c80b422b87e23eaa10ec471050107b632b9268827310b409c404588be096a01ec03d008a0f3a0cec5270a62191413441858c9230420a5c07f24b2184a0a0c46717220e8a09ec38312c503d6306866c81d31b6c9da407d82e23a0a033c08b00ce03d4247804700fa03a41e2829b043a3c1482581a3208103d603380e901ea022c09e801f19d648640a08960827b03a414740f580fa03a40338467011617a429c804705363c14827904b139a00d4142852325ad01f601f818100ce0f1407a813d03c203a403e808b003e020c0cd818511ba2ec427a846125de301c214413d8856164421740f581d217a40c0803f00ce0f141d280f524b6022c2118b71022103d69db844d01e901f6242806780ce00fc5c881dc80cf019c0a48067007e011c8d3829b0bd2024a033c8ef0062182c1e2808b007e469c00f831910fa0e742f4829b00ce4bbc4af82b103de01f428e4067808e3b8c7de8f2b006a019a08fc583046d04461258fe30802120c019801f0066047c73e81111fba11b453541119fbe371408f8e7d02e20444775854504963f8c2008557029642947dc8e1300f24d840ce82d282233bac0198fdf04963f8c2008557023e39f466c8f9f022e04f4796821f03da0b446e281711a12293411587590ec23f3c3b681110e5642942ff856d24921cdc464807b1c2614ec14882e10016012c02481fd033a15fc13582c9059619e419c42d19f3e07b41258fe325a210020f6c03308ce007c7758fdf023e39f45cf8dc4827b047c73e8fdf006a1f943b0872b027a14446e2413d803e00ce7ef8401023e39f409e8f2d1dd6096c01a83c51f9e0b447cf87e503da1d6438d90ff095200ca168c4050802092c7f18557027a047c73e8eeb006a3cb47ef92450cae36b209ec4051fbe092c7f184010aae047c73e8eeb006a151409e8dc5086205c47dc87e50ec21cac464807b05a64294168413d823e39f401a8fdf08020f1412a813d1f5610de330926888633bac2028fdf04963f8c2008557023e39f46e28171084a3e7c91a846d086e3f72212c601179218ca202c24b1fc6120c200c11f16a1092e200824b1fbe196c00f811f1cfa3bac066854f08e60c5c623875f0ffa4b3465c44019b8a047c73e8eeb1fbe04d60b884730269092e3068fab0cbe1a3a08fc40104963bac7ef8545080a3f8c32d811f1f3e4b34412881f0ec61e24684880d1b8a0f147e7411f8802121408f8400880b434c200d1dd049710047e18c7d08d23f74125840118fa3f0c2348c3b1fb910062008fe308d63f7409492e917060fca200c467008a2e42125cba704950f261e4853287fb007c1e6419383260f2a1fcc0a100360a521fbc0751d910fbe7db8fb507ee3efa1f6c03116910d8e385887880f3))))) (q (q (q (ReplayFast.packedGroup 6 0x220a171c00712ad0b6600389348267001c09942d3800e2aa2168c017098d0b36003894a8597005c22342c9800e1f620afc01702bd0b1600b93e2857b001c4af42b1800e2b92151c00725e50a66003892c8527001c481428b800e24ba142c01718c50a0e0038d1a8447001c9234215802e0c0a109c017225507e600b90c68193001c06441f5800e08520f2c0071275072e00389368377001c4a1418b800e24e20bcc007127905160038904822b001c48c410f800e24a2075c007127d027e00389108117001c04f407f84b61a140a2836c802f005c003c0eb011601fc003821309060f3a075c07f0116001c1098347178607d203fc08b04be001e003807f14e610fc53840db94e629dc48c8a0103322992062c47f0995015638880548047005c22685c90026008c4b083a7079d030e00d83e68103055c31e80630bf20bba020c04b022a1c62017c01b0515001600d80051c020e84610846f08e2448c0c58e47174e37da002ce2f008237dc0178e471c02153c623875b0f1200140b88da5078a390c0f28e36800b00bc72380050cb6390a002c01b1c8a01046fb802f1c8e380462387610e7e11cc00281970ebe1ff4717851f0d221a544548e40805f006c7008e2f051e120c7178557008237dc2128e1b022e00bc2368e410bfe3482020c57d1c5d00be01780811b4a006c722887516ae1d6c3c48040810305c441140419c8638bc00d83c51c6e010461a406d8b6e4442027c0d100da071c3bf82e5130d01361b381ca800f022c0268db9068e013406280c3009e001c410803c800f0d1c06180c5009a022c027800718420e540dd8467021a12fc94c8286809f022c0038de9009e00f40dd932b170636ba027c08b009e088c6d7404f811637a41be8de4809b022c1e78347018620840268285009e022c03f83f5079226f2027c111009e001c98d404f8222001c0758285009e3afc0b893610a8a4252026c34700fe29cc08880fb009a0a1400380eb009e3afc848817122d202049b0404f800e03ac9e18171264501361a3804d011605e4894804f050a2b8407d80db021e07e403f8a73018a02bc4b683b31316264c3d88b47131227cc3f4404d809a06fc1414285874208e2141c3a10472395a0dfc1711309013e0038f20809b001c0758283009a43cc03b854b2129013600380eb009e01340df828485070e84045800701d60a0c6a4872104723992142d07924923d52141c0810a96434c75f426586da286c02342519de23fbc125cfeb06fa3a0a124d0391dc901f603e8dca8083010408842458eb2160c4a9423b8eb61e2440683c5202d08e62be803c837b1c6c98c416182c22702078d26105e1037e04880de80c3024445c90be807b038c088824900c2418401e8e2f01e2418429f824481e329cc0888f0b05223674983875d0eb60e043c1878905824c4c2bb851b01e23cf42ad86571bb608ec61f886d201500f6030829120c2044400d9063194200f45398f0b037a095479e855f138a1ffc40487650ec616120dec1bd04fa40ec785806104de4184088801b1942418c29f82911bb600ac8a485fd0eb61e242bb83810a4208841f141bd8222006c6508a73007a0c1c83181bd050d00f608890612016018400d8ca114e60a44785803d1d4e21bc3ae875b0f061e2415f936f1386146a01ec03d1e16418403083c703ea005c2ed87590eda094411c87c904bd08e608881f50cd2252a0dec45f04fa3dfc78590610a7e044479e825b04721d649118001037a3a9a030c061022207d44af40618222006c650824b078e1364132825525fa28bc703806105120a1c057835904e32c245148b4905c62d02030c3c700c209c481d83bd19d60af422c88d684cb044400d8ca120c2099479e4271932209f471f4265a0c63c2c29f931310121d8c2ed424b84960442128c29104e202847bf883120ad092e539824980363282122c01b20c508b650791b52299087e10f840b081240c210fce27080e388a107c0d10572237a102c3bf051d07fe50e8971061228620fdc49b1bf9077608d877d0459074630e80cb0645073e10481ff1229072e00d8286839314e48938234837742ec6f3410b8b761bfc2f140ad8e4a027a02bc0ad1652015c21d8a6a80af24ec4da891b02160d641a48b2b088a015c5198367147e19dc0814057965626d41a4805703760d9c5a941bb96561c141a488d480af1114382865709ce41bc3f387e90fe61e5c3a3881103922c040bd8677034e1e6c17183372226457c4568af3026204bc96681bb103a033c02b41c9862a4db20c0c20b083d052e18c8426817b02dc05e412b847e4302085c1950782244a06fc5a501be0d1206ac8010edd021e04383291f89027e29c82348033038c5394011802200641228c108037001c00d406ba5121a3a003c1f500fe001c2a980d50116073c916818107761ccc2078179079a122406283d900d6097c4b481d10e6e027c0fd810b02962232003c08b02f20354045807f03ea48b41dd800704be15544b481cf03f6103c06289f903b9042e03f85551616116a003c1f5000e103a06ac08b079a022c0e482130216094403f8859071e04ac5858299075629c44c28a4f14ee03ec06a8a688217022c09581c9000e042a0e4c08b039e072435b818102561ccc1ec83cc839301fc29b41bf82e24f0a0dac17b02e506660fe80b700e9061654b8ac881f7) (ReplayFast.packedGroup 6 0x2e071830e800f006c2f4800d000e021413e82830546006c00582c906a2010c04780130082096c02980371f463a0c7788dcb03ae09448b48140806f0a8c141827d010a001c00682c906a2023c009804104b6014c00d805b006e017c7778db51dd23b7c16f8ef322d20fec776405f820e488a01bc2c904fa017c01b8351011e1d643b68345064e160c164803502220f3426c836d0d220f8c2ea80e480b70b2402d8e7a80830b2400d8307000202cc088401380360a4400e8013008239446d48e6b1d02091468440418082017e774805b87e20442020c107006a08a43ac876d1b1a00de7b183f11ec9004e7b38e831de23f6c083803526a1002e0068007010a0a0c00d8013003a0124148827d128202bc13e8085001a010406b803719963b947b08dc31cf23f1c11485830eb21db4135800b012e025403b82fb02de05a4091818280a7259455f4013801a021400d801300933f2474184710351004e009800d0692169451480eb01ba2d02009c049001a001c057801304b608bc5a481bb08862d245688a2d037603442dd82a103fa03f2024c00d000e004c12d88f3000e0034042801306ce006c17083170466012402f804105b9012635c80e08083100c088401380360c1c02c800104923bc2006c01306ce038c1418007001a0af41e7801d84aa1592009c013007600341e74013801a001c13e801306b20074064809b00820aac0154041819207d419e8165063e0284141801b04aa038c479894114be1414045401d80260d6406480a1001a001c13e801b060e07d419e816705ea0be407b8f0d0002096a009c0c9000e004c1b6838b0626059c19e4013800e1e4406480a1013a026c006827d0546006c183804100020074317807f239a250400986e3018a1404045401d860e00040068085003a001c3c880a1013609f41a480af003607ac114875d0f060db41c0838b067a0544245804900b62504029808a80b701a40ca805a80d3027c15c8a1280b7016c0e580750375016e15c8ac500ea2b42024c1eb003a02bc16185fd06ee03445148049032a016a024c4cd0091016e0b9817b1611014e02984550896140a029c01b0ab2290a024c491024e2caa020c0c90142006c0068c091e190036003808504fa0a0c1518349015e006c18382c906a2010c071804907160e341b3835906260c6419e816700a6003406c804104b600040e2931b024609c2020c2530482149c5fb8770801b0c641898351011e0b2414180af00360a444a08013052e16d4117825500b601045e1800d0125014e164808504fa006c029829107ee03940f38f97211220c48a392b680a7038c164808500360c1c1fb80e503ce00046f7817106450106233801b0082014c2a292230eb21db403488311bc204d40eb908d27be3fe2034c01b1b7e04d40eb8f9927be3db2029cdbb1dba3c6c0b888310eea1cac1ae8f208083119c183804121b2014c1f8806904d63b6a034c3f10a7e175c3ba876f0eda1f043c4878110160afc16085a7039e20e43d487cb00d2034c9eb842080d3073c51d83db02fa02f2029cdb71db205c413587750e560d7478a40418a7e175c1838035244619cc3ac875d039e1db43c182c1008236346de813503ae3e349ef8f6a808314fc9118759006a175c1cf83f10b020f8c41c86fd0f4a1ea43c787cb0082435c1c28b7b169e07649474041806a085c029804101de10845bd928f169d016e164801b07ee016c29f806900f239bc1f88e7080f3160c135876d0eb2089a034ce5507e2395a02dcdb11cb23adc73992f91a110126141800706a200ac31a801304fa1ba40249355052d01260218a5f1786199a015c0e30579001e02480e30096001c02a400da7c24c6c991802b02e2041403c8761001a1cfc8748973264d001e1ac800680ab028c16693f31219012e071836705990126220804900aa007c042827d05060a8c1a88043172e026c1fe8069009636a402d8e5d1d0200ac4f1404b8036012c08880e314e6041c0b882510dca17547984069836e49244a0859b14e611e4088404b9b9a0df46e44049803e36d40428e51005209f476a8055015e3bbc0248043172e3bcc0b883a905be201c7678edf22723b9a024cdb51dca11c4772801b1de23bbc29f858318be13341a4839b0f6e1cb43d7876d02e204dc464807b0016012402581fd036a09b202ac055010a036c043811f00d1036e08f808500aa010c0a0801f05060a8c00d8e7f1dda3f9c6e3854b03ae05c47d082750dca3cba02ac01f010a006c08f80db06c60b241f480190bae0b5402a8f25026a3b121b1c0db010a12440938a6a81b7047c00f827d079e021400f801b05922f0c1f4846706c6036c16a801881b7151400d91490eb21db43b280db210e3e5476281d7106245645d58fff05220c9c55f8f5886c73c9406dc5d70031015608f909c800f001c06d4017802e0152011c0070045074600b81d0839f001c0e74205800e0812157c007055d0ace00382b286a3001c52040ad800e02b20e4c0070391015e0038056868f001c1df405d802e01720adc00702b50b3e00b82ce8677005c5604339802e0de219ac00716e1066e003819a814f001c05341c5802e07120cac00703290cc60038930831b001c0c64113802e044a194c00709750c8e0038974829f001c0a7430f800e0dba181c00715ad09e6003827885df005c42542e5800e)) (q (ReplayFast.packedGroup 6 0x1ac5cb80fb20610026034801b205640d400490231e060f14041901b0aba3ec485e8b8b0346389c14081210595002600d90352056021c78185451f62493480d855d0011021e00d80451f6101a66ea80691ba2006c6ec840707e2375c0948dd280d301a400d8dd880d3100c6ea4061802e19b202ec01b056d00de03084cd0316017450e81fd006e021c58c85b9087a034c58b870519e608c4530406180ba28740c580b7006e021c00d8b19087a034c58b870509ca4244116818107a2175c24b405d806e006c0c58087163210f40188b1d00ba2c5c2d284e3212101766438b11006e106c04384f500c100de0438b190316110c5878c51010e2c640c58b17031a00dc56382bd0b7615843a58b1d06d2009201bc05d143a039c2e7818d162e021c58c920f00622bf458e8677006e02bc02f8349027100de0188b1d1362021c0c68b17163223a427187e90f8632a401b405d810e2c6402e80871632062c58e819900d1021e58b89b118a20c142568b1080d326fc57e406183162c5458c8b0f072e1f143f38c33162d017658b8705031600941a4836111aa2bf2023c4e7229a1fa440887470fce1e5c3f984450df60dcc41a833702f62f3c33b879b01621a742fa81530026042406780608083005c05d4025802e006c63f4017802e006c049870b004a1b0c0af81d2804b0d9c04a80170126006c02086a5004a000c1478069010d0096311804104261a94023801b012a009400b80930c4a096c11f808f01390106023801b002e188c312870b0d86025c020825f04b615ac852813d05110106020801700361c2c3618bc90c4a017418d85bd0e11017631287350e11010600b804700361c2c3618623059e017412f8040812f02540128047002e024c04380030132017412f4047808e434400b80470c3a188c0ed80cb012618940188149012e026c04ec099010d026e31292d081330acc14940978632007a023c04706f618940af8606808f005c049861d0c4a1cd4023800325a245fc043404780361874311862504d20b148b08031008e00ec13c40478c4a022400b801b0c3a188c0ce8b91024a22ea00bc61d0c46005c023408fa14a0a3a023c08f0d6a1ae4049862500620524023829b0f79023e30e8623012e076c14280930c4a074c04784ad16822c7c5388179029607dc58b8b5503c5023e311861d012e0a140ed812301961ae42668093028a216c42f8323137a26ec4cd914d004e26140478a1f1361025e35c86a306f6025c3858392812f1a8c38586b9012e188c04c40978d461c2c1788647012600c4438849f1699025631283e48127024c31280570c3a188c018870b14422c4404a834906962c0404c801b0d86133404b40998ef20bc425b82770589025e59488ad1156079414280cb03b6048c5648b2b004e23b204ac62500ae2c440188a2116520094595830316c1024e3128b290c4a015c588803114421a0c580834b0d022c9c0f284d3230a493c595405781c6015a047c031095a25c44d784e112fd022e5458178802f006c00b40858036099a03fc557032101e60d5808480ef006c56c40758036253a034c0430281017e21f810280b70ddc17382e903b9014e44c890e808b2434001c0e305c611040228003062a0152001c01f079a0e8400d80e300061cdc8608a7327c2184c0df82392645011607182cd07fa1c4c1cc81e121a20e446c54041a1a219bc5228273058900de41683d10b4a105a011c22107da4eea009c37701a20262007c00f0d06038c003801b00620abc1a382a305060ef44e582870026096c0298343176e07a401182410d5a0894056402391c60bfa009c01b001e001c0c789cb01c6004c011935d0635008e071801b001e00c44e58013000e0bfc0c7828306b64d749ef401380620a0c00780070036004c0ac835b075a0bdc9ef40138d060f72007c007003600c4151828324fe003c009802319d60a1c9308a4704f60dec297831d049e30f2011c00701c600c4042800f0026008c5e1828324fe02bc00d8287176e029c01b40238062001c1a3847f001e00c415180e3000e006c143802316ce02b201bc2bd00360c1c1f78163277604cc64a81850e0e07c2009c00f00620a0c93f82a3000e006c38780130626008e0cd8ceb050e105412d4013803634f4675828701d203c2007c00f00620a0c93f801304560c6c33186230c3a0744521852f03de0b42009c00f00620a0c003801b0e1e45440ef801303360d1c02240139a7a0c842648623093a0d4c0e8400f80620a0c93f8653187a091c007870f009a09cc15382ef0b960d02007c22b09920b3a003c0e3006e003416680070062003c4d18037001a0af400381ab0386003c13e86650db606bc0dc90ab055a095411f894102460a4405f80c700620f341e18339004602a402d400f8026003c11b800d001e00dc00382930566093414580bf12c211342538298801f001c0dc8013038602fc063827d0356006c4a081230082003c54982ad17864bba007c01b000e06e40d581c3018e02fc13e8941008200c40d78255079a003c43e8666808308d41e380a90672141a009c041000e00c431780bf018e09f401b800d0386006c009837f06621e344a086390392155c179405b89a22342020c00704fa00dc006803103860af4066894102462694060833308a2053419d403786ca001a009c365018e07e418f400d8222) (ReplayFast.packedGroup 6 0xc1c00e800f145e2d12007c01d001e289c0258179242206645658a2b160d007603e801b003a01f401b81790412012c383801f070e1ea400083070016006c014836b144e23ac266804110d500a60148000803f00041a4801f00530094435401f80fa006c00ec0350051003e22e8001800202bc00f8179016e02145134001805e007c000803506ce007400d828f068e0f3a000ca27000229c400f831315ea0c6406689bb0096002c0bc801b005200b45158b0702f606645a2870f06ce00ec58f812b051e0d1c131800f16b900ee0ab83750c761bfc101801b0b72034c0e381c106564132017c00114e2007c4dd831315ea055c1ba8319019a18ec02586ff02f2080c00e800b1166006c10883651a7e00c414386db168a00d425c8acb145618d488b8b070cee00bc58f87250b72034c6f3908100ca046c039807107ae05fc4678f20805f006c073828f018e08545ae401f94e2012c0058179006e01f43838389003e00bc565803b08ea07540ec80d3163e43044a089bf014a08bc1308b0715ea0ad401a8031169900ee00f8179006a02dc0188a26805f007c0bc804b006e0e243d487390016487c0808261015e00bc0bc8035016e0dac513401f80fa00ea00ec0010096002c0bc806f003a00dc03e870717b603fc58f80d102ba2b2a00ec001003e0c64006802d011a0072000c00100d226ec04880890096024c0bc8e07145628bc5138b0703322d12048c09314e2024401b888b253a052404bc1e1053d024e0008a71012e00dc04c814b01260e4450140998132012c0668097006e05e456585bb005a26ec4c3877b0f1e4a4c57a8e070156275a04cc001251629c204bc9bb070202440444069850201a40b889ba812326ec000817900960e243d487cb012202640e981710cda2ca4140848f079d024e336809900020f2c4dd81d302e22ca424782808123064c025817907560edc04b4089806e2d74048831f01110246025817916ce35140498b1e811303342548b5d02f2012c01b83890f4244c403e8a71011205b40488af506ae4a4459a8aca812305e4039804b00fa002c01b83890f4e20543d487cb0e721e943c787a10e0e0dc410188b325260c3404d85bb01a2042c3a0921f0202020408d85710b06024408c8218813708bc025817915961dac860809798a62c7a044c03714e2012c03e8179040602644358b550136432c39c87a7103247d41a48089004a2d149c782ed159502263248cab006e012c0bc80890cde01845a2809703e62c1c51381432159026e01b8a7101322d5403e81790406002c3f0916b1596029458f4099800201a204bc179006e01f443d408b8692009202dc3670049013e04580288073169401d40338b76034415c837700b6013a000c097007201bc0198000812f01bc000801b027e3c0a01cc06f000200e4610806f0002025c00d83a103f60b5c20682d31dfd025e01c806f0002006c6108f02807301bc000801b007211bc2348097206e40cc037800117061044714409780de4b7c01c409586320972041c1110062020a049c3ab08f500fe01f8048811f1694014402381c6008a045c0e30769021e0718b2a8107038c0a7407f81c6056a03ec0e3011501ee071832280f3038c219406b81c62bda033c0e3145101760718b0880b3038c075405381c626f2025c0e3168101260718b488087038c59d403b803600a2003c03b036600ec02583670086001c0304043803e0c94295898480770124021803b079d012600d8031055d00fe15d81ba806b038c5a285a5168100b607193bd02f100a60168dcb006a3f2401483c51fa500a67f5855d00523fbc32d8c411de100d601a8fef005300b46e592df005100d62378bbf1de100b601480791c2e00b47f38409022100b6016812907e500a6024803f006a3bc47f58e831b9600a43f287610e7e1cac0298fef119201ec46c846d1fce45a4079405384963bc201fc07d006b3a0c7f58049078a3f4c2ae80351f6200fc77840359d063fac02483c51fa623bc7788f33006a016402987e526c61284420405980920f147418feb1fa602e477880350aba04440f680e30669014e7418ef1006a23bc7998feb00920f147e98fa30fca4d8c91a81bd0eb100fe01a8436805b3f247788551007e3a0c6af87b70ec63bc42a8802d045100fe01f86d305a6038201fcfc91de204740a38c2108de2e9c7f7403d86d6009201cc21d000100261af8258800b005c02e4001800a01a400d8295003600f48088ef9081638740008177021a1182002c0690012001401c8657003e019c01f80590142038c0768961066a053c22685a5171d00fe01f801b00a62e5c10f406780360c0420383f1203e45a42fb40538816014a01cc0090072019c2ea85d91f5d019e03480e3007e0f1420382230cda2e5c8699019205e068c14040398036101c2518eff01c645a43368222800b40a477e8039000a0f1480b855d1882434c16d4005a03a001477e8281205214fc0339222800b0ffc00282db22d21ed201cd0290a7e3bf401f806b205a2e5c81380830502023c91180670cae00e4348807e80cf08ec814403985023bf432b846d006a155c81487e517be1d847f880870072019a047c1970592067a043c7e30e7e11b40d0824317be12c47f883eb09060d52041c06b21a640b2035d0290a7e3bf432d8129204e1a5423591d0801301a400d803f0012))) (q (q (ReplayFast.packedGroup 6 0x270400a843b265100560088a768027005400c800100361f7c108828704c2455c009877c802b0044002800115a2016c06684b11335004600c801b002201140474011800a000400c870500160044066891b08760d241ac8015112e226c4cd8a13158a139c0bd8017025e13ca00ac011019a0c6448d8019002a0ae42dd877d0bbe261a00ac0190002004e3f780132299004634880050036008c03d804e800b001400884cd00260d9401881890181004e26681cd035a1a0403b40118032002c01b82bb0221001e2728000800b006c0008019000a00dc8c283490022001c12c8802800b00141c880111219001e00880010032001c5178037230a0d24012890c800f00440038001003245343f987ab060e0e2406180368023001400c800b000220bc01b82bb18ae0c1c9b740058006006c0028af300222bec018801300b60d9c3878a2f22a20c840f0801f00ea0bf411f8014803f18a43108a42802700140008019229a1fcc3d5801115f600c450c801b006e0aec8c28be1069209645774011800a26b400889ad26520002008c019000a298c0088a19111600dc15d80128023000400c914d000a298c45288a30fd21d1c10593fb006e28ac21d8aef0692069c0978016800b000400c800b000a00dc15d918518ae0c241858011002700e400c40118692033401289c0800b00140088a7700b60c845174011800a22dc50080051456000400c82910006002c532914d0fd220443a387e70f2e082c3828677179e20d40d3879b066e0d3c889915f016a045c85f82c70eea1dcc39f87fd027612c430b4005800200648a687e910221d1c3f5878f0fce082c0018011000a004c066929d00ae0c6404b4017a29a1fa43a3820b008e04c40d34013847a000400d863b0962217c009821106ca381c69f8287060e04e431a82a52542031c10a89b68027006400580030cae26345158b65047e0a44000801b16de004c4d583670e1e013413982ef002b081413140138f2e1c145e78677066e20d40d8834f0f3611dc8af85f500d900160008019229a1f9c0018005019a004c02b400586ea001400040138cba1c4c0094011800608bc32e80110e26015c009c319022500461178375000200648a687e7019a001631d84b1218228ac001800100321c1400d89af136a26cc2dc81b100c6270433d836705fa4f044dc40038e06005c01e80110376001400080190016004c01b820d27f21fa4408800306920d7c4e981ca8007000c008810f002e00f40dd8005000200640058013006e08349fc87e91022006c143826f03960d344e94011802e00f400280010032002c0098037041a4fe43f987ab000646141c4801115a20d34562899b0612293c561801b06921924183801519560cec1474011800a000400c800b002600dc10693f90fe61eac1c48307230a0d2415d8017007a006c008936f050e09bc492808306120d345774011800a000400c800b002600dc10693f90fe61eac1c491850692005c01e801b10060c1c4ed826f0c1e1b8400a801106760a3200bc005000200640058013006e08349fc87f30f56000c00b809f14260e2418381ff26de2802009c001002e004c25689708027246c38140038006001600084ab019a133423380050665000e00c85bb0522005c00580010036000c01b802b041a315c0aa93f906921f9c898800f0026497c14e4013806e08bc08a82570026300c5e540138692000401b820d052200ac00c85bb004a1d2c0dd400fa7f21f9c89887ef0fe616ec8e48b5f0e0a316c1079157130e037c196832f00260084019816b0cb20c443ca889c800700044ee80190b76005c000805b001e06ec04f8365028a000c103874a801f00642dd837700021c14005820b229a0ae410787eb0fce439c8e4806f0f1e44c429f9157130e160c117855f001e0254500400f8cae0d94443843b0da20c1c4c2800f0102298a00bc00109c2187c0668017003e016c00b800100321584013800109c2080400c800b27f21fa43a3819708ce06ec0e58133034d009e0008029064e0004270861f002e00642dd820100164fe43f6881521961f9c89887050572455c0288987238604b464b855f0a7e035200fc2910002080400c800b27f2065c01b802b02aa0cfc1a4802505ca230445e80270ad1005e00082010032002c27093f90fe61eac00d8017005a00dc13f91090f5a0e2400f803e802f005c016c00109c2065c2338019003605240178505005a061456885a51d8900be30f805b019900b6016819708ce052400082010032002c27093f90fd21f0c3a38505016e00bc4e08a2b034a05ec586402f803602dc2d2841908e23b12016c001005312b40a24017860e187c066800109c2006401b802d005200943858017069219ac8c2864905b100b600c8001021e1d0c8c2808b15a100a601b80010402006400584e127f21fcc3d5819708ce00a48c284ad043500a60cb8149006e0c1c0dd813305b245dc132802900a9007e00e834b039500660058001003e00dc00c8367005e012200cc001005a007c01b843b003100be02c835906ca01749128066800710ec001402d819a12c4029401d86c20072014c07f14e9007e02980790002007c2568086803f11240008043099e044401180cd0702000400d8003005634e4035801f221d008e2588000803f0d24011801d80fe0a1a007c5791102221457c40018002) (ReplayFast.packedGroup 4 0x83401e81bb00320d3433b805e800f03340018001000b12c40a24003800e00c400080190016004401b80050056000c066800f002a004c06885bb04161c142b084130bc2279c11782a9060e4a448b1401589ca284a009c7050b76034402884750e72198440c812c801f0064002800100060334258800f016e316c4cd400f800a004401580370032002c0008c57230a082c0078a128007001c0018011006e0064000801b004a00f407c8349035a4612003c005002200dc0008019000e4fec2b08ad0800f001c0098019002200dc1c487a7102a1ea439c80050056002c0008c570e0a0bac0284013800a004401580370016000434f8ad0800f00140088001041600640058307000e1b3c2dd84af15a2004c2d280f50a31004e2718000800f000c00280010032001c5098a2d12e205d4253820f144611249f74007800e0014008802b006e00041058019001647d43d487390026061c3f081751381004e00280110056000410580130031001e0028011005600041058019000e004e3a58ad0800f0014008802b0002082c00c800b001e138c0414003800a004401580010416000c00c8ac90b76001c3a58b2e800f000c4c68011006e000c00c8001004a00f41a48a21000e4612008c0110002004c1b389c1002a0584258814b0199004e00880010026)) (q (ReplayFast.packedGroup 2 0xc0dd80190002027c10081cb0cee0d3c02f40079236001a005c0030016000401b802b002206ec13f809f0012001a008c0370006002c000801b0062007404f81cb06960ca4887400f8006002c0008381067e09fc02a802b00fe0c1c53a82d88013000c004800f0395002600d8008801f000c000891b006e) (q (ReplayFast.packedGroup 1 0x42003c00500020c1c0018061056100160008307145e001a000c0030002002c003805b0009001e0018007000200441ac80450876001600280cc8023) (ReplayFast.packedGroup 0 0xd0006000400282b10006001c0dd8005005600dc004809f001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30648 : (runProg 6 (evenMask 217) (s30648,get4 s30648 0) p30648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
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
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h38 h44 h76 h82 h86 h88 h90 h100 h102 h104 h105 h108 h112 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u41 := (R u105 Z2083 105)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s30648 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,Z7634,(R u1 Z3 1)⟩,⟨(R u15 Z762 15),(R (R (R Z5059 u20 20) u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1935 38),Z6071,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2947 113),(R (R Z6910 u82 82) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u100 Z174 100),(R (R (R Z4197 u20 20) u26 26) u90 90),(R Z7801 u104 104),(R u100 Z174 100)⟩,⟨(R u86 Z1112 86),(R (R Z5254 u20 20) u112 112),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u105 Z2169 105),(R (R Z6222 u82 82) u116 116),(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨(R u127 Z3153 127),(R (R Z7092 u88 88) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z379,(R (R Z4734 u20 20) u76 76),Z379,Z379⟩,⟨Z1390,(R (R Z5525 u26 26) u90 90),Z1390,Z1390⟩,⟨(R (R Z2398 u102 102) u112 112),Z6446,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3270 63),(R (R Z7235 u82 82) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4920 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1606,Z5840,Z1606,Z1606⟩,⟨(R u49 Z2706 49),(R Z6647 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3546,(R Z7450 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3847,(R Z7664 u116 116),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5108 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2002,Z6110,Z2002,Z2002⟩,⟨Z2997,(R Z6975 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z227 65),Z4362,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1154,(R (R Z5294 u20 20) u112 112),Z1154,Z1154⟩,⟨(R u44 Z2245 44),Z6264,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3208,Z7126,Z3208,Z3208⟩⟩,⟨⟨(R u105 (R u65 Z441 65) 105),(R Z4778 u20 20),(R u105 (R u65 Z441 65) 105),(R u105 (R u65 Z441 65) 105)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5563 u26 26) u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2514 49),Z6536,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,(R (R Z7276 u82 82) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z690,(R Z4959 u76 76),Z690,Z690⟩,⟨Z1712,(R Z5870 u112 112),Z1712,Z1712⟩,⟨Z2764,(R Z6707 u116 116),Z2764,Z2764⟩,⟨Z3614,(R Z7497 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3982 u20 20),(R Z7698 u104 104),(R u65 Z66 65)⟩,⟨Z951,(R Z5179 u112 112),Z951,Z951⟩,⟨(R u38 Z2045 38),(R Z6142 u104 104),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z3037 63),(R Z7018 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z284,(R (R Z4419 u26 26) u90 90),Z284,Z284⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5312 u20 20),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u105 Z2327 105),Z6336,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3226,(R Z7157 u104 104),Z3226,Z3226⟩⟩,⟨⟨Z492,(R (R Z4824 u26 26) u90 90),Z492,Z492⟩,⟨Z1495,(R (R (R Z5581 u26 26) u90 90) u112 112),Z1495,Z1495⟩,⟨(R u49 Z2543 49),Z6567,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,(R Z7359 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z716,(R (R (R Z4978 u26 26) u76 76) u90 90),Z716,Z716⟩,⟨Z1808,Z5994,Z1808,Z1808⟩,⟨(R u127 Z2837 127),(R Z6794 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3668,(R Z7523 u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4078 u76 76),(R (R Z7751 u104 104) u116 116),(R u65 Z118 65)⟩,⟨Z1023,(R Z5221 u20 20),Z1023,Z1023⟩,⟨(R u105 (R Z2133 u97 97) 105),(R (R Z6178 u82 82) u88 88),(R u105 (R Z2133 u97 97) 105),(R u105 (R Z2133 u97 97) 105)⟩,⟨(R u44 Z3091 44),Z7058,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4634 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,Z5496,Z1341,Z1341⟩,⟨Z2361,(R Z6388 u88 88),Z2361,Z2361⟩,⟨(R u127 Z3253 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4892,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 Z1535 86),(R Z5748 u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2608 49),(R Z6603 u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3495,(R Z7401 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z744 79),(R Z5039 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1913,(R Z6034 u82 82),Z1913,Z1913⟩,⟨Z2883,Z6861,Z2883,Z2883⟩,⟨Z3739,(R (R Z7550 u88 88) u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3800,Z7644,(R u1 Z7 1)⟩,⟨(R u15 Z766 15),(R Z5068 u20 20),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1939 38),Z6087,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2956 113),Z6936,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4210 u20 20),(R Z7815 u116 116),(R u100 Z183 100)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5260 u20 20),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2179,(R Z6230 u82 82),Z2179,Z2179⟩,⟨(R u127 Z3164 127),Z7108,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4745 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1400,(R (R Z5529 u26 26) u90 90),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6466 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7249 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4925 u20 20) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1631,(R Z5847 u112 112),Z1631,Z1631⟩,⟨(R u113 Z2727 113),(R Z6690 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3559,(R Z7465 u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R (R Z7670 u104 104) u116 116),(R u1 Z37 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5112 u26 26) u90 90),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2024 u104 104),Z6118,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3008,Z6981,Z3008,Z3008⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4378 u26 26) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1171,(R (R Z5299 u20 20) u112 112),Z1171,Z1171⟩,⟨(R u44 Z2252 44),Z6280,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3212,Z7133,Z3212,Z3212⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),(R (R Z4799 u26 26) u90 90),(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨Z1452,(R (R (R Z5568 u26 26) u90 90) u112 112),Z1452,Z1452⟩,⟨(R u113 Z2526 113),(R Z6542 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3355,Z7299,Z3355,Z3355⟩⟩,⟨⟨Z695,(R Z4964 u76 76),Z695,Z695⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z5943 u116 116),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u86 Z2783 86),(R Z6734 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3618,(R Z7504 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4018,(R Z7714 u104 104),(R u1 Z89 1)⟩,⟨Z962,(R Z5188 u112 112),Z962,Z962⟩,⟨(R u105 Z2110 105),Z6156,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R u127 Z3051 127),(R Z7031 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4458,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1256 u26 26),(R (R Z5424 u26 26) u90 90),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u105 Z2340 105),(R Z6358 u88 88),(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨(R u63 Z3234 63),(R Z7170 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4853,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1500,(R (R Z5585 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u49 Z2547 49),Z6572,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3456,(R Z7363 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z720,(R Z5005 u76 76),Z720,Z720⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z6003 u104 104),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u127 Z2847 127),(R (R Z6803 u88 88) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3684,(R Z7529 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4114 u76 76),Z7764,(R u65 Z129 65)⟩,⟨(R Z1045 u22 22),(R (R (R Z5227 u20 20) u26 26) u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u44 Z2147 44),(R Z6194 u82 82),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3119 u116 116),Z7067,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z349,Z4662,Z349,Z349⟩,⟨Z1351,(R Z5505 u112 112),Z1351,Z1351⟩,⟨(R u38 Z2365 38),(R Z6398 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3257 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z567,Z4901,Z567,Z567⟩,⟨Z1542,Z5818,Z1542,Z1542⟩,⟨(R u113 Z2634 113),(R Z6619 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3501,Z7412,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z748 79),(R Z5044 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6042,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6868 u104 104),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,⟨Z3759,(R Z7563 u88 88),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,Z7650,(R u65 Z19 65)⟩,⟨(R u79 Z787 79),(R Z5072 u20 20),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1943 38),(R Z6092 u116 116),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2976,(R Z6951 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z200 1),(R Z4242 u20 20),(R Z7828 u104 104),(R u1 Z200 1)⟩,⟨Z1129,(R Z5265 u20 20),Z1129,Z1129⟩,⟨(R Z2188 u108 108),Z6244,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3177,(R Z7115 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4754 u26 26) u90 90),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5535 u26 26) u90 90),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6490,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3295 127),(R Z7255 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4932 u20 20) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1653 u88 88),(R Z5853 u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2738 113),Z6695,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3578,(R (R Z7471 u104 104) u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,Z7683,(R u1 Z41 1)⟩,⟨Z934,Z5126,Z934,Z934⟩,⟨Z2029,Z6131,Z2029,Z2029⟩,⟨(R Z3015 u90 90),Z6997,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z249,(R (R (R Z4406 u26 26) u90 90) u112 112),Z249,Z249⟩,⟨(R Z1180 u88 88),(R (R Z5303 u20 20) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2261 44),Z6290,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3217,Z7143,Z3217,Z3217⟩⟩,⟨⟨Z470,Z4811,Z470,Z470⟩,⟨Z1464,(R (R (R Z5573 u26 26) u90 90) u112 112),Z1464,Z1464⟩,⟨(R u113 Z2531 113),Z6555,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,(R (R Z7317 u88 88) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z706,(R (R (R Z4968 u26 26) u76 76) u90 90),Z706,Z706⟩,⟨(R Z1788 u36 36),Z5958,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u86 Z2797 86),Z6746,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3633,(R Z7510 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4034 u112 112),Z7729,(R u1 Z100 1)⟩,⟨Z967,(R Z5209 u20 20),Z967,Z967⟩,⟨(R u105 Z2116 105),Z6163,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨(R u127 Z3062 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4502,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1274,(R (R Z5430 u26 26) u90 90),Z1274,Z1274⟩,⟨Z2351,(R Z6366 u88 88),Z2351,Z2351⟩,⟨(R u63 Z3239 63),(R Z7178 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z512,Z4858,Z512,Z512⟩,⟨Z1516,Z5650,Z1516,Z1516⟩,⟨(R u49 Z2551 49),Z6586,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3463,(R Z7379 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z728 15),(R Z5010 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1871,(R Z6018 u116 116),Z1871,Z1871⟩,⟨Z2855,Z6819,Z2855,Z2855⟩,⟨Z3724,(R Z7535 u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z146,Z4142,(R Z7769 u104 104),Z146⟩,⟨(R u86 Z1052 86),(R (R (R (R Z5231 u20 20) u26 26) u90 90) u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u44 Z2151 44),(R Z6202 u82 82),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7075 u104 104),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z365,(R Z4694 u112 112),Z365,Z365⟩,⟨Z1366,(R (R Z5510 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2371,Z6415,Z2371,Z2371⟩,⟨(R u127 Z3261 127),(R (R Z7213 u82 82) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u44 Z580 44),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5825,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2658,Z6624,Z2658,Z2658⟩,⟨Z3521,Z7426,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z752 79),(R Z5049 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1927 38),Z6054,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2912,(R Z6887 u88 88),Z2912,Z2912⟩,⟨Z3763,(R Z7571 u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,Z7656,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5102 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1950 38),Z6099,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R Z2990 u26 26),(R Z6958 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4314 u26 26) u90 90),(R Z7832 u104 104),(R u1 Z213 1)⟩,⟨Z1141,(R (R Z5288 u20 20) u112 112),Z1141,Z1141⟩,⟨(R u105 Z2229 105),Z6256,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3196,Z7119,Z3196,Z3196⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4770 u20 20) u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1438,(R (R Z5539 u26 26) u90 90),Z1438,Z1438⟩,⟨Z2478,Z6518,Z2478,Z2478⟩,⟨Z3317,(R (R Z7269 u82 82) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z676,(R (R Z4936 u20 20) u76 76),Z676,Z676⟩,⟨(R Z1657 u88 88),Z5860,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2745 113),(R Z6702 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3595,Z7488,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,Z7689,(R u1 Z45 1)⟩,⟨(R Z941 u20 20),(R Z5168 u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2038,Z6136,Z2038,Z2038⟩,⟨(R u63 Z3024 63),(R Z7009 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4414 u26 26) u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1192,(R (R Z5308 u20 20) u112 112),Z1192,Z1192⟩,⟨Z2303,Z6310,Z2303,Z2303⟩,⟨Z3222,Z7151,Z3222,Z3222⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4815 u26 26) u90 90),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1471,(R (R (R Z5577 u26 26) u90 90) u112 112),Z1471,Z1471⟩,⟨(R u113 Z2538 113),(R Z6560 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3397,(R Z7346 u104 104),Z3397,Z3397⟩⟩,⟨⟨Z711,(R (R (R Z4974 u26 26) u76 76) u90 90),Z711,Z711⟩,⟨(R u100 Z1797 100),Z5968,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2814 63),(R (R Z6757 u82 82) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3642,(R (R Z7515 u88 88) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4062 u76 76),Z7744,(R u1 Z104 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5216 u20 20),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u105 Z2125 105),(R Z6170 u82 82),(R u105 Z2125 105),(R u105 Z2125 105)⟩,⟨Z3080,(R Z7051 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z331 79),Z4542,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1283 u90 90),Z5462,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u38 Z2357 38),(R (R Z6373 u88 88) u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3249 127),(R Z7194 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4881,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u86 Z1528 86),(R Z5739 u112 112),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6594,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3488,Z7393,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z735 15),(R Z5034 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1879 38),Z6026,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2875,Z6827,Z2875,Z2875⟩,⟨Z3732,(R (R Z7543 u88 88) u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4174 u112 112),(R Z7780 u104 104),(R (R Z165 u20 20) u36 36)⟩,⟨(R u86 Z1059 86),(R Z5236 u20 20),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2155,(R (R Z6207 u82 82) u104 104),Z2155,Z2155⟩,⟨(R u63 Z3137 63),(R Z7085 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z372,(R Z4718 u112 112),Z372,Z372⟩,⟨Z1375,(R (R Z5519 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2393,(R Z6424 u104 104),Z2393,Z2393⟩,⟨(R u63 Z3266 63),(R Z7228 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z618,(R Z4915 u76 76),Z618,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5833 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6640 u104 104),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3536,Z7440,Z3536,Z3536⟩⟩,⟨⟨Z758,(R Z5054 u76 76),Z758,Z758⟩,⟨(R u38 Z1931 38),Z6066,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2930 49),(R Z6898 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3769,Z7610,Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3795,(R Z7636 u104 104),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),(R Z5062 u20 20),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1936 38),Z6072,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 (R u105 Z2952 105) 113),(R (R Z6914 u82 82) u116 116),(R u113 (R u105 Z2952 105) 113),(R u113 (R u105 Z2952 105) 113)⟩⟩,⟨⟨(R u100 Z177 100),(R (R (R Z4198 u20 20) u26 26) u90 90),(R Z7802 u104 104),(R u100 Z177 100)⟩,⟨(R u86 Z1122 86),(R Z5255 u20 20),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u105 Z2170 105),(R (R Z6223 u82 82) u116 116),(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨(R u127 Z3154 127),(R Z7093 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z380,(R Z4736 u76 76),Z380,Z380⟩,⟨Z1392,(R (R Z5526 u26 26) u90 90),Z1392,Z1392⟩,⟨(R Z2399 u102 102),Z6454,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3271 63),(R Z7236 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4922 u20 20) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1617,Z5841,Z1617,Z1617⟩,⟨(R u49 Z2707 49),(R Z6648 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3547,Z7451,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3848,Z7665,(R (R u65 Z34 65) u97 97)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5109 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2015,Z6112,Z2015,Z2015⟩,⟨Z3002,Z6978,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4369 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1155,(R Z5295 u20 20),Z1155,Z1155⟩,⟨(R u44 Z2246 44),(R Z6266 u104 104),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3209,Z7127,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4780 u20 20) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1445 u76 76),(R (R Z5564 u26 26) u90 90),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2515 49),Z6538,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,(R (R Z7277 u82 82) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z691,(R Z4960 u76 76),Z691,Z691⟩,⟨(R Z1736 u36 36),(R Z5871 u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u38 Z2765 38),Z6711,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3615,(R Z7499 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3994 u26 26) u90 90),(R Z7705 u104 104),(R u65 Z68 65)⟩,⟨Z952,(R Z5183 u112 112),Z952,Z952⟩,⟨(R u38 Z2046 38),(R Z6143 u104 104),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3045 127),(R (R Z7019 u104 104) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4426,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R Z1208 u20 20) u22 22),(R (R Z5418 u26 26) u90 90),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R u105 Z2328 105),(R Z6338 u116 116),(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3227,(R Z7167 u116 116),Z3227,Z3227⟩⟩,⟨⟨Z503,(R (R Z4825 u26 26) u90 90),Z503,Z503⟩,⟨Z1496,(R (R (R Z5582 u26 26) u90 90) u112 112),Z1496,Z1496⟩,⟨(R u49 Z2544 49),Z6568,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3434,Z7360,Z3434,Z3434⟩⟩,⟨⟨Z717,(R Z4988 u76 76),Z717,Z717⟩,⟨(R Z1817 u97 97),Z5996,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 Z2840 127),(R Z6796 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3672,(R (R Z7524 u88 88) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4098 u76 76),(R Z7752 u104 104),(R u65 Z126 65)⟩,⟨Z1037,(R (R (R Z5222 u20 20) u26 26) u90 90),Z1037,Z1037⟩,⟨(R u105 (R Z2134 u97 97) 105),(R Z6182 u82 82),(R u105 (R Z2134 u97 97) 105),(R u105 (R Z2134 u97 97) 105)⟩,⟨Z3101,Z7060,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z343 79),Z4638,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1343,Z5497,Z1343,Z1343⟩,⟨(R u38 Z2362 38),(R (R Z6390 u88 88) u116 116),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3254 127),(R (R Z7204 u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4898 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1536,(R Z5749 u112 112),Z1536,Z1536⟩,⟨(R u49 Z2610 49),(R Z6604 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,(R Z7403 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z745 79),(R Z5040 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6035 u82 82),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨Z2884,(R Z6865 u104 104),Z2884,Z2884⟩,⟨Z3747,(R (R Z7551 u88 88) u104 104),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3810,(R Z7645 u104 104),(R u1 Z8 1)⟩,⟨(R u15 Z767 15),(R (R Z5069 u20 20) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1940 38),Z6088,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 (R u105 Z2958 105) 113),(R Z6947 u88 88),(R u113 (R u105 Z2958 105) 113),(R u113 (R u105 Z2958 105) 113)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4222 u20 20),(R Z7816 u116 116),(R u100 Z186 100)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5261 u20 20),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2180,(R Z6238 u88 88),Z2180,Z2180⟩,⟨(R u127 Z3165 127),Z7110,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4747 u76 76) u112 112),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1401,(R (R Z5530 u26 26) u90 90),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6482 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3291 127),(R (R Z7250 u82 82) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4926 u20 20) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1644,(R Z5848 u112 112),Z1644,Z1644⟩,⟨(R u113 Z2731 113),(R Z6691 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3560,Z7466,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R Z7671 u104 104),(R u1 Z38 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z5113 u26 26) u90 90),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2025 u104 104),Z6120,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3012,(R Z6985 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4393 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),(R Z5300 u20 20),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2254 44),(R Z6282 u116 116),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3214,Z7135,Z3214,Z3214⟩⟩,⟨⟨(R u105 (R u65 Z452 65) 105),Z4806,(R u105 (R u65 Z452 65) 105),(R u105 (R u65 Z452 65) 105)⟩,⟨Z1454,(R (R Z5569 u26 26) u90 90),Z1454,Z1454⟩,⟨(R u113 Z2527 113),(R Z6543 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,(R Z7309 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z702,(R Z4965 u76 76),Z702,Z702⟩,⟨Z1765,Z5947,Z1765,Z1765⟩,⟨(R u86 Z2788 86),Z6737,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3619,(R (R Z7505 u88 88) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4022,(R (R Z7715 u104 104) u116 116),(R u1 Z90 1)⟩,⟨Z964,Z5191,Z964,Z964⟩,⟨(R u105 Z2112 105),(R Z6158 u116 116),(R u105 Z2112 105),(R u105 Z2112 105)⟩,⟨(R u127 Z3056 127),Z7032,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z300,Z4470,Z300,Z300⟩,⟨(R Z1259 u26 26),(R (R (R Z5427 u26 26) u90 90) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2345,(R Z6361 u88 88),Z2345,Z2345⟩,⟨(R u63 Z3235 63),(R Z7171 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4855 u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1503,(R (R Z5586 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u49 Z2548 49),(R Z6574 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3458,Z7368,Z3458,Z3458⟩⟩,⟨⟨Z721,(R Z5006 u76 76),Z721,Z721⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6014,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u127 Z2849 127),(R Z6804 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3686,(R Z7530 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4122 u20 20),Z7765,(R u65 Z130 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z5228 u20 20) u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2148 44),(R Z6195 u82 82),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z3120 u108 108),(R Z7068 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z353,(R Z4678 u112 112),Z353,Z353⟩,⟨Z1355,Z5506,Z1355,Z1355⟩,⟨(R u38 Z2366 38),(R Z6399 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3258 127),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z573,Z4902,Z573,Z573⟩,⟨(R u86 Z1546 86),(R Z5819 u112 112),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2635 113),(R Z6620 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3505,Z7415,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z749 79),(R Z5045 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1923 u97 97),(R Z6046 u88 88),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6878 u116 116),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3760,(R (R Z7564 u88 88) u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,Z7651,(R u65 Z20 65)⟩,⟨(R u79 Z792 79),(R (R Z5088 u26 26) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1944 38),Z6094,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2986,(R (R Z6952 u88 88) u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z201 1),(R Z4246 u20 20),(R Z7829 u104 104),(R u1 Z201 1)⟩,⟨Z1130,(R Z5266 u20 20),Z1130,Z1130⟩,⟨Z2189,Z6246,Z2189,Z2189⟩,⟨Z3188,Z7116,Z3188,Z3188⟩⟩,⟨⟨Z406,(R Z4764 u112 112),Z406,Z406⟩,⟨Z1425,(R (R Z5536 u26 26) u90 90),Z1425,Z1425⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6494,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7256 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4933 u20 20) u76 76) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1654 u88 88),(R Z5857 u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2739 113),Z6696,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3579,(R Z7472 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,Z7684,(R u1 Z42 1)⟩,⟨Z935,Z5131,Z935,Z935⟩,⟨(R u38 Z2032 38),Z6132,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R Z3016 u90 90),(R Z6998 u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u38 Z256 38),(R (R (R Z4407 u26 26) u90 90) u112 112),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1181,(R Z5305 u20 20),Z1181,Z1181⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6292,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3218,Z7144,Z3218,Z3218⟩⟩,⟨⟨Z472,Z4812,Z472,Z472⟩,⟨Z1465,(R (R Z5574 u26 26) u90 90),Z1465,Z1465⟩,⟨(R u113 Z2533 113),Z6556,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3392,(R Z7318 u88 88),Z3392,Z3392⟩⟩,⟨⟨Z707,(R (R (R Z4971 u26 26) u76 76) u90 90),Z707,Z707⟩,⟨(R Z1789 u36 36),Z5959,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2800 u102 102),Z6747,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3637,(R Z7511 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4038,(R Z7730 u116 116),(R u1 Z101 1)⟩,⟨Z969,(R Z5210 u20 20),Z969,Z969⟩,⟨(R u105 Z2119 105),Z6164,(R u105 Z2119 105),(R u105 Z2119 105)⟩,⟨(R u127 Z3063 127),(R Z7042 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4522,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1277,Z5457,Z1277,Z1277⟩,⟨Z2352,(R Z6368 u88 88),Z2352,Z2352⟩,⟨(R u63 Z3241 63),(R (R Z7181 u82 82) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4876,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5692,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2572 113),Z6587,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3464,(R (R Z7380 u104 104) u116 116),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z730 15),(R Z5011 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1873 38),(R Z6019 u116 116),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2859,Z6821,Z2859,Z2859⟩,⟨Z3725,(R Z7537 u88 88),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z152,Z4146,Z7774,Z152⟩,⟨(R u86 Z1053 86),(R (R (R Z5232 u20 20) u26 26) u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u44 Z2152 44),(R Z6203 u82 82),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3124,Z7080,Z3124,Z3124⟩⟩,⟨⟨Z366,Z4698,Z366,Z366⟩,⟨Z1369,(R (R Z5514 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2380,Z6416,Z2380,Z2380⟩,⟨(R u127 Z3263 127),(R (R Z7214 u82 82) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4910 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5828 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2668 u36 36),Z6627,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3522,(R Z7427 u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z754 79),(R Z5050 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1928 38),Z6058,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2914 49),Z6889,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3764,Z7584,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,Z7658,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5103 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,(R Z6104 u82 82),Z1977,Z1977⟩,⟨(R Z2991 u26 26),(R Z6964 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4315 u26 26) u90 90),(R Z7849 u116 116),(R u65 Z221 65)⟩,⟨Z1142,(R Z5289 u20 20),Z1142,Z1142⟩,⟨(R u105 Z2230 105),Z6258,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨Z3198,Z7120,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z434 65),(R Z4773 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5540 u26 26) u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2509 49),(R Z6522 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,(R Z7270 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z683,(R (R (R Z4952 u26 26) u76 76) u90 90),Z683,Z683⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5864 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2750,(R Z6703 u116 116),Z2750,Z2750⟩,⟨Z3596,(R Z7490 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R Z7690 u104 104),(R u65 Z62 65)⟩,⟨Z948,Z5169,Z948,Z948⟩,⟨Z2039,Z6138,Z2039,Z2039⟩,⟨(R u63 Z3025 63),Z7012,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z275,(R (R Z4415 u26 26) u90 90),Z275,Z275⟩,⟨Z1202,(R (R Z5309 u20 20) u112 112),Z1202,Z1202⟩,⟨Z2304,Z6314,Z2304,Z2304⟩,⟨Z3223,(R Z7154 u104 104),Z3223,Z3223⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4819 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1478,(R (R Z5578 u26 26) u90 90),Z1478,Z1478⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6562,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3399,Z7354,Z3399,Z3399⟩⟩,⟨⟨Z712,(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),Z712,Z712⟩,⟨(R u100 Z1798 100),Z5978,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z2815 63),(R Z6762 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3647,(R Z7518 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4065 u26 26) u76 76) u90 90),(R Z7745 u116 116),(R u65 Z115 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z5218 u20 20) u112 112),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u105 Z2128 105),(R Z6172 u82 82),(R u105 Z2128 105),(R u105 Z2128 105)⟩,⟨(R u44 Z3085 44),(R Z7052 u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z334 79),Z4546,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1285 u90 90),Z5463,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2358,(R (R Z6374 u88 88) u104 104),Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R (R Z7195 u82 82) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4886,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1529,Z5740,Z1529,Z1529⟩,⟨Z2594,Z6595,Z2594,Z2594⟩,⟨Z3489,(R Z7395 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z741 15),(R Z5035 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1897,Z6030,Z1897,Z1897⟩,⟨Z2877,(R Z6841 u104 104),Z2877,Z2877⟩,⟨Z3733,(R Z7544 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4178,(R Z7794 u116 116),(R (R Z166 u20 20) u36 36)⟩,⟨Z1075,(R Z5245 u20 20),Z1075,Z1075⟩,⟨Z2156,(R Z6218 u82 82),Z2156,Z2156⟩,⟨(R u63 Z3140 63),(R Z7087 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z375,Z4722,Z375,Z375⟩,⟨Z1376,(R (R Z5520 u26 26) u90 90),Z1376,Z1376⟩,⟨(R (R Z2395 u102 102) u112 112),Z6436,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3267 63),(R Z7230 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4916 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5835,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z6642 u104 104) u116 116),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3539,Z7443,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z759 15),(R Z5055 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1932 38),Z6067,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2940 113),Z6900,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3773,(R Z7614 u104 104),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3797,(R Z7640 u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z764 15),(R Z5066 u20 20),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1937 38),(R Z6075 u104 104),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2953 113),(R Z6915 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z179,(R (R (R Z4199 u20 20) u26 26) u90 90),(R Z7812 u116 116),Z179⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5256 u20 20),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u105 Z2171 105),(R Z6226 u82 82),(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨(R u127 Z3162 127),(R Z7094 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z390,(R (R (R Z4737 u26 26) u76 76) u90 90),Z390,Z390⟩,⟨Z1393,(R (R Z5527 u26 26) u90 90),Z1393,Z1393⟩,⟨(R (R Z2400 u102 102) u112 112),Z6458,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3272 63),(R (R Z7241 u82 82) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R (R Z4923 u20 20) u26 26) u76 76) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1629,(R Z5843 u112 112),Z1629,Z1629⟩,⟨(R u49 Z2713 49),(R Z6651 u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3553,Z7453,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z35,Z3849,Z7666,Z35⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z5110 u26 26) u90 90),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2016,(R Z6114 u88 88),Z2016,Z2016⟩,⟨Z3003,(R Z6979 u116 116),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4371 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1167,(R Z5296 u20 20),Z1167,Z1167⟩,⟨(R u44 Z2248 44),(R Z6268 u104 104),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3210,Z7129,Z3210,Z3210⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),(R Z4781 u20 20),(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5566 u26 26) u90 90),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2524 49),Z6539,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R Z7288 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z693,(R (R Z4962 u76 76) u112 112),Z693,Z693⟩,⟨(R u100 Z1752 100),Z5915,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u38 Z2767 38),(R Z6724 u104 104),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3616,(R Z7501 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4002,Z7708,(R u65 Z70 65)⟩,⟨Z960,Z5186,Z960,Z960⟩,⟨Z2050,(R Z6144 u104 104),Z2050,Z2050⟩,⟨(R u127 Z3049 127),(R Z7020 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4438,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1235,(R (R Z5419 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u105 Z2338 105),(R Z6350 u88 88),(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3228,Z7168,Z3228,Z3228⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4835,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1497,(R (R (R Z5583 u26 26) u90 90) u112 112),Z1497,Z1497⟩,⟨(R u49 Z2545 49),Z6570,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3451,Z7361,Z3451,Z3451⟩⟩,⟨⟨Z718,(R Z4989 u76 76),Z718,Z718⟩,⟨(R u100 Z1848 100),Z5998,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2841 127),(R (R Z6799 u88 88) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3680,(R Z7527 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4106 u76 76) u112 112),(R Z7753 u104 104),(R u65 Z127 65)⟩,⟨Z1038,(R (R (R Z5223 u20 20) u26 26) u90 90),Z1038,Z1038⟩,⟨(R u105 (R Z2135 u97 97) 105),(R Z6186 u82 82),(R u105 (R Z2135 u97 97) 105),(R u105 (R Z2135 u97 97) 105)⟩,⟨Z3110,(R Z7061 u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z344 79),Z4646,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1349,(R Z5503 u112 112),Z1349,Z1349⟩,⟨(R u38 Z2363 38),(R Z6394 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3255 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4899 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u86 Z1540 86),Z5750,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2632 113),Z6616,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,(R (R Z7404 u88 88) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z746 79),(R Z5041 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6038,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z2885,(R (R Z6866 u104 104) u116 116),Z2885,Z2885⟩,⟨Z3756,(R (R Z7561 u88 88) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3813,Z7648,(R u1 Z9 1)⟩,⟨(R u15 Z768 15),(R Z5070 u20 20),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1941 38),(R Z6090 u116 116),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2965,(R Z6948 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z188 u76 76),(R Z4230 u20 20),Z7817,(R Z188 u76 76)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5262 u20 20),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2181,(R Z6240 u88 88),Z2181,Z2181⟩,⟨(R u127 Z3166 127),(R Z7111 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4748 u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1404,(R (R Z5531 u26 26) u90 90),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6483 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3292 127),(R Z7253 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4930 u20 20) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1645,(R Z5849 u112 112),Z1645,Z1645⟩,⟨(R u113 Z2732 113),(R Z6692 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3572,Z7467,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R Z7672 u104 104),(R u1 Z39 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5114 u26 26) u90 90),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2027 u104 104),Z6126,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3013 u90 90),Z6993,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z244,(R (R Z4395 u26 26) u90 90),Z244,Z244⟩,⟨(R Z1177 u88 88),(R Z5301 u20 20),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2255 44),(R Z6283 u116 116),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3215,Z7136,Z3215,Z3215⟩⟩,⟨⟨Z459,Z4807,Z459,Z459⟩,⟨Z1455,(R (R Z5570 u26 26) u90 90),Z1455,Z1455⟩,⟨(R u113 Z2529 113),(R Z6544 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,(R (R Z7313 u88 88) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z703,(R (R (R Z4966 u26 26) u76 76) u90 90),Z703,Z703⟩,⟨(R Z1786 u36 36),Z5954,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u86 Z2792 86),Z6738,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3620,(R Z7508 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4026,(R Z7716 u104 104),(R u1 Z91 1)⟩,⟨Z965,Z5192,Z965,Z965⟩,⟨(R u105 Z2113 105),(R Z6159 u116 116),(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨(R u127 Z3057 127),(R Z7034 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4482,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1260 u26 26),(R (R Z5428 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2348,(R Z6362 u88 88),Z2348,Z2348⟩,⟨(R u63 Z3237 63),Z7172,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4856,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1504,Z5605,Z1504,Z1504⟩,⟨(R u49 Z2549 49),(R Z6575 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,(R Z7370 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z722,(R (R Z5008 u76 76) u112 112),Z722,Z722⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z6015,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2850 127),(R Z6805 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3688,(R Z7531 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4134 u26 26) u90 90),(R Z7766 u116 116),Z139⟩,⟨(R Z1048 u22 22),(R (R (R Z5229 u20 20) u26 26) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2149 44),(R Z6198 u82 82),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R (R Z3121 u108 108) u116 116),Z7072,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z356,Z4682,Z356,Z356⟩,⟨Z1356,Z5507,Z1356,Z1356⟩,⟨Z2367,Z6410,Z2367,Z2367⟩,⟨(R u127 Z3259 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4904 u20 20) u76 76),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1549 u90 90),Z5820,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2636 113),Z6622,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3517,Z7421,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z750 79),(R Z5046 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1925 38),Z6050,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6879,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,⟨Z3761,(R (R Z7565 u88 88) u116 116),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,Z7652,(R u65 Z21 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z5098 u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u38 Z1946 38),Z6095,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R Z2988 u26 26),(R Z6955 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4250 u20 20),(R (R Z7830 u104 104) u116 116),(R u1 Z206 1)⟩,⟨Z1135,(R Z5267 u20 20),Z1135,Z1135⟩,⟨(R u44 Z2197 44),Z6248,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3194,Z7117,Z3194,Z3194⟩⟩,⟨⟨(R u1 Z408 1),Z4765,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1427,(R (R Z5537 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6498,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3299 127),(R (R Z7265 u82 82) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z669,(R (R Z4934 u20 20) u76 76),Z669,Z669⟩,⟨Z1655,(R Z5858 u112 112),Z1655,Z1655⟩,⟨(R u113 Z2743 113),Z6699,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3581,Z7484,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,(R Z7685 u116 116),(R u1 Z43 1)⟩,⟨(R Z939 u20 20),(R Z5144 u112 112),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u38 Z2033 38),Z6134,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z3017 u90 90),Z6999,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z258,(R (R Z4410 u26 26) u90 90),Z258,Z258⟩,⟨Z1190,(R Z5306 u20 20),Z1190,Z1190⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6294 u88 88),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3220,(R Z7149 u116 116),Z3220,Z3220⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4813 u26 26) u90 90),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1468,(R (R Z5575 u26 26) u90 90),Z1468,Z1468⟩,⟨(R u113 Z2534 113),(R Z6558 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3393,Z7321,Z3393,Z3393⟩⟩,⟨⟨Z708,(R (R (R Z4972 u26 26) u76 76) u90 90),Z708,Z708⟩,⟨Z1791,(R Z5962 u82 82),Z1791,Z1791⟩,⟨Z2806,(R (R Z6750 u82 82) u88 88),Z2806,Z2806⟩,⟨Z3639,(R Z7512 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4046,(R Z7731 u116 116),(R u1 Z102 1)⟩,⟨Z1004,(R Z5211 u20 20),Z1004,Z1004⟩,⟨(R u105 Z2121 105),Z6166,(R u105 Z2121 105),(R u105 Z2121 105)⟩,⟨Z3068,(R Z7045 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z320 15),Z4530,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1280,Z5458,Z1280,Z1280⟩,⟨(R u38 Z2353 38),(R Z6370 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3247 63),(R (R Z7188 u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4879 u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5729,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2573 113),Z6588,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3465,(R Z7381 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5032 u76 76) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1874 38),Z6022,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2871,(R Z6822 u104 104),Z2871,Z2871⟩,⟨Z3726,(R (R Z7539 u88 88) u104 104),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4158,(R Z7778 u104 104),(R Z163 u36 36)⟩,⟨(R u86 Z1057 86),(R (R (R Z5233 u20 20) u26 26) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2153,(R Z6204 u82 82),Z2153,Z2153⟩,⟨(R u63 Z3127 63),(R Z7083 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z367,(R Z4710 u112 112),Z367,Z367⟩,⟨Z1370,(R (R (R Z5517 u26 26) u90 90) u112 112),Z1370,Z1370⟩,⟨Z2381,Z6418,Z2381,Z2381⟩,⟨Z3264,(R (R Z7220 u82 82) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u44 Z585 44),(R Z4913 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5830,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2669 u20 20),(R Z6638 u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3524,Z7434,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5051 u76 76) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1929 38),Z6062,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2921 49),Z6891,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3765,(R Z7590 u104 104),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3842,(R Z7660 u104 104),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5104 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1978,Z6106,Z1978,Z1978⟩,⟨Z2992,Z6972,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z225 65),Z4327,Z7851,(R u65 Z225 65)⟩,⟨Z1151,(R Z5290 u20 20),Z1151,Z1151⟩,⟨(R Z2240 u108 108),Z6260,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3200,(R Z7121 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z437 65),(R Z4776 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1442 u90 90),(R (R Z5541 u26 26) u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2510 49),Z6534,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,(R (R Z7274 u82 82) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z688,(R Z4955 u76 76),Z688,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5865 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2753,(R Z6704 u116 116),Z2753,Z2753⟩,⟨Z3602,(R Z7491 u88 88),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,Z7693,(R u65 Z63 65)⟩,⟨Z949,(R Z5174 u112 112),Z949,Z949⟩,⟨Z2040,Z6139,Z2040,Z2040⟩,⟨(R u63 Z3031 63),(R Z7013 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4417 u26 26) u90 90),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5310 u20 20),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2319,Z6318,Z2319,Z2319⟩,⟨Z3224,(R (R Z7155 u104 104) u116 116),Z3224,Z3224⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4822 u26 26) u90 90) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1482,(R (R Z5579 u26 26) u90 90),Z1482,Z1482⟩,⟨Z2541,Z6563,Z2541,Z2541⟩,⟨Z3417,(R Z7355 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z714,(R (R (R Z4976 u26 26) u76 76) u90 90),Z714,Z714⟩,⟨(R u100 Z1799 100),Z5982,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2826 63),Z6785,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3649,(R (R Z7519 u88 88) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4066 u26 26) u76 76) u90 90),Z7746,(R u65 Z116 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5219 u20 20),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u105 (R Z2130 u97 97) 105),(R Z6174 u82 82),(R u105 (R Z2130 u97 97) 105),(R u105 (R Z2130 u97 97) 105)⟩,⟨Z3086,(R Z7054 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z335 79),Z4550,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1286 u90 90),Z5491,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u38 Z2359 38),(R Z6386 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3251 127),(R Z7200 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4890 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1530,Z5741,Z1530,Z1530⟩,⟨(R u49 Z2597 49),Z6598,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3491,Z7397,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z742 79),(R Z5036 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1911,Z6031,Z1911,Z1911⟩,⟨Z2878,(R Z6856 u104 104),Z2878,Z2878⟩,⟨Z3735,(R (R Z7548 u88 88) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4186,(R Z7799 u104 104),(R (R Z167 u20 20) u36 36)⟩,⟨(R u86 Z1110 86),(R Z5246 u20 20),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u105 Z2167 105),(R Z6219 u82 82),(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R u127 Z3151 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z377,Z4726,Z377,Z377⟩,⟨Z1388,(R (R Z5521 u26 26) u90 90),Z1388,Z1388⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6438 u116 116),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3268 63),(R (R Z7231 u82 82) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4917 u76 76) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5838,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z6643 u104 104) u116 116),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3542,Z7445,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z760 15),(R Z5056 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1933 38),Z6068,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2943 113),(R Z6905 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3774,(R (R Z7615 u104 104) u116 116),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3799,Z7642,(R u1 Z6 1)⟩,⟨(R u15 Z765 15),(R Z5067 u20 20),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1938 38),Z6086,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 (R u105 Z2955 105) 113),Z6922,(R u113 (R u105 Z2955 105) 113),(R u113 (R u105 Z2955 105) 113)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4206 u20 20),Z7813,(R u100 Z180 100)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5257 u20 20),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u105 Z2172 105),(R Z6227 u82 82),(R u105 Z2172 105),(R u105 Z2172 105)⟩,⟨(R u127 Z3163 127),Z7107,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4740 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1394,(R (R (R Z5528 u26 26) u90 90) u112 112),Z1394,Z1394⟩,⟨Z2401,Z6460,Z2401,Z2401⟩,⟨(R u63 Z3273 63),(R Z7244 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4924 u20 20) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1630,Z5844,Z1630,Z1630⟩,⟨(R u49 Z2719 49),(R Z6652 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3555,(R Z7461 u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R Z7669 u104 104),(R u1 Z36 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z5111 u26 26) u90 90) u112 112),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2019,(R Z6116 u88 88),Z2019,Z2019⟩,⟨Z3005,Z6980,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4374 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1168,(R Z5297 u20 20),Z1168,Z1168⟩,⟨(R u44 Z2249 44),Z6278,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3211,(R Z7130 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z449 65),(R Z4782 u20 20),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,(R (R Z5567 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u113 Z2525 113),Z6540,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,(R (R Z7290 u82 82) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z694,(R Z4963 u76 76),Z694,Z694⟩,⟨(R u100 Z1753 100),Z5938,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2775 u22 22),Z6727,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3617,(R Z7502 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,Z4006,(R Z7709 u116 116),Z88⟩,⟨Z961,(R Z5187 u112 112),Z961,Z961⟩,⟨(R Z2055 u36 36),Z6154,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z3050 127),(R Z7021 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4454 u112 112),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1248,(R (R Z5420 u26 26) u90 90),Z1248,Z1248⟩,⟨(R u105 Z2339 105),(R Z6354 u88 88),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3229,Z7169,Z3229,Z3229⟩⟩,⟨⟨(R Z507 u76 76),Z4852,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1499,(R (R Z5584 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u49 Z2546 49),Z6571,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3452,Z7362,Z3452,Z3452⟩⟩,⟨⟨Z719,(R Z5004 u76 76),Z719,Z719⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z6000,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2846 127),(R Z6802 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3682,(R (R Z7528 u88 88) u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4110 u76 76),(R Z7763 u116 116),(R u65 Z128 65)⟩,⟨(R Z1044 u22 22),(R (R (R Z5224 u20 20) u26 26) u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2136,(R Z6190 u82 82),Z2136,Z2136⟩,⟨(R (R Z3118 u108 108) u116 116),Z7066,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4658 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1350,(R Z5504 u112 112),Z1350,Z1350⟩,⟨Z2364,(R Z6395 u88 88),Z2364,Z2364⟩,⟨(R u127 Z3256 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4900 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u86 Z1541 86),Z5751,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2633 113),(R Z6618 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3500,(R Z7409 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5043 u76 76) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6040,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6867 u104 104),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3758,(R Z7562 u88 88),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3817,(R Z7649 u116 116),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),(R Z5071 u20 20),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1942 38),(R Z6091 u116 116),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2968,(R Z6949 u88 88),Z2968,Z2968⟩⟩,⟨⟨Z194,(R (R Z4238 u20 20) u112 112),(R (R Z7827 u104 104) u116 116),Z194⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R Z5264 u20 20) u112 112),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2182,Z6242,Z2182,Z2182⟩,⟨Z3175,Z7114,Z3175,Z3175⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4749 u76 76),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1413,(R (R Z5534 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6486,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3294 127),(R (R Z7254 u82 82) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4931 u20 20) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1648,Z5850,Z1648,Z1648⟩,⟨(R u113 Z2733 113),Z6694,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3575,(R Z7470 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R Z7682 u116 116),(R u1 Z40 1)⟩,⟨Z917,Z5116,Z917,Z917⟩,⟨(R Z2028 u104 104),Z6130,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3014 u90 90),(R Z6994 u104 104),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z247,(R (R Z4402 u26 26) u90 90),Z247,Z247⟩,⟨(R Z1179 u88 88),(R Z5302 u20 20),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2258 44),Z6286,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3216,Z7137,Z3216,Z3216⟩⟩,⟨⟨Z460,(R Z4809 u112 112),Z460,Z460⟩,⟨Z1456,(R (R Z5571 u26 26) u90 90),Z1456,Z1456⟩,⟨(R u113 Z2530 113),Z6554,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3376,(R Z7316 u88 88),Z3376,Z3376⟩⟩,⟨⟨Z705,(R (R (R Z4967 u26 26) u76 76) u90 90),Z705,Z705⟩,⟨(R Z1787 u36 36),Z5955,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u86 Z2794 86),(R Z6741 u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3632,(R (R Z7509 u88 88) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4030,(R Z7717 u104 104),(R u1 Z92 1)⟩,⟨Z966,(R (R (R Z5208 u20 20) u26 26) u90 90),Z966,Z966⟩,⟨(R u105 Z2115 105),Z6162,(R u105 Z2115 105),(R u105 Z2115 105)⟩,⟨(R u127 Z3061 127),(R Z7035 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4498 u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1273,(R (R Z5429 u26 26) u90 90),Z1273,Z1273⟩,⟨(R u38 Z2350 38),(R Z6363 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3238 63),(R (R Z7174 u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4857,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1510,Z5629,Z1510,Z1510⟩,⟨(R u49 Z2550 49),(R Z6576 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3462,Z7375,Z3462,Z3462⟩⟩,⟨⟨Z723,(R Z5009 u76 76),Z723,Z723⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z6016,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2852 127),Z6818,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3691,(R (R Z7532 u88 88) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z141,Z4138,Z7768,Z141⟩,⟨(R u86 Z1051 86),(R (R (R Z5230 u20 20) u26 26) u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u44 Z2150 44),(R Z6200 u82 82),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z3122 u108 108) u116 116),Z7074,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z359,Z4686,Z359,Z359⟩,⟨Z1364,(R (R Z5509 u26 26) u90 90),Z1364,Z1364⟩,⟨(R u38 Z2368 38),Z6414,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3260 127),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z576,(R Z4906 u76 76),Z576,Z576⟩,⟨Z1553,(R Z5824 u112 112),Z1553,Z1553⟩,⟨(R Z2645 u116 116),Z6623,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3519,Z7423,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5047 u76 76) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1926 38),Z6051,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6881 u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,⟨Z3762,(R Z7566 u88 88),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R Z7653 u104 104),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5101,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1948 38),Z6098,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2989 u26 26),(R Z6957 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4313 u26 26) u90 90),(R (R Z7831 u104 104) u116 116),(R u1 Z211 1)⟩,⟨Z1136,(R Z5285 u20 20),Z1136,Z1136⟩,⟨(R Z2215 u41 41),Z6254,(R Z2215 u41 41),(R Z2215 u41 41)⟩,⟨Z3195,Z7118,Z3195,Z3195⟩⟩,⟨⟨(R u1 Z414 1),(R Z4769 u20 20),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1429,(R (R (R Z5538 u26 26) u90 90) u112 112),Z1429,Z1429⟩,⟨(R u44 Z2465 44),(R Z6507 u104 104),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R Z3316 u112 112),(R Z7268 u82 82),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z671,(R (R Z4935 u20 20) u76 76),Z671,Z671⟩,⟨(R Z1656 u88 88),(R Z5859 u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2744 113),Z6700,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3589,(R Z7486 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,Z7687,(R u1 Z44 1)⟩,⟨(R Z940 u20 20),Z5147,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u38 Z2034 38),Z6135,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3018,(R Z7002 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4413 u26 26) u90 90),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1191,(R (R Z5307 u20 20) u112 112),Z1191,Z1191⟩,⟨Z2295,Z6302,Z2295,Z2295⟩,⟨Z3221,Z7150,Z3221,Z3221⟩⟩,⟨⟨Z481,(R (R Z4814 u26 26) u90 90),Z481,Z481⟩,⟨Z1470,(R (R Z5576 u26 26) u90 90),Z1470,Z1470⟩,⟨(R u113 Z2536 113),(R Z6559 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3395,Z7332,Z3395,Z3395⟩⟩,⟨⟨Z710,(R (R (R Z4973 u26 26) u76 76) u90 90),Z710,Z710⟩,⟨(R u100 Z1796 100),Z5966,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2811 63),(R Z6756 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3641,(R Z7514 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4054 u20 20) u76 76),(R Z7741 u104 104),(R u1 Z103 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5215 u20 20),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u105 Z2122 105),Z6168,(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨Z3071,(R (R Z7046 u82 82) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z328 79),(R Z4538 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1282 u90 90),(R Z5460 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u38 Z2356 38),(R Z6372 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3248 127),(R Z7192 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4880,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5735,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2575 113),(R Z6590 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3467,(R Z7382 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z734 15),(R Z5033 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1875 38),Z6023,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2872,Z6825,Z2872,Z2872⟩,⟨Z3729,(R Z7542 u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4170,(R (R Z7779 u104 104) u116 116),(R (R Z164 u20 20) u36 36)⟩,⟨(R u86 Z1058 86),(R (R (R Z5234 u20 20) u26 26) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2154,(R (R Z6206 u82 82) u104 104),Z2154,Z2154⟩,⟨(R u63 Z3128 63),(R Z7084 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z369,(R Z4714 u112 112),Z369,Z369⟩,⟨Z1371,(R (R Z5518 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2384,(R Z6423 u104 104),Z2384,Z2384⟩,⟨(R u63 Z3265 63),(R Z7227 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z586,(R Z4914 u76 76),Z586,Z586⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5832 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6639 u104 104),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3525,(R Z7437 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5052 u76 76) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1930 38),Z6063,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2927 49),(R Z6894 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3767,(R Z7609 u116 116),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3843,Z7663,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5107 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2001,Z6108,Z2001,Z2001⟩,⟨Z2994,Z6974,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z226 65),Z4358,(R Z7852 u116 116),(R u65 Z226 65)⟩,⟨Z1153,(R Z5292 u20 20),Z1153,Z1153⟩,⟨(R u44 Z2243 44),Z6262,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3201,Z7124,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z440 65),(R Z4777 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5562 u26 26) u90 90) u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2511 49),Z6535,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3323,(R (R (R Z7275 u82 82) u104 104) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z689,(R Z4958 u76 76),Z689,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5869 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2756 38),(R Z6706 u116 116),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3613,(R (R Z7494 u88 88) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3978,Z7696,(R u65 Z65 65)⟩,⟨Z950,Z5177,Z950,Z950⟩,⟨(R u38 Z2044 38),Z6140,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z3036 63),Z7014,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4418 u26 26) u90 90),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z5311 u20 20),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u105 Z2326 105),(R Z6323 u104 104),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3225,(R Z7156 u104 104),Z3225,Z3225⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4823 u26 26) u90 90),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1494,(R (R Z5580 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u49 Z2542 49),Z6566,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,Z7358,Z3418,Z3418⟩⟩,⟨⟨Z715,(R (R (R Z4977 u26 26) u76 76) u90 90),Z715,Z715⟩,⟨(R u100 Z1800 100),Z5990,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2834 127),Z6791,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3661,(R Z7520 u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4067 u26 26) u76 76) u90 90),(R Z7750 u104 104),(R u65 Z117 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z5220 u20 20),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u105 (R Z2131 u97 97) 105),(R (R Z6177 u82 82) u88 88),(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨(R u44 Z3087 44),Z7057,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z340 79),Z4630,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1287,(R Z5495 u112 112),Z1287,Z1287⟩,⟨Z2360,(R Z6387 u88 88),Z2360,Z2360⟩,⟨(R u127 Z3252 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4891,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1534 86),(R Z5747 u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2598 49),Z6600,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3493,(R Z7400 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5038 u76 76) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1912,Z6032,Z1912,Z1912⟩,⟨Z2882,(R Z6860 u116 116),Z2882,Z2882⟩,⟨Z3738,(R (R (R Z7549 u88 88) u104 104) u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z173,(R Z4194 u20 20),(R (R Z7800 u104 104) u116 116),Z173⟩,⟨(R u86 Z1111 86),(R Z5247 u20 20),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u105 Z2168 105),(R Z6220 u82 82),(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨(R u127 Z3152 127),(R Z7091 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z378,(R Z4733 u76 76),Z378,Z378⟩,⟨Z1389,(R (R Z5524 u26 26) u90 90),Z1389,Z1389⟩,⟨(R Z2397 u112 112),Z6442,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3269 63),(R Z7234 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4919 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5839 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,(R (R Z6644 u104 104) u116 116),Z2700,Z2700⟩,⟨Z3543,(R Z7446 u104 104),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z761 15),(R Z5058 u20 20),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1934 38),Z6070,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 (R u105 Z2946 105) 113),(R Z6907 u82 82),(R u113 (R u105 Z2946 105) 113),(R u113 (R u105 Z2946 105) 113)⟩,⟨Z3793,Z7628,Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30648 ok30648)
