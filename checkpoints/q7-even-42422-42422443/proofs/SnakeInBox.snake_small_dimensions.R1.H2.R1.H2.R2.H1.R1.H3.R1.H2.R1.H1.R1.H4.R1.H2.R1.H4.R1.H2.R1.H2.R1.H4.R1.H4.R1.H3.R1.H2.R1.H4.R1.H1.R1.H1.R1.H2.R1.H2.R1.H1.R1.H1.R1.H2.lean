import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s33885 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 7305739408983605051434) (lf 57349)) (node (lf 1319067) (lf 113259361976336) (lf 1319067) (lf 1319067)) (node (lf 59929625501773) (lf 9150666037728258162766) (lf 59929625501773) (lf 59929625501773)) (node (lf 8255266891) (lf 6567788562548890320904) (lf 8255266891) (lf 8255266891))) (node (node (lf 110510650499205) (lf 3309923) (lf 846777890384609336) (lf 110510650499205)) (node (lf 129205167055019) (lf 963882476215304216) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443400341) (lf 828743701672427540) (lf 16443400341) (lf 16443400341)) (node (lf 16712114419) (lf 8559955859918876213260) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892968591) (lf 112163272884248) (lf 990895278289256508) (lf 13892968591)) (node (lf 1107986125593821334) (lf 16107044904) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718605853) (lf 122607492759602) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 990868891083964428) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 84628054144109948558278664) (lf 1135014320695902262) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1630279) (lf 131955757547606) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 122609103208522) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 9002920916466635718676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 3227973) (lf 909820589123387434) (lf 1597575)) (node (lf 6509830169) (lf 7896134284241535614992) (lf 6509830169) (lf 6509830169)) (node (lf 44535523139655) (lf 122608163479612) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 6936777487219280986120) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 3375473) (lf 891813887195267128) (lf 9597722763)) (node (lf 131403384971407) (lf 1080983764853276696) (lf 131403384971407) (lf 131403384971407)) (node (lf 103366625961301253300994070) (lf 1044957719029415956) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577781975) (lf 801717706734059532) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715085) (lf 918841536836894748) (lf 1044946171204288580) (lf 10805715085)) (node (lf 94905178124558541550665770) (lf 1117004865827602472) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103053766813) (lf 122608163520572) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609204125884) (lf 7748398204264028389396) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12550627467) (lf 981896882039767116) (lf 12550627467) (lf 12550627467)) (node (lf 7896134315035445444742) (lf 9150503894947532996662) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852564549) (lf 127558314950736) (lf 7852564549) (lf 7852564549)) (node (lf 3440913) (lf 7453250308979743342630) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630683653) (lf 3490127) (lf 828760195219259442) (lf 4630683653)) (node (lf 25841275035655) (lf 327704) (lf 25841275035655) (lf 25841275035655)) (node (lf 1071978770998018190) (lf 945830694914506760) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856946257) (lf 846751502105542664) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9887797112474236461066) (lf 3219847) (lf 1098979471933505592) (lf 9887797112474236461066)) (node (lf 1089973376418857106) (lf 123155772080156) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1549304248956297302) (lf 1044926379995160614) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 136905775554745) (lf 846753701665669132) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013756563) (lf 12215148598) (lf 9002920943954426413126) (lf 12013756563)) (node (lf 1548349) (lf 112162400469046) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 122609103093828) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 7453313349478921994260) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663780156267462668) (lf 1135024766928781398) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 99739700883462732043010058) (lf 981902379933450326) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911047) (lf 127558314950744) (lf 16040911047) (lf 16040911047)) (node (lf 3440925) (lf 8117396146029278461990) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 891810588123512882) (lf 11208351879)) (node (lf 7046766631) (lf 15033171992) (lf 7046766631) (lf 7046766631)) (node (lf 1728595) (lf 122604942295052) (lf 1728595) (lf 1728595)) (node (lf 111830139851395719213236274) (lf 1098953083654373384) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1171471) (lf 878301992559493136) (lf 891816086218522684) (lf 1171471)) (node (lf 31339772796967) (lf 8855364982673246896156) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 1044957720505810986) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255332443) (lf 9002902897670079692812) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429642899) (lf 16107724912) (lf 127550328864848) (lf 14429642899)) (node (lf 1515681) (lf 16644636792) (lf 1515681) (lf 1515681)) (node (lf 140752589668512) (lf 1004413780866187334) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249050865) (lf 846758101054357524) (lf 17249050865) (lf 17249050865))) (node (node (lf 6936696433977169445004) (lf 85771570872336) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8634058123378647646346) (lf 8265105227498765598796) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136905372803301) (lf 6124949611188743929864) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309863) (lf 91265371340838) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 90119) (lf 3473719) (lf 828755795830571050) (lf 90119)) (node (lf 1269911) (lf 131951059927056) (lf 1269911) (lf 1269911)) (node (lf 51132458639373) (lf 8855446079352376918102) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846250187) (lf 747672310303211528) (lf 16846250187) (lf 16846250187))) (node (node (lf 109960357789828) (lf 3178857) (lf 846777892263657528) (lf 109960357789828)) (node (lf 1053937981793255562) (lf 1117004865827602456) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 134155184259220) (lf 1004406080929234964) (lf 134155184259220) (lf 134155184259220)) (node (lf 16980549861) (lf 6789149493632830849036) (lf 16980549861) (lf 16980549861))) (node (node (lf 44531361882121) (lf 119859854393368) (lf 8560280145480326545468) (lf 44531361882121)) (node (lf 8120639543) (lf 918834384642424872) (lf 8120639543) (lf 8120639543)) (node (lf 68725718491165) (lf 122607895085112) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792889672658288700) (lf 6789149498030877360148) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946378259) (lf 112163609403468) (lf 1946378259) (lf 1946378259)) (node (lf 12027736546106338197510) (lf 131956025983066) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925283) (lf 1044957722653294666) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 81371108868116) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3162439) (lf 1098971775352045610) (lf 1335443)) (node (lf 15100813469) (lf 9298086833846011674640) (lf 15100813469) (lf 15100813469)) (node (lf 43435743043599) (lf 127558314950719) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194347) (lf 9002812823478508863496) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476787339) (lf 3539313) (lf 909828285704781880) (lf 11476787339)) (node (lf 16174669969) (lf 1117015860944044056) (lf 16174669969) (lf 16174669969)) (node (lf 118211661586583) (lf 1098959680724262932) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 828739302619283468) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 1116999920441557020) (lf 120952453726276) (lf 3422724115)) (node (lf 138001394393267) (lf 1117010363385823272) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890863261) (lf 103360469008444) (lf 123709890863261) (lf 123709890863261)) (node (lf 1056863) (lf 6936777493816350752788) (lf 1056863) (lf 1056863))) (node (node (lf 1286173) (lf 1135019269370642508) (lf 1286173) (lf 1286173)) (node (lf 128106595147913) (lf 9298077849736501100602) (lf 128106595147913) (lf 128106595147913)) (node (lf 16376463589) (lf 134155384815696) (lf 16376463589) (lf 16376463589)) (node (lf 3391763) (lf 6936777503711955402790) (lf 3391763) (lf 3391763)))) (node (node (node (lf 10000375941) (lf 3260753) (lf 846774591849726002) (lf 10000375941)) (node (lf 10847144907794660253702) (lf 117653515862040) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 44535523155985) (lf 1004423672310235144) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488510992464) (lf 846751503984590856) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 112709673787531) (lf 3441021) (lf 9003056044246666379320) (lf 112709673787531)) (node (lf 499763) (lf 7527109337371195686940) (lf 499763) (lf 499763)) (node (lf 1794139) (lf 1098969576328912934) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 891789696731480076) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1946329107) (lf 13691543628) (lf 1098987168515063878) (lf 1946329107)) (node (lf 8389107741) (lf 136351656640566) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 115455096930372) (lf 1843297) (lf 1843297)) (node (lf 2056415) (lf 8117396136133673811988) (lf 2056415) (lf 2056415))) (node (node (lf 121506572230805) (lf 1135026965952036954) (lf 121506572230805) (lf 121506572230805)) (node (lf 120410416455883) (lf 1008926176720978010) (lf 120410416455883) (lf 120410416455883)) (node (lf 15503777959) (lf 134155384815704) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 846767993974652966) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3539291) (lf 1044932977064804402) (lf 13356032135)) (node (lf 3825541129) (lf 963865983540641816) (lf 3825541129) (lf 3825541129)) (node (lf 12470404365078690807826) (lf 1004418175020449804) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443662515) (lf 8560280116893024223240) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 963877532305375248) (lf 909830484728037436) (lf 5301739535)) (node (lf 101717107957927) (lf 8265123215508996046876) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 1004403883919212594) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 8117477196528920117260) (lf 16980599003) (lf 16980599003))) (node (node (lf 963870385950048390) (lf 16913031292) (lf 120953527566416) (lf 963870385950048390)) (node (lf 565315) (lf 119860458373196) (lf 565315) (lf 565315)) (node (lf 876647) (lf 1004418178912763974) (lf 876647) (lf 876647)) (node (lf 17249018081) (lf 81369229721620) (lf 17249018081) (lf 17249018081))) (node (node (lf 8117414155484147122316) (lf 8855139796094808195088) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 51132727140427) (lf 8265123241897275113548) (lf 51132727140427) (lf 51132727140427)) (node (lf 9150666052579048063176) (lf 630578719991365640) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457321) (lf 1044926379995103270) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 846770194340085802) (lf 1106053)) (node (lf 1826967) (lf 927851484065415184) (lf 1826967) (lf 1826967)) (node (lf 121509793849485) (lf 9298276023513268551766) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727060930667) (lf 747672312182259720) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1006739467) (lf 3342697) (lf 101160439021624) (lf 1006739467)) (node (lf 11142328850567594852366) (lf 1080977167783411736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 1004413777510744084) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 8560036924712169029644) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035389073414974177288) (lf 136352529055768) (lf 1098981670956924988) (lf 10035389073414974177288)) (node (lf 3825541145) (lf 117661166649384) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441746460) (lf 122607895183416) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 139105067245757) (lf 747678907909849108) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3959644171) (lf 119860190797914) (lf 3959644171) (lf 3959644171)) (node (lf 127007486189767) (lf 136354475212896) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876069) (lf 1099000918181838922) (lf 1876069) (lf 1876069)) (node (lf 3440907) (lf 1044916484390453268) (lf 3440907) (lf 3440907)))) (node (node (node (lf 872488965) (lf 3293511) (lf 6936804531906789441586) (lf 872488965)) (node (lf 1368227) (lf 9150593946049359642640) (lf 1368227) (lf 1368227)) (node (lf 100949364644899552838074382) (lf 1004403881100640264) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943823) (lf 828737103596027912) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624500363) (lf 3252619) (lf 1044936275599687736) (lf 13624500363)) (node (lf 3959873587) (lf 10469310492) (lf 3959873587) (lf 3959873587)) (node (lf 999917328870719638) (lf 1004406082137194534) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70926621024345) (lf 8560117989505461846028) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 5570453523) (lf 1597480) (lf 115455969345604) (lf 5570453523)) (node (lf 138001260109995) (lf 13423198254) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353181) (lf 990895278490615868) (lf 16980353181) (lf 16980353181)) (node (lf 1007711) (lf 7748434233061047418900) (lf 1007711) (lf 1007711))) (node (node (lf 33537050976269) (lf 1080977173353726030) (lf 33537050976269) (lf 33537050976269)) (node (lf 127556839325832) (lf 963882483865796684) (lf 127556839325832) (lf 127556839325832)) (node (lf 7047274535) (lf 1044957723190165586) (lf 7047274535) (lf 7047274535)) (node (lf 3227925) (lf 8560090982201348735014) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4764852231) (lf 3277139) (lf 846774593728774194) (lf 4764852231)) (node (lf 127005875298439) (lf 11677319192) (lf 127005875298439) (lf 127005875298439)) (node (lf 62128917192781) (lf 122604674187272) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194345) (lf 1044909887320522760) (lf 16175194345) (lf 16175194345))) (node (node (lf 112710479126669) (lf 3383707) (lf 103359462277180) (lf 112710479126669)) (node (lf 499769) (lf 1117002669220626460) (lf 499769) (lf 499769)) (node (lf 67626072694859) (lf 1004403883382341674) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153058410315284664) (lf 76971720081420) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537312389) (lf 14362632278) (lf 945866979670638666) (lf 10537312389)) (node (lf 16980091037) (lf 123157785346106) (lf 16980091037) (lf 16980091037)) (node (lf 106389051217826615441096736) (lf 120952655151172) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1153058960071049438) (lf 846758098370002964) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 103914654638229) (lf 1135030264486920288) (lf 103914654638229) (lf 103914654638229)) (node (lf 120410282221707) (lf 1117015866312949856) (lf 120410282221707) (lf 120410282221707)) (node (lf 66527500754985) (lf 1098999263142862940) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490079) (lf 8117414160427787976742) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271621) (lf 3408225) (lf 9002956961756329164850) (lf 13745036271621)) (node (lf 32438747488267) (lf 112163608428568) (lf 32438747488267) (lf 32438747488267)) (node (lf 16309215443) (lf 1044957718492545036) (lf 16309215443) (lf 16309215443)) (node (lf 16846315699) (lf 6567707499954620760076) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 10939072536) (lf 945859281344397372) (lf 9731956875)) (node (lf 135802102669479) (lf 12214255656) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 1004411580500721714) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 76971720179724) (lf 16846250203) (lf 16846250203))) (node (node (lf 48930482233365) (lf 963877534318641198) (lf 134148204101712) (lf 48930482233365)) (node (lf 1630403) (lf 138552156323916) (lf 1630403) (lf 1630403)) (node (lf 13060808272824844976194) (lf 1044957722384859206) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2105569) (lf 81371108769812) (lf 2105569) (lf 2105569))) (node (node (lf 778273) (lf 927820693310341136) (lf 778273) (lf 778273)) (node (lf 59928551710789) (lf 9150593979034708475980) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117024664621465800) (lf 6567707497755597504520) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3309867) (lf 1098969576329019430) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 93463857627178) (lf 1597573)) (node (lf 2214830105) (lf 7600977371862391160848) (lf 2214830105) (lf 2214830105)) (node (lf 120960038027404) (lf 9298276029010826690656) (lf 120960038027404) (lf 120960038027404)) (node (lf 13429734148749317144652) (lf 7453250292487068925960) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 2885804043) (lf 3260781) (lf 1044936275599589432) (lf 2885804043)) (node (lf 16040452267) (lf 1008923970718318616) (lf 16040452267) (lf 16040452267)) (node (lf 65426915254343) (lf 122605479329812) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130775) (lf 6789203536828359393292) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956877) (lf 10469531676) (lf 111056043720772) (lf 9731956877)) (node (lf 16711622839) (lf 927853678659469352) (lf 16711622839) (lf 16711622839)) (node (lf 16980353243) (lf 1044957721445335096) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606975676) (lf 6789167512429386874900) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12550643867) (lf 136352865214584) (lf 12550643867) (lf 12550643867)) (node (lf 127008023109831) (lf 138555109113976) (lf 127008023109831) (lf 127008023109831)) (node (lf 860261) (lf 14965997648) (lf 860261) (lf 860261)) (node (lf 3293453) (lf 9003056024455457079316) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3391821) (lf 828760193340211250) (lf 1409392645)) (node (lf 827433) (lf 10469212184) (lf 827433) (lf 827433)) (node (lf 131405532684431) (lf 1004411577682149384) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040714415) (lf 828737105475076104) (lf 16040714415) (lf 16040714415))) (node (node (lf 42333143965709) (lf 3473785) (lf 945857084065988664) (lf 42333143965709)) (node (lf 133602945163411) (lf 112160655638556) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526963769431) (lf 122606687223846) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643491687329514818043960) (lf 7305757406889440149516) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013707411) (lf 117660831105064) (lf 120953527566404) (lf 12013707411)) (node (lf 1126003273486450858) (lf 131953073193006) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 794719) (lf 1098981670956556348) (lf 794719) (lf 794719)) (node (lf 909375) (lf 9002812830075578630164) (lf 909375) (lf 909375))) (node (node (lf 85835946946058649289785356) (lf 1008923977362178134) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 50033081294923) (lf 981897981886939214) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040927463) (lf 1098993765584724050) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 828753595465138214) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 945853783786160178) (lf 9597689991)) (node (lf 1035927981061849222) (lf 13690830872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12396716473473078771788) (lf 1004393985764278284) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7852679251) (lf 74772696924168) (lf 7852679251) (lf 7852679251))) (node (node (lf 918813498284261508) (lf 3539327) (lf 103361341325372) (lf 918813498284261508)) (node (lf 958525) (lf 8265060165114212745244) (lf 958525) (lf 958525)) (node (lf 104576584825608357357961242) (lf 93464864358442) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 1098955282677530636) (lf 2056315) (lf 2056315))) (node (node (lf 5838675991) (lf 15033720928) (lf 1098989367538155594) (lf 5838675991)) (node (lf 516143) (lf 14362935382) (lf 516143) (lf 516143)) (node (lf 140752589668572) (lf 7248535620) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658034801) (lf 7748479269057321205780) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914386137229) (lf 927820693310210064) (lf 103914386137229) (lf 103914386137229)) (node (lf 129207314768011) (lf 8043708269816829296716) (lf 129207314768011) (lf 129207314768011)) (node (lf 13282196222757368004648) (lf 1099005860212703327) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227941) (lf 91264834371622) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740061023700435124228) (lf 3514795) (lf 9003001997752602951730) (lf 9740061023700435124228)) (node (lf 1342130966160039946) (lf 123158724870168) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 133605361377491) (lf 1099000914021089292) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389566579) (lf 7305577262904345001996) (lf 8389566579) (lf 8389566579))) (node (node (lf 11745222795) (lf 107214597963800) (lf 103361341423676) (lf 11745222795)) (node (lf 828762948696850582) (lf 13825065000) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332555817037) (lf 1004418177570586674) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072701) (lf 1098955282677628940) (lf 2072701) (lf 2072701))) (node (node (lf 31338296188937) (lf 963877534855512118) (lf 1099005860212703320) (lf 31338296188937)) (node (lf 1459208065340948484) (lf 131955220676686) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1876163) (lf 1099000917913403462) (lf 1876163) (lf 1876163)) (node (lf 3252619) (lf 9002902902068126203924) (lf 3252619) (lf 3252619))) (node (node (lf 188431) (lf 100065222246416) (lf 188431) (lf 188431)) (node (lf 59928551710733) (lf 9150548944137946316878) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255283307) (lf 8559955857719852957704) (lf 8255283307) (lf 8255283307)) (node (lf 3440943) (lf 8560090984400371990570) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 90117) (lf 3424565) (lf 7453313361573549899818) (lf 90117)) (node (lf 1319063) (lf 117657408552976) (lf 1319063) (lf 1319063)) (node (lf 51132727140365) (lf 9298239990318203011150) (lf 51132727140365) (lf 51132727140365)) (node (lf 7181262891) (lf 6789149491433807593480) (lf 7181262891) (lf 7181262891))) (node (node (lf 79174032212100) (lf 3342691) (lf 846777890921480248) (lf 79174032212100)) (node (lf 129205167022219) (lf 981896874993221656) (lf 129205167022219) (lf 129205167022219)) (node (lf 16443482261) (lf 1004403881905946644) (lf 16443482261) (lf 16443482261)) (node (lf 16980549875) (lf 666609717912698892) (lf 16980549875) (lf 16980549875))) (node (node (lf 7600842263877932630150) (lf 113262784528408) (lf 1044938474623008828) (lf 7600842263877932630150)) (node (lf 1515577) (lf 16643981352) (lf 1515577) (lf 1515577)) (node (lf 68725987057741) (lf 1099000916571226162) (lf 68725987057741) (lf 68725987057741)) (node (lf 68726792364093) (lf 1044912086612508684) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 84628054252200188107210772) (lf 963877535123947578) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 47834057990151) (lf 136353804124246) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892515) (lf 990902975072010314) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 81369766690836) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204363) (lf 3260741) (lf 8560199070791429079082) (lf 1204363)) (node (lf 6509830161) (lf 8265069165716397735952) (lf 6509830161) (lf 6509830161)) (node (lf 61028331806795) (lf 122609640030271) (lf 61028331806795) (lf 61028331806795)) (node (lf 7584211023) (lf 801715505831755784) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403029131) (lf 3457393) (lf 891813888537444408) (lf 10403029131)) (node (lf 1071952929991475342) (lf 1117012562409111576) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103367511432038939215151126) (lf 81371108990996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 9002812825677532119052) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715081) (lf 963877533110681628) (lf 111057922768964) (lf 10805715081)) (node (lf 94905178124558541550665754) (lf 1008919572671741992) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305037) (lf 891816085010505788) (lf 15101305037) (lf 15101305037)) (node (lf 1056891) (lf 765693306419363860) (lf 1056891) (lf 1056891))) (node (node (lf 14698111115) (lf 1008918479804039244) (lf 14698111115) (lf 14698111115)) (node (lf 8486430125394151096454) (lf 8265069186607118663734) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 958565) (lf 7248535632) (lf 958565) (lf 958565)) (node (lf 3457297) (lf 765703201487142950) (lf 3457297) (lf 3457297)))) (node (node (node (lf 565253) (lf 3539279) (lf 9002839868166017318962) (lf 565253)) (node (lf 56628003282983) (lf 13422100504) (lf 56628003282983) (lf 56628003282983)) (node (lf 8781650092016033906830) (lf 1004418174752014344) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 846751502642413576) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9887797112474035109892) (lf 3375485) (lf 990893080339775544) (lf 9887797112474035109892)) (node (lf 8929061901273685835922) (lf 131951865233436) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549291054346977304) (lf 1044957720237375526) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 136905775456441) (lf 8560136003903971360780) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161240211) (lf 12483584058) (lf 108858899562566) (lf 14161240211)) (node (lf 4094124061) (lf 117659958689846) (lf 4094124061) (lf 4094124061)) (node (lf 1827035) (lf 5369266239) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 828743700665794580) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736230924) (lf 1008926174237950042) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 99740291179273090748661770) (lf 1008923977697722454) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911015) (lf 7248535640) (lf 16040911015) (lf 16040911015)) (node (lf 3473693) (lf 8560118003799113007142) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 9002902918560800620594) (lf 13355835527)) (node (lf 31338833174537) (lf 16107044888) (lf 31338833174537) (lf 31338833174537)) (node (lf 63228026216531) (lf 1004411577950584844) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577896691) (lf 1044909887320686600) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973579) (lf 109964250185744) (lf 8560181066288524214332) (lf 1140973579)) (node (lf 93696104730989123407855654) (lf 8043744272225569259548) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139083) (lf 93465736896554) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 909804095912099852) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 16644333688) (lf 7248478288) (lf 12282159239)) (node (lf 2105529) (lf 16913072252) (lf 2105529) (lf 2105529)) (node (lf 843877) (lf 108858027147334) (lf 843877) (lf 843877)) (node (lf 17249050849) (lf 9002857866071852417044) (lf 17249050849) (lf 17249050849))) (node (node (lf 8117288054694580748428) (lf 900805697044971536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8634058124478159274122) (lf 8855401037858544992332) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789388489) (lf 6936606350433440595976) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326247) (lf 1044926379995037734) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155655) (lf 3506487) (lf 8560118005998136262698) (lf 155655)) (node (lf 1269903) (lf 136349106503696) (lf 1269903) (lf 1269903)) (node (lf 59928551661581) (lf 9150593984532266614870) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 747672310840082440) (lf 16846250155) (lf 16846250155))) (node (node (lf 109960827576454) (lf 3211625) (lf 9002857885863061717048) (lf 109960827576454)) (node (lf 1053944578863022218) (lf 963883575726948376) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16376283284) (lf 81370236354580) (lf 16376283284) (lf 16376283284)) (node (lf 1135043461982863588) (lf 6936723446222775697420) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 44532435656717) (lf 123156241842200) (lf 9003002003250161090620) (lf 44532435656717)) (node (lf 31339772715033) (lf 109963645501480) (lf 31339772715033) (lf 31339772715033)) (node (lf 12839492374438441861196) (lf 1004411580903374904) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 114852675792889672121417788) (lf 6936723450620822208532) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959660571) (lf 113263121031246) (lf 3959660571) (lf 3959660571)) (node (lf 12027736550504384708614) (lf 136354072559706) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990851) (lf 111057922941002) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 1098959680724140052) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3211591) (lf 9002956957358282653738) (lf 1597587)) (node (lf 1319057) (lf 8265105194513416765456) (lf 1319057) (lf 1319057)) (node (lf 61028197556239) (lf 666607518017028104) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194343) (lf 6936804508817045258248) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 3424627) (lf 909828287046959160) (lf 13624270987)) (node (lf 1974417) (lf 1135030259721961496) (lf 1974417) (lf 1974417)) (node (lf 135804116164759) (lf 1099000914557960212) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440295513) (lf 7748461250260765179916) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5570207763) (lf 1135014318951071772) (lf 127550328799300) (lf 5570207763)) (node (lf 103916399583387) (lf 1080987063388209192) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218653) (lf 122608163618876) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056831) (lf 801722102096216084) (lf 1056831) (lf 1056831))) (node (node (lf 51129237069845) (lf 963883583041880142) (lf 51129237069845) (lf 51129237069845)) (node (lf 15570903238) (lf 8265069188806141919290) (lf 15570903238) (lf 15570903238)) (node (lf 1892455) (lf 122609640079442) (lf 1892455) (lf 1892455)) (node (lf 3490067) (lf 801731997700866086) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1105927) (lf 3162451) (lf 846774592386596914) (lf 1105927)) (node (lf 10847144912192706764806) (lf 123151745089560) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 62128917192783) (lf 1044909887320743944) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132323242064) (lf 9002857859474782650376) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 112710479093899) (lf 3506557) (lf 1098979471933669432) (lf 112710479093899)) (node (lf 417813) (lf 963880281889751068) (lf 417813) (lf 417813)) (node (lf 51133398278219) (lf 1099000915765919782) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956185273) (lf 909804095509397516) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1946361877) (lf 13691805772) (lf 990902974870585418) (lf 1946361877)) (node (lf 12685107357) (lf 138550679928886) (lf 12685107357) (lf 12685107357)) (node (lf 53332555800657) (lf 122609640030276) (lf 53332555800657) (lf 53332555800657)) (node (lf 2023663) (lf 8560117993903508357140) (lf 2023663) (lf 2023663))) (node (node (lf 103914386186381) (lf 1080987068958376032) (lf 103914386186381) (lf 103914386186381)) (node (lf 129206509478091) (lf 1117012567778066522) (lf 129206509478091) (lf 129206509478091)) (node (lf 9076870068535266164902) (lf 1044957723861254236) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408159) (lf 7453331373773036159014) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7305658333200028598407) (lf 3277149) (lf 97863783284786) (lf 7305658333200028598407)) (node (lf 7046897705) (lf 918834384642424856) (lf 7046897705) (lf 7046897705)) (node (lf 12470512451469747699730) (lf 122604942458892) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880275) (lf 1044909887589253128) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723147) (lf 1008895936393117712) (lf 8560199080687033729084) (lf 5301723147)) (node (lf 101717107957911) (lf 8855446047466539712540) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407790235) (lf 846774590708875314) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980598971) (lf 8560199054298754662412) (lf 16980598971) (lf 16980598971))) (node (node (lf 48929945346069) (lf 878301994572759086) (lf 1098999263142838352) (lf 48929945346069)) (node (lf 581699) (lf 123158993305676) (lf 581699) (lf 581699)) (node (lf 942183) (lf 122608834773062) (lf 942183) (lf 942183)) (node (lf 2105593) (lf 945837291111743508) (lf 2105593) (lf 2105593))) (node (node (lf 8117414157133615890572) (lf 9664004112) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 59928820162635) (lf 9150566957436944203852) (lf 59928820162635) (lf 59928820162635)) (node (lf 1117024664621465828) (lf 8559919828922833928200) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522857) (lf 8560280133385698639910) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 8560136020396645777450) (lf 1138821)) (node (lf 1826959) (lf 981894679593959440) (lf 1826959) (lf 1826959)) (node (lf 14765629642) (lf 9150593986731289870426) (lf 14765629642) (lf 14765629642)) (node (lf 68727060930661) (lf 9002758780282980319240) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1812045835) (lf 3178861) (lf 945857082321043512) (lf 1812045835)) (node (lf 11142328850567594819598) (lf 1117005965339246616) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 81370236452884) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 747674511205515276) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035389081661512728588) (lf 138546787147800) (lf 909835981346619460) (lf 10035389081661512728588)) (node (lf 8120639529) (lf 119860189937704) (lf 8120639529) (lf 8120639529)) (node (lf 15101305051) (lf 1004418177973239864) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719069) (lf 8560036929110215540756) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6107389979) (lf 123158725419104) (lf 6107389979) (lf 6107389979)) (node (lf 113812943986823) (lf 138553498501216) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315726437) (lf 115455096930384) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 81371108933652) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 828760192534904882) (lf 1409359877)) (node (lf 1400995) (lf 9298167898639304491024) (lf 1400995) (lf 1400995)) (node (lf 131405532717255) (lf 1004406080123928584) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943791) (lf 828737104132898824) (lf 16040943791) (lf 16040943791))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 101162318168120) (lf 7453250302387237781643)) (node (lf 3959840787) (lf 95667980976156) (lf 3959840787) (lf 3959840787)) (node (lf 1108007568553951382) (lf 122606687125542) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66527500640313) (lf 828739304498331660) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 82814444134824463330082835) (lf 100066497314856) (lf 1098993765584617540) (lf 82814444134824463330082835)) (node (lf 138001260109979) (lf 113261375242286) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103053652125) (lf 1004423675799896124) (lf 139103053652125) (lf 139103053652125)) (node (lf 974959) (lf 801722103438393364) (lf 974959) (lf 974959))) (node (node (lf 51129237020685) (lf 1117005970372755534) (lf 51129237020685) (lf 51129237020685)) (node (lf 127556839325832) (lf 1008918480139583564) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449927719) (lf 115455969452114) (lf 7449927719) (lf 7449927719)) (node (lf 3277077) (lf 801732000385220646) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764917767) (lf 3342675) (lf 9002857882564526833714) (lf 4764917767)) (node (lf 819750800901554310) (lf 12214255640) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 53331750395921) (lf 1098953083654496264) (lf 53331750395921) (lf 53331750395921)) (node (lf 17248952553) (lf 74774039003144) (lf 17248952553) (lf 17248952553))) (node (node (lf 112710479093893) (lf 3408255) (lf 945859281344299068) (lf 112710479093893)) (node (lf 466965) (lf 1135017067730141212) (lf 466965) (lf 466965)) (node (lf 50033349713947) (lf 1004406082405629994) (lf 50033349713947) (lf 50033349713947)) (node (lf 1121531563521933496) (lf 990868890010025996) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85771907383428) (lf 14362894422) (lf 9002956974950468698186) (lf 85771907383428)) (node (lf 138551150198940) (lf 131953878499386) (lf 138551150198940) (lf 138551150198940)) (node (lf 106390194929471084095537184) (lf 122610311200836) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067577) (lf 7305757411287486660628) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506840682645) (lf 1117024662070427760) (lf 121506840682645) (lf 121506840682645)) (node (lf 129206375243915) (lf 1135030264822464608) (lf 129206375243915) (lf 129206375243915)) (node (lf 66528037642281) (lf 1099000919389798492) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522847) (lf 8560136018197622521894) (lf 3522847) (lf 3522847)))) (node (node (node (lf 22541666230281) (lf 3440993) (lf 990889780731117618) (lf 22541666230281)) (node (lf 58827831894059) (lf 113263120072728) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430134419) (lf 76973062479884) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 6789068428839538032652) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 1335320) (lf 103359999246396) (lf 9731956871)) (node (lf 135802102669463) (lf 12482723880) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029609626) (lf 1004413779524010034) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 990868890010124300) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759285257) (lf 1008913530592428078) (lf 990907372917162066) (lf 31337759285257)) (node (lf 1663171) (lf 117661569302606) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 108858899685446) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 1098959680724041748) (lf 3162371) (lf 3162371))) (node (node (lf 221207) (lf 1008885487810969616) (lf 221207) (lf 221207)) (node (lf 42336231399437) (lf 9298167931624653324364) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621449416) (lf 6789068426640514777096) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3326251) (lf 6936777505910978658346) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 7453376411968333201450) (lf 1138823)) (node (lf 2214830097) (lf 7896125277042280857616) (lf 2214830097) (lf 2214830097)) (node (lf 120960038027404) (lf 122604673818632) (lf 120960038027404) (lf 120960038027404)) (node (lf 13429788193594314408012) (lf 765686708812726280) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 2885902347) (lf 3309933) (lf 101162318069816) (lf 2885902347)) (node (lf 11745419407) (lf 1080981565829988376) (lf 11745419407) (lf 11745419407)) (node (lf 48934106488855) (lf 990873288258060308) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130743) (lf 6936777489418304241676) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956873) (lf 13087506460) (lf 945866977925742660) (lf 9731956873)) (node (lf 16644513974) (lf 963882476215304232) (lf 16644513974) (lf 16644513974)) (node (lf 14832853149) (lf 122607895412792) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345000124) (lf 6936741465019331723284) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698127515) (lf 138551888470140) (lf 14698127515) (lf 14698127515)) (node (lf 118211393151111) (lf 1008916279371497518) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852630117) (lf 120952655151184) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 1098959680724369428) (lf 3326221) (lf 3326221)))) (node (node (node (lf 106501) (lf 3359055) (lf 7748461271151486107698) (lf 106501)) (node (lf 160535408869380) (lf 918820090991050776) (lf 160535408869380) (lf 160535408869380)) (node (lf 1071978770998051014) (lf 909801897895477256) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8855513644349823500462) (lf 9002839845076273135624) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887580933094851559428) (lf 3506553) (lf 990893079266000952) (lf 9887580933094851559428)) (node (lf 837769598262853778) (lf 113260167282716) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332287348761) (lf 1004418176765280294) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445145505848) (lf 7453331359479384997900) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161191059) (lf 123156241842216) (lf 127550597431364) (lf 14161191059)) (node (lf 1126003273486450842) (lf 136351119769646) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 778331) (lf 1099000917242314812) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 6936804515414115024916) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127537679366701088780) (lf 1080981571400237142) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 58829979639883) (lf 1008919579651211342) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577798375) (lf 1099000918718709842) (lf 16577798375) (lf 16577798375)) (node (lf 3490073) (lf 7453313359374526644262) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134560903) (lf 3178841) (lf 97862441009202) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 13825064984) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12396644407632502292496) (lf 1004400582834143244) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986896979) (lf 990866690986868744) (lf 7986896979) (lf 7986896979))) (node (node (lf 918820095555379338) (lf 1335363) (lf 1098981670956597308) (lf 918820095555379338)) (node (lf 958485) (lf 9298077833243826683932) (lf 958485) (lf 958485)) (node (lf 104576584825608357357895706) (lf 122606955659306) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615731) (lf 7453376395475658784780) (lf 8389615731) (lf 8389615731))) (node (node (lf 3691175955) (lf 15033172035) (lf 990902975944425546) (lf 3691175955)) (node (lf 1548473) (lf 14631370842) (lf 1548473) (lf 1548473)) (node (lf 123709958095008) (lf 14966161476) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658034785) (lf 846758099712180244) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572181645) (lf 963849490866044944) (lf 121506572181645) (lf 121506572181645)) (node (lf 8634058124478226456770) (lf 8265069198701746569292) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136905372803303) (lf 1099005867393450088) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309861) (lf 1044926379994939430) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740061028098481635332) (lf 3539297) (lf 1044932977333436466) (lf 9740061028098481635332)) (node (lf 1342130966965346314) (lf 136352864600088) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 8929206034056095482002) (lf 1004393986301149204) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389599349) (lf 7453151215494289850380) (lf 8389599349) (lf 8389599349))) (node (node (lf 13892706443) (lf 107214866432024) (lf 1098981670956695612) (lf 13892706443)) (node (lf 1107986675685277862) (lf 14362001448) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725987057755) (lf 122607492595762) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084845) (lf 945832894810177548) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 48930482233353) (lf 1008913531129298998) (lf 134148204101720) (lf 48930482233353)) (node (lf 11953940561512599404548) (lf 136353267253326) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876131) (lf 111057050402890) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 7748542319452104507412) (lf 3260675) (lf 3260675))) (node (node (lf 778263) (lf 102264245534736) (lf 778263) (lf 778263)) (node (lf 51132727140421) (lf 8855446074954330406990) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315742795) (lf 666607518889443336) (lf 7315742795) (lf 7315742795)) (node (lf 3506479) (lf 9002812842170206535722) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 828755795293700138) (lf 155653)) (node (lf 1319055) (lf 119856431841296) (lf 1319055) (lf 1319055)) (node (lf 59928820162573) (lf 8265123247394833252438) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 6936723444023752441864) (lf 16040943819) (lf 16040943819))) (node (node (lf 900799099506311300) (lf 3424615) (lf 8117414170323392626744) (lf 900799099506311300)) (node (lf 837765199679471754) (lf 1008918473160097816) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16376365266) (lf 846758098034458644) (lf 16376365266) (lf 16376365266)) (node (lf 16980582645) (lf 9002677717688710758412) (lf 16980582645) (lf 16980582645))) (node (node (lf 1187857) (lf 117658683621400) (lf 103361341489212) (lf 1187857)) (node (lf 3825655849) (lf 16912449576) (lf 3825655849) (lf 3825655849)) (node (lf 53332555702301) (lf 1004406083345154104) (lf 53332555702301) (lf 53332555702301)) (node (lf 114852675792889672658419804) (lf 1098955282677858316) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 84628054252200188107210760) (lf 1008913531397734458) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12027736550504854511682) (lf 138552827412566) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1990891) (lf 1004423676739420234) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 990873288056635412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3293509) (lf 9002920928561263624234) (lf 1335435)) (node (lf 10805813393) (lf 8855364976076177129488) (lf 10805813393) (lf 10805813393)) (node (lf 61028331806791) (lf 14965997631) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584210991) (lf 8560090965708674318344) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 3482023) (lf 909828285167910968) (lf 11476770955)) (node (lf 1433745) (lf 1135026961187029016) (lf 1433745) (lf 1433745)) (node (lf 103367511432038939215052822) (lf 122605479493652) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577650871) (lf 828739301813977100) (lf 16577650871) (lf 16577650871))) (node (node (lf 720655664502898824) (lf 981891931620196380) (lf 1098989367538040900) (lf 720655664502898824)) (node (lf 103916399648939) (lf 1080977167783411752) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980386013) (lf 1004411581171810364) (lf 16980386013) (lf 16980386013)) (node (lf 1056887) (lf 9002776801278559600660) (lf 1056887) (lf 1056887))) (node (node (lf 14698373275) (lf 1080976073842098252) (lf 14698373275) (lf 14698373275)) (node (lf 8486466154191170060422) (lf 8265105215404137693238) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 827461) (lf 14966161488) (lf 827461) (lf 827461)) (node (lf 3490065) (lf 8560054953404329705510) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9463472261) (lf 3211601) (lf 846774591044419634) (lf 9463472261)) (node (lf 30239321546759) (lf 112155286634520) (lf 30239321546759) (lf 30239321546759)) (node (lf 53331750412365) (lf 122604674023432) (lf 53331750412365) (lf 53331750412365)) (node (lf 70926084186193) (lf 8117414143935113560072) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 9887797112474236461060) (lf 3391869) (lf 9003002001051137835064) (lf 9887797112474236461060)) (node (lf 466995) (lf 136349911810076) (lf 466995) (lf 466995)) (node (lf 1549304248486510616) (lf 91266713640998) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 141303956283625) (lf 846753703007846412) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161436819) (lf 1638563) (lf 1098987168514834502) (lf 14161436819)) (node (lf 8389107771) (lf 123157516910646) (lf 8389107771) (lf 8389107771)) (node (lf 1827031) (lf 6375997508) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 7748461254658811691028) (lf 2056439) (lf 2056439))) (node (node (lf 86322065875085) (lf 1008926176385433690) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233316286277107722) (lf 1080981571735781462) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781959) (lf 14966161496) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 828753598149492774) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3473755) (lf 909824987169898546) (lf 11208417415)) (node (lf 57728185999399) (lf 16643981336) (lf 57728185999399) (lf 57728185999399)) (node (lf 63228026183699) (lf 76972189941772) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846332147) (lf 74774039166984) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973575) (lf 918841536031588368) (lf 9002902924058358759484) (lf 1140973575)) (node (lf 93696104730989123407855638) (lf 8265105201110486532124) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 122606955888682) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 7748542315054057996300) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642887) (lf 16644595832) (lf 134148203937872) (lf 14429642887)) (node (lf 140750106329248) (lf 113263388508236) (lf 140750106329248) (lf 140750106329248)) (node (lf 876645) (lf 122608834707526) (lf 876645) (lf 876645)) (node (lf 2105597) (lf 891794094777991188) (lf 2105597) (lf 2105597))) (node (node (lf 8117414157133615939732) (lf 7600761199080276983824) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1679437) (lf 9150548943038434689100) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 630578719186059272) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375401) (lf 91266713518118) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 155659) (lf 3522871) (lf 828755797172748330) (lf 155659)) (node (lf 1826971) (lf 138548129792016) (lf 1826971) (lf 1826971)) (node (lf 59929625468941) (lf 9298167937122211463254) (lf 59929625468941) (lf 59929625468941)) (node (lf 15772246187) (lf 8117315064743311228936) (lf 15772246187) (lf 15772246187))) (node (node (lf 109960827576452) (lf 3228009) (lf 891813885987291192) (lf 109960827576452)) (node (lf 8633913991695749628042) (lf 981897974504865816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134155184259220) (lf 122605479165972) (lf 134155184259220) (lf 134155184259220)) (node (lf 2023543) (lf 747674508521160716) (lf 2023543) (lf 2023543))) (node (node (lf 10035172900632860393480) (lf 123158389325848) (lf 1044938474891575356) (lf 10035172900632860393480)) (node (lf 66524279136297) (lf 112163608428584) (lf 66524279136297) (lf 66524279136297)) (node (lf 12839366271999406604316) (lf 1004413779926663224) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 114852675792886373586534460) (lf 747678906567671828) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107144219) (lf 117661167280214) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821735768159698950) (lf 138553095848026) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990819) (lf 122609103372362) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 945837291514511380) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 990885382684606506) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 8265123208911926280208) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929465358) (lf 1004393985495842824) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194319) (lf 828737102790721544) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476885643) (lf 3539315) (lf 101160975990840) (lf 11476885643)) (node (lf 16107552912) (lf 1135039055815114776) (lf 16107552912) (lf 16107552912)) (node (lf 135804116066455) (lf 1004400584578973734) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077785) (lf 828739303156154380) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570224147) (lf 1335336) (lf 7248412740) (lf 5570224147)) (node (lf 138001394393259) (lf 1117015860944044072) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353229) (lf 1004418178241675324) (lf 16980353229) (lf 16980353229)) (node (lf 1007735) (lf 7305712375291212873748) (lf 1007735) (lf 1007735))) (node (node (lf 33537051025421) (lf 1008919577168183374) (lf 33537051025421) (lf 33537051025421)) (node (lf 13490503816) (lf 8265105217603160948794) (lf 13490503816) (lf 13490503816)) (node (lf 7449944167) (lf 1004423677276291154) (lf 7449944167) (lf 7449944167)) (node (lf 3178773) (lf 7453286337776762372134) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3195219) (lf 8117414167024857743410) (lf 2617319431)) (node (lf 100617059360903) (lf 131948911853592) (lf 100617059360903) (lf 100617059360903)) (node (lf 53331750412305) (lf 1044957718224109576) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380161132323209296) (lf 909801896486141960) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 86321394720901) (lf 3539325) (lf 891816085010546748) (lf 86321394720901)) (node (lf 958515) (lf 981894680399265820) (lf 958515) (lf 958515)) (node (lf 67626206978131) (lf 1004400584847409194) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153058410315284712) (lf 76971183210508) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10182728842672787832836) (lf 13825761358) (lf 1044946171204337738) (lf 10182728842672787832836)) (node (lf 16980091067) (lf 13423296570) (lf 16980091067) (lf 16980091067)) (node (lf 70925010313297) (lf 6376063044) (lf 70925010313297) (lf 70925010313297)) (node (lf 2023647) (lf 828743702544842772) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230797) (lf 1117015863829921888) (lf 121506572230797) (lf 121506572230797)) (node (lf 113813212455051) (lf 1135026966287581274) (lf 113813212455051) (lf 113813212455051)) (node (lf 1908841) (lf 120953527591004) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 846767994779959334) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3318163) (lf 1098976173398556722) (lf 1122313)) (node (lf 7046766601) (lf 963870381587218456) (lf 7046766601) (lf 7046766601)) (node (lf 12470512453668770955282) (lf 990868890211549196) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880243) (lf 9003056017858387312648) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723143) (lf 1008913528579162128) (lf 909830486070214716) (lf 5301723143)) (node (lf 135802102669491) (lf 9150593952646429409308) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 1004406082942500914) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 909804097791148044) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759301641) (lf 109964250431534) (lf 127550597431376) (lf 31337759301641)) (node (lf 614467) (lf 131955086458956) (lf 614467) (lf 614467)) (node (lf 843843) (lf 990900776048754758) (lf 843843) (lf 843843)) (node (lf 17248952545) (lf 81369766592532) (lf 17248952545) (lf 17248952545))) (node (node (lf 270363) (lf 109960826781712) (lf 270363) (lf 270363)) (node (lf 44535388921869) (lf 9298140910026889052236) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080992019110461640) (lf 630578721870413832) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162411) (lf 1044926380263669798) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 9002857878166480322602) (lf 1204357)) (node (lf 999887088542466190) (lf 1008916277358231568) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 120960038027404) (lf 9150666047623862812768) (lf 120960038027404) (lf 120960038027404)) (node (lf 68727060930637) (lf 6789167505832317108232) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2885787659) (lf 3195245) (lf 101160975892536) (lf 2885787659)) (node (lf 11745452199) (lf 1135020364117164056) (lf 11745452199) (lf 11745452199)) (node (lf 65426915254355) (lf 122605479264276) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712130803) (lf 7453250294686092181516) (lf 16712130803) (lf 16712130803))) (node (node (lf 10035389081661512728584) (lf 138551552344088) (lf 108858899480644) (lf 10035389081661512728584)) (node (lf 8120639513) (lf 123158724870184) (lf 8120639513) (lf 8120639513)) (node (lf 123709890977997) (lf 122607895248952) (lf 123709890977997) (lf 123709890977997)) (node (lf 139104664395965) (lf 9002758786880050085908) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10537361555) (lf 123158725681248) (lf 10537361555) (lf 10537361555)) (node (lf 127008023060679) (lf 136355548954736) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852597349) (lf 122609640030288) (lf 7852597349) (lf 7852597349)) (node (lf 3195149) (lf 1098959680724205588) (lf 3195149) (lf 3195149)))) (node (node (node (lf 73733) (lf 3162443) (lf 7305739413381651562546) (lf 73733)) (node (lf 1466531) (lf 9150666003643397701648) (lf 1466531) (lf 1466531)) (node (lf 113813078204559) (lf 74773166587912) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 8117396129536604045320) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 3424633) (lf 1098979471933440056) (lf 1155085)) (node (lf 7718002739) (lf 100066027552796) (lf 7718002739) (lf 7718002739)) (node (lf 1108007568553853078) (lf 1004411579695415334) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943288) (lf 9002839847275296391180) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10134659219) (lf 112161125400616) (lf 120952453791812) (lf 10134659219)) (node (lf 138001260044443) (lf 117659421818926) (lf 138001260044443) (lf 138001260044443)) (node (lf 9298167940976811278492) (lf 1044957721713770556) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 974943) (lf 8560090972305744085012) (lf 974943) (lf 974943))) (node (node (lf 51131384569877) (lf 981902379597906006) (lf 51131384569877) (lf 51131384569877)) (node (lf 15570903176) (lf 1080976074177642572) (lf 15570903176) (lf 15570903176)) (node (lf 6912794663) (lf 122609640243282) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 9002812839971183280166) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 891810587452407858) (lf 4765048839)) (node (lf 1035927981531652258) (lf 12482723864) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 62127843418129) (lf 1099000913752653832) (lf 62127843418129) (lf 62127843418129)) (node (lf 140753663541480) (lf 909801896888844296) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 702640716170477700) (lf 3441023) (lf 103359999148092) (lf 702640716170477700)) (node (lf 958521) (lf 7896125283639350624284) (lf 958521) (lf 958521)) (node (lf 104576584825608357357961290) (lf 122606955561002) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058410315186360) (lf 1044912086343778316) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1237015) (lf 14631067738) (lf 990902974870650954) (lf 1237015)) (node (lf 516155) (lf 13691846732) (lf 516155) (lf 516155)) (node (lf 106390194929471084095471648) (lf 127550328922180) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067569) (lf 7453331363877431509012) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914654638221) (lf 1135043458626453624) (lf 103914654638221) (lf 103914654638221)) (node (lf 129207314800843) (lf 1117024662405972080) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196226605860044900) (lf 127550597431391) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178789) (lf 846767996659007526) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79790579942186610048679940) (lf 3473761) (lf 1044932977064869938) (lf 79790579942186610048679940)) (node (lf 1342104577880973322) (lf 117661166649368) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 16309248211) (lf 122604942622732) (lf 16309248211) (lf 16309248211)) (node (lf 9224480056519836713138) (lf 6936642381429482881036) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745239183) (lf 1597464) (lf 990895278289190972) (lf 11745239183)) (node (lf 100617327796375) (lf 1638440) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 97862910869554) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 1044912086343876620) (lf 16846119099) (lf 16846119099))) (node (node (lf 48929945329673) (lf 1116999921649516590) (lf 1098993765584666706) (lf 48929945329673)) (node (lf 1728707) (lf 119860592590926) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 122608834936902) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 7453376399873705295892) (lf 3187075) (lf 3187075))) (node (node (lf 221199) (lf 1080943082922639376) (lf 221199) (lf 221199)) (node (lf 59929625469003) (lf 9150666036628746534988) (lf 59929625469003) (lf 59929625469003)) (node (lf 1925227) (lf 6936642379230459625480) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 7453286339975785627690) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 9002902914162754109482) (lf 1204359)) (node (lf 6509830173) (lf 8265060158517142978576) (lf 6509830173) (lf 6509830173)) (node (lf 14765629580) (lf 122606687084582) (lf 14765629580) (lf 14765629580)) (node (lf 13429788191944845590604) (lf 8560054936911655288840) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5033517067) (lf 3342701) (lf 1098979471933341752) (lf 5033517067)) (node (lf 16040452263) (lf 1135024762163740696) (lf 16040452263) (lf 16040452263)) (node (lf 47834326425623) (lf 1004423673115541524) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880279) (lf 801717704855011340) (lf 16577880279) (lf 16577880279))) (node (node (lf 88520417976457) (lf 878301993364799516) (lf 111056580591684) (lf 88520417976457)) (node (lf 1531963) (lf 1008918473160097832) (lf 1531963) (lf 1531963)) (node (lf 139103053766861) (lf 1099000916973879352) (lf 139103053766861) (lf 139103053766861)) (node (lf 1153060609606779068) (lf 7305676346494193844244) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12550627475) (lf 927853686511222860) (lf 12550627475) (lf 12550627475)) (node (lf 127007486173319) (lf 963880283634581558) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315693637) (lf 122610311200848) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 6789167522324991524902) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630618117) (lf 3408207) (lf 828760193877082162) (lf 4630618117)) (node (lf 1368103) (lf 1116978477548142616) (lf 1368103) (lf 1368103)) (node (lf 999912930287337614) (lf 74773166686216) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974385) (lf 846751501300236296) (lf 1974385) (lf 1974385))) (node (node (lf 81000833945388945089052676) (lf 3539321) (lf 1044936275599753272) (lf 81000833945388945089052676)) (node (lf 1089973376620322978) (lf 117658213859356) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 66526426882073) (lf 122606687289382) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955257345633878072) (lf 846753701128798220) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12013723795) (lf 136350381572136) (lf 134148204101700) (lf 12013723795)) (node (lf 1126003273486385306) (lf 138550143057966) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 778327) (lf 122608834625604) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 828743699860488212) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280084) (lf 1117010366271782998) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 50033081278475) (lf 1080977173689270350) (lf 50033081278475) (lf 50033081278475)) (node (lf 15638257863) (lf 122610311200856) (lf 15638257863) (lf 15638257863)) (node (lf 3375389) (lf 828753596270444582) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3211609) (lf 1044932977064706098) (lf 11208302727)) (node (lf 3825541159) (lf 14362001432) (lf 3825541159) (lf 3825541159)) (node (lf 12396716465226540220432) (lf 1004403881369075724) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8255332435) (lf 1044909887320621064) (lf 8255332435) (lf 8255332435))) (node (node (lf 918820095354028164) (lf 10939924496) (lf 7453376421863937851452) (lf 918820095354028164)) (node (lf 11363716799950966112276) (lf 7896134290838605381660) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 121510733439179) (lf 122606955724842) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 891789697402585100) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 15033983072) (lf 1098989367538319434) (lf 5838921751)) (node (lf 1548449) (lf 15034024032) (lf 1548449) (lf 1548449)) (node (lf 1153045214564941984) (lf 134148203995204) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969249) (lf 8117414150532183326740) (lf 8657969249) (lf 8657969249))) (node (node (lf 121508719730837) (lf 1008885487810838544) (lf 121508719730837) (lf 121508719730837)) (node (lf 8043708269824413548682) (lf 8855365009061525962828) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132506789404873) (lf 134148204101727) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326245) (lf 91266713419814) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740061028098951421956) (lf 3162467) (lf 9003056040948131495986) (lf 9740061028098951421956)) (node (lf 10994736881380318601226) (lf 138551887888408) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 16443482323) (lf 1004396185324437524) (lf 16443482323) (lf 16443482323)) (node (lf 13724936103172250681444) (lf 666609716033650700) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745222791) (lf 13423370264) (lf 945859281747066940) (lf 11745222791)) (node (lf 1107986675685277846) (lf 14630469672) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 53332555816989) (lf 1004423675128807474) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 9002956940865608237068) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 48932092846089) (lf 1080971125167358006) (lf 1099005860212736104) (lf 48932092846089)) (node (lf 1459221259480481796) (lf 138552290541646) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925351) (lf 122609103142986) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 909808494495481876) (lf 3285391) (lf 3285391))) (node (node (lf 778255) (lf 13422952464) (lf 778255) (lf 778255)) (node (lf 59928820162629) (lf 9150593980134220103758) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 9002677715489687502856) (lf 7315742763) (lf 7315742763)) (node (lf 3522863) (lf 6936804527508742930474) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 7748461266753439596586) (lf 548869)) (node (lf 1826977) (lf 123154966773776) (lf 1826977) (lf 1826977)) (node (lf 59929625468997) (lf 9150566962934502342742) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943787) (lf 747672309497905160) (lf 16040943787) (lf 16040943787))) (node (node (lf 900799099506311300) (lf 3506535) (lf 8560136028093227171896) (lf 900799099506311300)) (node (lf 1053944579064422562) (lf 1080976068271767576) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14765670548) (lf 846758100181942292) (lf 14765670548) (lf 14765670548)) (node (lf 16712114405) (lf 6567788564747913576460) (lf 16712114405) (lf 16712114405))) (node (node (lf 44531361898509) (lf 117660831105048) (lf 1098981670956761148) (lf 44531361898509)) (node (lf 3825655833) (lf 109962840096808) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057693) (lf 101161445654584) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419772) (lf 6567788569145960087572) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84628054252200188107194376) (lf 1116999922454822970) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12027664488512300269574) (lf 123159932829786) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925315) (lf 1044946171204460618) (lf 1925315) (lf 1925315)) (node (lf 3457287) (lf 1044916484390387732) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1597579) (lf 3342661) (lf 1044928579018293290) (lf 1597579)) (node (lf 1319069) (lf 9150512881256066826256) (lf 1319069) (lf 1319069)) (node (lf 44535523106831) (lf 122610311200831) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 801715507710803976) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624254603) (lf 3506545) (lf 7748542339243313807416) (lf 13624254603)) (node (lf 1974447) (lf 1080987063388209176) (lf 1974447) (lf 1974447)) (node (lf 135804116164807) (lf 1098959680724000788) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 7305739392490930634764) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1204243) (lf 1008913529384468508) (lf 5906235460) (lf 1204243)) (node (lf 103916399648923) (lf 1008923970718318632) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101304989) (lf 1004413780195098684) (lf 15101304989) (lf 15101304989)) (node (lf 1056879) (lf 6789203541226405904404) (lf 1056879) (lf 1056879))) (node (node (lf 8043618171440365453450) (lf 1117004870861127756) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 8855401025763917086774) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443580645) (lf 134148203995216) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 6789203551122010554406) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 7453331380370105925682) (lf 10000343173)) (node (lf 10847144912193109426215) (lf 113254932480024) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 62127843434573) (lf 990866691188293640) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577380161132323242088) (lf 8560136001704948105224) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321394720907) (lf 3416479) (lf 1044936275868319800) (lf 86321394720907)) (node (lf 3825623061) (lf 138548935098396) (lf 3825623061) (lf 3825623061)) (node (lf 1549304248956297240) (lf 122606687453222) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 141303956283577) (lf 9002857861673805905932) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1220629) (lf 1638595) (lf 9002956972751445442630) (lf 1220629)) (node (lf 68723570860061) (lf 131953610063926) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827023) (lf 14965932100) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 828743701202665492) (lf 2056431) (lf 2056431))) (node (node (lf 103914386186389) (lf 1117012567442522202) (lf 103914386186389) (lf 103914386186389)) (node (lf 99740291233317385788735498) (lf 1117010368754810966) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781927) (lf 134148203995224) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 9002839861568947552294) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3490139) (lf 9002920932959310135346) (lf 13355901063)) (node (lf 57727112241161) (lf 16912449560) (lf 57727112241161) (lf 57727112241161)) (node (lf 12470512453668972421186) (lf 122604942393356) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16443662547) (lf 1098953083654438920) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 927831143100301328) (lf 7748542341442337062972) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 8855401011470265925660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 1099000916034355242) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 909804096448970764) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 16912769148) (lf 1044956066809086032) (lf 14429905047)) (node (lf 1597507) (lf 117661435084876) (lf 1597507) (lf 1597507)) (node (lf 942181) (lf 945864779774967878) (lf 942181) (lf 942181)) (node (lf 17249018097) (lf 909808493555908628) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117414157133615939724) (lf 8264843985735028801552) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 44535388921925) (lf 9298122895628379537484) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803273) (lf 7453115184498247565320) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424553) (lf 1098969576328790054) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 9518817189505810874372) (lf 3359035) (lf 7453331375972059414570) (lf 9518817189505810874372)) (node (lf 1237135) (lf 918844284810657808) (lf 1237135) (lf 1237135)) (node (lf 100344827939109294114947084) (lf 9298239994716249522262) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1126030764498567338) (lf 8560036922513145774088) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1138699) (lf 3309929) (lf 909828284765208632) (lf 1138699)) (node (lf 1433647) (lf 1008919572671741976) (lf 1433647) (lf 1433647)) (node (lf 16376365204) (lf 1004411578487455764) (lf 16376365204) (lf 16376365204)) (node (lf 8121147479) (lf 747674509326467084) (lf 8121147479) (lf 8121147479))) (node (node (lf 82209907356971112272592904) (lf 136350381572120) (lf 9003056046445689634876) (lf 82209907356971112272592904)) (node (lf 66524279136281) (lf 113263120072744) (lf 66524279136281) (lf 66524279136281)) (node (lf 105181121531399715726917660) (lf 101161445752888) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 139105067245789) (lf 747678907372978196) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959644179) (lf 117661167542358) (lf 3959644179) (lf 3959644179)) (node (lf 118211393167559) (lf 131956428636256) (lf 118211393167559) (lf 118211393167559)) (node (lf 8929278100447367282850) (lf 1098989367538212938) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 990873288056700948) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3260743) (lf 1098971775352274986) (lf 1089541)) (node (lf 1843361) (lf 8855446040869469945872) (lf 1843361) (lf 1843361)) (node (lf 100949364644900102929432590) (lf 1004400582565707784) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194287) (lf 7453313342881852227592) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624369291) (lf 3277173) (lf 990893079265935416) (lf 13624369291)) (node (lf 1466419) (lf 1135043453861691416) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 1004403883113906214) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077753) (lf 8117396131735627300876) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570256915) (lf 548904) (lf 134148203872324) (lf 5570256915)) (node (lf 102816351084699) (lf 100067235512366) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832738461) (lf 122608163684412) (lf 14832738461) (lf 14832738461)) (node (lf 1007727) (lf 801722102901522452) (lf 1007727) (lf 1007727))) (node (node (lf 51129505521685) (lf 1008919579315667022) (lf 51129505521685) (lf 51129505521685)) (node (lf 127556839325832) (lf 927853686846767180) (lf 127556839325832) (lf 127556839325832)) (node (lf 7047274567) (lf 1044950569250971730) (lf 7047274567) (lf 7047274567)) (node (lf 3195157) (lf 801731998506172454) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764803079) (lf 3227987) (lf 8560136024794692288562) (lf 4764803079)) (node (lf 127005875364007) (lf 136347495235608) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843434513) (lf 74774039224328) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132188991568) (lf 74772159954952) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 112709673787525) (lf 3359103) (lf 909830483788464188) (lf 112709673787525)) (node (lf 7852154901) (lf 1008916278163537948) (lf 7852154901) (lf 7852154901)) (node (lf 51133398212635) (lf 828755794152849450) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445854497302812360888) (lf 945832893065232396) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537312403) (lf 13826023502) (lf 111057922818122) (lf 10537312403)) (node (lf 139100906021021) (lf 112162668904506) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010280529) (lf 14965997636) (lf 70925010280529) (lf 70925010280529)) (node (lf 1958111) (lf 9002839851673342902292) (lf 1958111) (lf 1958111))) (node (node (lf 88521223348365) (lf 1117015865977405536) (lf 88521223348365) (lf 88521223348365)) (node (lf 129207314784459) (lf 1080987069293920352) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129454243881) (lf 122610311331932) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473695) (lf 846767995316830246) (lf 3473695) (lf 3473695)))) (node (node (node (lf 22541129293831) (lf 3375457) (lf 945853784188928050) (lf 22541129293831)) (node (lf 10920940896786378440712) (lf 1116992771199516696) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14698602707) (lf 1004423672578670604) (lf 14698602707) (lf 14698602707)) (node (lf 16846315731) (lf 1098953083654602760) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 107212852920344) (lf 9002920938456868274236) (lf 5301985295)) (node (lf 101717107859607) (lf 11677319208) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 122607492431922) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 9002920912068589207564) (lf 16846315707) (lf 16846315707))) (node (node (lf 48929945346057) (lf 918841538044854318) (lf 1099005860212703312) (lf 48929945346057)) (node (lf 680003) (lf 136353133035596) (lf 680003) (lf 680003)) (node (lf 942187) (lf 1004423676470984774) (lf 942187) (lf 942187)) (node (lf 2105585) (lf 1044916484390289428) (lf 2105585) (lf 2105585))) (node (node (lf 270351) (lf 918813493921382416) (lf 270351) (lf 270351)) (node (lf 51132458688581) (lf 8855446073854818779212) (lf 51132458688581) (lf 51132458688581)) (node (lf 1117020816129425608) (lf 6124985639985762959368) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3244331) (lf 9003056034351061729318) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 909820588183814186) (lf 1335429)) (node (lf 1318945) (lf 1080973871396290576) (lf 1318945) (lf 1318945)) (node (lf 13758972044) (lf 9298240000213807661152) (lf 13758972044) (lf 13758972044)) (node (lf 110016824881924623630630988) (lf 6936741458422261956616) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5033271307) (lf 3244397) (lf 990893079265837112) (lf 5033271307)) (node (lf 11745452175) (lf 981902372551442456) (lf 11745452175) (lf 11745452175)) (node (lf 48934106587159) (lf 1004418175557320724) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130791) (lf 765688907835981836) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035389081661512712200) (lf 10940022812) (lf 1098987168514752580) (lf 10035389081661512712200)) (node (lf 66524279021593) (lf 131954818023464) (lf 66524279021593) (lf 66524279021593)) (node (lf 14832853197) (lf 1004423675531460664) (lf 14832853197) (lf 14832853197)) (node (lf 1153060609606975708) (lf 6567806583544469602324) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10537361547) (lf 131954818703472) (lf 10537361547) (lf 10537361547)) (node (lf 118210990497927) (lf 138554572243056) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258181) (lf 6376063056) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 1044916484659019796) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 7453313365971596410930) (lf 4630585349)) (node (lf 335877) (lf 9298239956233342550032) (lf 335877) (lf 335877)) (node (lf 131405532717199) (lf 122604673859592) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911023) (lf 8560117987306438590472) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944059559947) (lf 3449251) (lf 945857082723811384) (lf 15944059559947)) (node (lf 133603213631667) (lf 13423050780) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 1004413778718703654) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950812216) (lf 846753700323491852) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10403094675) (lf 117658683621416) (lf 7248478276) (lf 10403094675)) (node (lf 846779546229620890) (lf 123156980039726) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1826911) (lf 122608163848252) (lf 1826911) (lf 1826911)) (node (lf 909407) (lf 801722104780570644) (lf 909407) (lf 909407))) (node (node (lf 51131384569869) (lf 1008923975214694486) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663051) (lf 963883583377424462) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118569510) (lf 1098993765584617535) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3375385) (lf 6936804525309719674918) (lf 3375385) (lf 3375385)))) (node (node (node (lf 79187223900077411688054791) (lf 3424599) (lf 97861904138290) (lf 79187223900077411688054791)) (node (lf 1035923583015338118) (lf 1638424) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62128917192721) (lf 1004384090159480844) (lf 62128917192721) (lf 62128917192721)) (node (lf 1990771) (lf 909801898767892488) (lf 1990771) (lf 1990771))) (node (node (lf 7526974222789667537028) (lf 3506559) (lf 1044938474622844988) (lf 7526974222789667537028)) (node (lf 499733) (lf 8043699236229295472668) (lf 499733) (lf 499733)) (node (lf 104575551798932480008470554) (lf 1004411579963850794) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058410180968632) (lf 76973062258700) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3691192343) (lf 14631329882) (lf 111057922883658) (lf 3691192343)) (node (lf 516151) (lf 13826064462) (lf 516151) (lf 516151)) (node (lf 106390194929471083827036192) (lf 127558314950724) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658067553) (lf 846758099175309332) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506840682637) (lf 9663873040) (lf 121506840682637) (lf 121506840682637)) (node (lf 120410416439435) (lf 7896134317226884448332) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282160193960349040680) (lf 127558314983528) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195173) (lf 9002857875967457067046) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9739988966106397196292) (lf 3490145) (lf 1098976173398622258) (lf 9739988966106397196292)) (node (lf 1342130966965370923) (lf 119860189937688) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 14698569875) (lf 1098955282677751820) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 666609715228344332) (lf 2007157) (lf 2007157))) (node (node (lf 13892722831) (lf 107214061027352) (lf 1044938474622943292) (lf 13892722831)) (node (lf 135801968418983) (lf 13690830888) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 122607492530226) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 76973062357004) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 48932092846101) (lf 918841538581725238) (lf 1098993765584830546) (lf 48932092846101)) (node (lf 1459221259950268482) (lf 123159127523406) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1990885) (lf 1098987168514957382) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 891794095985967124) (lf 3219847) (lf 3219847))) (node (node (lf 778267) (lf 95667175669776) (lf 778267) (lf 778267)) (node (lf 51132458688525) (lf 8265105228598277226574) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449976939) (lf 666607517010395144) (lf 7449976939) (lf 7449976939)) (node (lf 3408175) (lf 801734197529428010) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 909820588586516522) (lf 1335431)) (node (lf 2214797329) (lf 8855355968876922372112) (lf 2214797329) (lf 2214797329)) (node (lf 1695823) (lf 122607492390962) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314358860) (lf 6789203534629336137736) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 80396297311661228071944203) (lf 3285391) (lf 7453376419664914595896) (lf 80396297311661228071944203)) (node (lf 16040452239) (lf 1008926169741606936) (lf 16040452239) (lf 16040452239)) (node (lf 103367511432038939215151174) (lf 1044916484390510612) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880247) (lf 8560090967907697573900) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731940489) (lf 109964250284060) (lf 990902974870536260) (lf 9731940489)) (node (lf 33539064487979) (lf 1080976068271767592) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733389981) (lf 103360468910140) (lf 121510733389981) (lf 121510733389981)) (node (lf 1139548161054572732) (lf 7453250299084138692628) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14698111123) (lf 963882483530252364) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489772093634) (lf 1008916279908368438) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 893029) (lf 127550328922192) (lf 893029) (lf 893029)) (node (lf 3408145) (lf 6936741474914936373286) (lf 3408145) (lf 3408145)))) (node (node (node (lf 172037) (lf 3457359) (lf 8560118010396182773810) (lf 172037)) (node (lf 30239724216359) (lf 1134992876326060056) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998050958) (lf 122604673957896) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856946281) (lf 7453331357280361742344) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887797105876965343236) (lf 3187075) (lf 101162318233656) (lf 9887797105876965343236)) (node (lf 1089971177395601554) (lf 119857237147676) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66526963769369) (lf 1004423674323501094) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905775554793) (lf 7748479264659274694668) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161207443) (lf 11678277678) (lf 909835983628353606) (lf 14161207443)) (node (lf 1126002723126591642) (lf 13423263798) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778319) (lf 111057050353732) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 7305739396888977145876) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280076) (lf 1117010368419266646) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99740291233317385855918146) (lf 1117005970708299854) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15638257831) (lf 127550328922200) (lf 15638257831) (lf 15638257831)) (node (lf 3391773) (lf 828753596807315494) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3277145) (lf 1098976173398458418) (lf 13355786375)) (node (lf 2751782921) (lf 14630469656) (lf 2751782921) (lf 2751782921)) (node (lf 12396716473473078755344) (lf 1004406080392364044) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7718199347) (lf 74774039101448) (lf 7718199347) (lf 7718199347))) (node (node (lf 918820095555379332) (lf 13087408144) (lf 7748524327043827548220) (lf 918820095555379332)) (node (lf 1499191) (lf 8265069172313467502620) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 1004423674591936554) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 891789699281633292) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 16107462768) (lf 120952453791824) (lf 12282159251)) (node (lf 2105533) (lf 16107765872) (lf 2105533) (lf 2105533)) (node (lf 1153045214564941984) (lf 134155384815684) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050873) (lf 8560136008302017871892) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719730829) (lf 1080943082922508304) (lf 121508719730829) (lf 121508719730829)) (node (lf 8634004080183119200394) (lf 8043744298613848326220) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835915977) (lf 134155384815724) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162407) (lf 909818389563260966) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110510650499207) (lf 3195235) (lf 1098976173398786098) (lf 110510650499207)) (node (lf 102816082649227) (lf 927853678659469336) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832787605) (lf 1004400583371014164) (lf 14832787605) (lf 14832787605)) (node (lf 139104933028083) (lf 7748299120674179547148) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706439) (lf 112161125400600) (lf 8560235109484052758588) (lf 13892706439)) (node (lf 1107986675685179542) (lf 15033172008) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 51133398229021) (lf 1044957721042681906) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727329366077) (lf 76973062422540) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 84626873552489231146975240) (lf 1116999922186387510) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11953940561512599404548) (lf 123159664394326) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990887) (lf 1004418179181199434) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 909808495837659156) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 112159850332176) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 44535388872717) (lf 9298167932724164952142) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960523) (lf 6272640657369000624136) (lf 7449960523) (lf 7449960523)) (node (lf 3375413) (lf 828755794488393770) (lf 3375413) (lf 3375413)))))))
set_option maxRecDepth 524288 in
private def p33885 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9528d6c0e706ae18943ae8457243e19343fad1ad0fe94a760738292a53706640f352998c1a02c414552978ea619ec3845295a50e4a3a949c5970bb109d604a8274a52318dc319858e898b124c262528f812a09ea2b0c76d0ac14a2e25e84bb17a13ba6774928b1da60fc4780528b9dd24a2c1f78ed6a51b165c1be528b87ea3ba67768ee9080e3b2a944c5fd012a49a413d9287a3521e4a942c7450e7a1b52941c7550e114a061fb83f3227149fe01e837aa4fb027413d527b8cce121a8f1c40b0b3a17f41b48095007a478a412c86d104949e632986510ea149de41387b590321ed293ac57d0afe1bda8cbc5c9232d10fe2a080f7087d49ce3b8822f06c949c63b2871ca4df18941ac80e7052149b629c875d08ae1552935c36907fa0dee2ce837aa4d3025490052678b361bfc30e5265a4621d7c3a8526386e2151c2a283a6a4c31dc492c525f8d861b2c3a8525d813a09e292dcb6b0c2a2e4a92cc541045e158292bc0f702494956134825f1f71494e2d1859f22794946928912d0b4245c2928c59b0b3a44ba927c14508f50b961ab82e4a49b00dc1bd80770ef31de440f524b806e0dea924c37100c604041d3524785d2465a15cc02d233a0ae417e5245a24e102c7785243814e0f72920c19b032e0f7291fc545233e00b40ca82149433115c2258a18a47b23443fa523b8a7215540dd923990e248de46387bea46b1d7429c8623085e1934919d1ad107548c637386e50b1d48be27e8b6881bf181431d40db81b6004c06f42578462095a916c0a707bd465e1189196a4573b8c896922322313b8e77183f307e23bda771d14f08163b8a72ace4f1cbe0fc472a52298b4e1b242f552278dd2148438e4b3594060a9459a5225831a136a911c3f907e23b32910c6250c99487e312823f05251c862a381010e41487605383e0a437486c89684091ded486e203840d1d9948667799169081644a243bc87910ed485e37181930645485637992138c521d422aec5410a4e15728fbc5430dea1d428f3c5df0d994786342871a83d719cc0a282be83d307a410081eaa17716d402a838a912f097c3f6c23b0f1701e43c0c7d70ef323043c547758aee15ec2c88781217a169c85f90952182478475682d92106479416d91f71e8e0b348f3804903b240f440e882105821dd43bc831d064a1fb444b90090bfa09ec30e808f013a1bf485490bb082203728f2d0bf23ca42528f3d09523ce42fa908c4610909483e08282ac8daf1bac3a846d38dae1cfc369520d8ec21c5a905d1eb0fb1482642a88d10f6d481e1fe90bea40b09b411d52038dfa103430e52018062101408480bea3ff20843218779112e18628fec82910390dde1b48376a3f715c444988bf10f947e6022811f01b147de16d82cd1e8e04e481e437f86d20dfa8fac5fd0c3147ce06a81c5039e08528f8c37b23df18748f6c82123d722c444b51e98c7a0ab28ecc1d5023a03523c0d0bf23d21e0484a8043217e16442bd85790ae6345411d826104da3efc719805d23b2096412b9009053647b47a382cb207a0bd48f7802d028247ac10a51ef8bfa0da42c8857b0aee005402282c11d5a0c74205809523c5476e8ed87eca3db15ec2bc8047005a04dc8f5c123010547662bd857304c247623c0d09500860da485f859123d60dec85f808f0036425402185910af615cc40e88250eea1e043f687db047609847df8257052a0a3c4289008a3d70fc420590a9014e3ab28f4c7db0f02209484a91e780860da42c8837f23cb0ff485651e1807643042c8857b0aee0da420585a923c20b6c81e8f4705b204e41609083063a0c9480480950bfa478e13d87ed0eea20741bf51e18b4e477e16690c0a3bb1a940b382fc906b20d48edc8bf103947667df829504ad475e01e91d58b4a08ea8e9c6710dea0b028e8c6a502ce12ca8e7c21d03fe154c3e488d110dd1e7e074861d0c321d542278709022a2314463879e8f67227c3d951cd83fe218c46387caa39720d445f8792a3931afc3628750a38f056434781850d7647163dd88791175470e1ab81570d220b9c35d880511a222ca8e0c6e909e1023605280d481170234008808aa37f15042b051b986e646e230fc5bf05de019412c461b8c3e159430d51bd826e054a8ddc5fb07ea18728dcc60d01620f7a8dbc5690bad46d60528295051146ce0a98023026e048406a4137826e04d410a47218c7210fa38fc71f0e7a1c828d8c0670059464611a91908fc7151c21f47858f0a1f8a418c86d106146be14a82aca35b234445051ab917e20d2414c775105146a645f87eca34f000c428c5fd04f11df63be8850911716bc1c447778eee222a415c77710551f7e45f87de8fdf22c43f74007800e001423551a58cfa130c35d51a3822e468643a87a3914a1e8a8cfc16102ca00b28cec16302be00b28cdc6e9033613c28ccc0e70229465e0348258a32b150c1e4843ea32704e415f5191827219a415f4bf1840608240f34be595122fc425d8be4a31f065c0cd83e0a19f102c86751898332065c8c4518b840a082c0f3518785b24312818d187231640c28bfd17f05a20b14824518d9d360b34763518b85aa0b14829518785a2461a818d1872061462609c802d0b160b028c3c2d90592410a818d031059a422a8c2cbb308ae283a8c1cbcf08a6285a8c0c451088e2eea8bfd039059242021bcc36906f1) (ReplayFast.packedGroup 6 0x188c97a53298092035a983c6150eaa14240c686dd07721c2c98384daa64f06942795325a46e1f2a466c7c711994c8e3418716a643064c26d531f8a5e107298ec5bf26314c6e1e48412a633017412b524da49a155298bc5bf04ad4c560ac8184a4b31db492c53138a524c46114855aa61f082c092530d831a140436e84daa61709b472f53098452149c2ad53079032232a982c0e90c460454136864ca6070f24390530187020eb297fc22d25fb148c2af52fb8792193e0d286f509e5192632787270c914be611691be8a5714ac97552f78d121c5a97ac0e908594bce3d18114a5e3169c2f752ef814e03720dfc1bf24721552976d2e30aad4bae114855ea5d3489404352e78c461932972c55525c721dc453529d90761e72946c62705254a062df92a6a4ff04543d3864ca4bb1df4411524d8e16492e4438870a47749b491ad1a10229489602c805b0429488e3bf87c8a347115c8d1926ca43707fc44052198226192c3d3c7a71151484e3168440a407011406a91f38036020a8f8c62d0ca9479e1c784b4a3c303a408a51d98eae473e2838552a38f051433982c0a36701248d951c3809247ca8dac539239d46261b491f091b3087491d48d786d2493244bc035112d235625e91c691a70c3c8e148d18b36480a467d21b2431231e2259234918b08d48c448c187f24a0245fc40b24fd22de01b928c8dcf1b9c90948b186b24a721bdc36906f522be1b4924a915b180c92e48ab8a764892445c36b111522961f59222914701148ec48798d2e479a436c75f23c1219e11991b485230d6414843c786da0f1a2aac5390aa90e161b5838487170dac1c542e786ae0b9a149c35905250f0e1b683c285c70d5c171432186aa0c8240dc04106f111ae1b7846a870f0dac1c3438986d60e221c6c36b0719119e1b7846688d30dbc23444d78a76135a26dc53b09b510b629f842c89ab14ec26a47a990361ea240bc81b102d203640d880c8ffb206c3fe47eb90361faa3d3c81b0f4d07fe43c81fe826721e409947c590f21f12420c8791081206643c88668f4b21e43d247bb90f21eea007c819001d1f7640c87dc8f3720643cd478f90321e3a3bfc86d0efd1e66436879880af229402b489f914a228a41fc8a5107d1fa645287e88fa722dc3e945b7916e16da401c8b71005215e45b88568f07231c3c14887918e2312431c8c710c520e646388389023231c4084801918e200243ec8d110f91e1e468878690c32344430485591a2215241dc8d11075203e468880e900b23444024885913e22ba435c89f10d5217e44f885e908f22c44234837916220da3cbc8b10f2d2176460885c908b230442247cf917e1f3a3b9c8bf0ee5212e45f884a8e77236439d488391a61cea440c8d70e7521fe46a873a90fb233c39d4661915a19823e9c8ab0cc116de44285b68fa3221c2db457190fe15c23e7c87d0ae11f3644185708f9322042b841ff8fa207fa3d5c7cf03fd1ea63e981fe8f231f340ff47878f9207fa099c7ab02651e0e3d48132813f1e4404f40578f0e015a007c783001d1dfe3bf800e8ef71dec00747738ee6003a3dfc21d0a72155443888c70f7e062c0de88c50dbe1c2443788d1101e0b3c19152e1883a0f82191c3550645136629d84d8893f14f424f44a38a7a128a250c53d0941129629e84a4886314fc218442f8a7e10ba1e0c36d07810f161b683c4877f0db41df446d86de11b22a9c5390aa5154629c8550a5a308cc96851c18a8647022b0c5410ac14aa63a392a8a54f08c495352b184664ac2923c5c9248d49b6111926ca4fb180c93e524186e64902921c3732485493e339924ea43b0dcc90e455d845215728e9c23523a5485e1aa9216a45b0dcc91650bb86d642ea8cdc5212335110e2a38442850b08cc142428984660a22143c233050d13b62a184ec87c70dcc1f143dd86e60f721edc37307b5464e11a9192887b151c21e443b8a8e10ea220c54708810966118825884ab08c412a425b8462096a145c23305150aee11a82ba857f08d415f447b86ea11ea129c23104a50e961b883a4896f151425b44b58a8a12d2259c54509650b0e11a82c2857b08d415e42c1846a0b02146c23305190e9e1b883a687470dc41d1439f86e20e7a1d0c37107410f7e1b983de87c30dcc1f044af8a8a12ba258c545096113d62a184f489e3150c27844ef8a8613ba279c54309e5463e1b9918e8ab715042ad45598a8215622afc5410abd03f61b880fca53308cc94c51d18a8a47420f5c23503d5187e118861ea5bf011c9558152a5bb169c34552db83064b6643987b9916e1ee23e5c7cb03fd4b5e020837ca5ab169c2f592d38afe1a2a3f3c8b70fcd216643c8858900f22dc40352d1852e02a414447e5a47a1f92967c05d00d20ec207ec0690b920e9a07cc0fd01f200b21bec36906f928662288a18a59b112c5bd52cb8dd2148438d52c9843a21ec0de87c790361f1a963c6eb06714b1614083388aaf14e42ab52c38b7e17ba960c62b0c52163a95fc873116b22dc45a52bd8b7e17aa95dc05d2573011c0414eef87e2102c77752b78e7e1d1438b52b586ea122a959c5450d420e5425a52b186e618342c752af809202323f9c8190fe54ab600c802101054aae00e8082a5531d0438e52a780ba0962952c5c70b861d42951c6eb0675484e3b09212a5431d941b2478d90da1e3294fc2310b7e)) (q (ReplayFast.packedGroup 6 0x4f62a57c5af0bb152b61fc83c2a9570ba415f53fd8d4a4ff2a54c39f074e017c1da54a7807600d46f254a5a4ba0dfaa51c1310cbe11b2a50c3f10bf61872a25c4112895527e04e877f1159527600a802301b1526e00d80d8a933005401180d6a92f0dfc8f68618a92b0df4a49d25d08d5524600a802301b9523e29e846aa433185490c48d18bfa2342a46c4cb0789522e2d7804f0bae01e42278388a417482c30c54898b5e521e32185d6a90b030c28091baa90716bc2eb533d8b2616bc32185d7267a1862a1ed43d0fe21e64a1f54818ef20df2a3fc03706fa1de403c547d905220741be547b8f1e01eaa3cd1db06fd51de8d4827a8f23201c3c8547582b24fdca39d1c5030551c6027807aa8df1614345546d857a0aec2bf801d04b551ae04a80bea6e34dc411d54698c1a02c4146546787d61862a32d3570bad2a06a308be127e62a02a31c603078551862488be5097212f45425355a6aa202aa2fc4bf180951763be882ea8b712ec60947818f0208eaa2cc53f01de07fa9f3d3e71776112450a54578b9201a412d54558bce1b32a29c01b01ad5146134944f82fa01eaa26c5af0709512e26e921ca893017c1d25447813a180c1e25445812e030aa21c1450ce60b0aa20d439017d50fe04a80c2a87b0c7ca1dc5fd251d50e63cb87d8a86f16bca1ac04f071550ce2d79292a863010ca05542f8cbe04c4235542d80ba094a50bc6250c95128e25e84a29423285c5088bbb089e2852508c4570896284250bca17177a11345e7533b80860ddc99d823aa6b719c49ad542b8dbe1c2aa14cf4305b642d2a13c20909e94d76077935c903321dc40c855503da136a9ddc4fb0dba1d5c10e934b06924eea9e5c22301d24f2c2ab542581a208940f35423809a00dc03d877906f146c610a813f236150861c085cd075d507e0d286f509e150763af86850da14ef63ab93bca83703c4079802ca5d7149c3b492eaa833062c36f8322845f08bc2ad54178d460c02a0ac75709f61552a09c769237d4dd6111844d26e95046349815d05cd128e0ac868f0945503e4038812a81b112c52d540b8b4a0df2608c4bf09763042a04c89f0f852f5692d8b8e977f2f542258bbea80f12fc25c84af14e9456e187915aa80b0c3c0ab869105cd500e53c9401a5162f0a5c6d3ff171a13f456353ff89f6141c55f52e78ba64b9a9fec167096d4d061109340a49b1b7492653fb844206129fcca7b178e12fc53a4a7b897212ec53d53f78d1e1ada9fac15702b22d0a8adc157278d447e77488c1223e102c8ad53f3897e2f9209fc143027e08529f8caaf09722a728abd1571dfe0fcc89b53ef88de12ba9f6c1e72536065c14553c78eb6088425f9340a713066410a4c1583320cf2600c52f01a6107251ac52f267e4f1c0164a31851218c49c44a27944e305451a844d1801289e5138457089e2ff2513ca310896289a9f5c639020211029f4d3e917294ec60ae93b0a7d32e4422b8a0aa6431b8c99053e7888a114c50853ad83324a8a993d3ad034a4c9c19e534f8a5a4c6a2f9c21b0eaa02e49a745f18be215cc2f953e38172086c22993e2a7cb03a410d844d27c74d2c8d0d1a102254f860ae869303fe202c172536ba6d6044a9efc2230a7204543ce87a30f0e21d40b58556a7bb011406a53db88de12ca9ecc04d04954f5e23b8486a7ab182c14553d3829608640de53d18f76202a3e2c7c503794f3e0238084a79b057c17c53cb885a4f2641f8874a78f06540a781e2a78b0ac490b53c385620c8a925d24b25054f0609c82baa77f059c25a53bd8aa64eee9258708a773203439d524d8eae49321e8c3d1276f11bc3a284f0a76b0dd41b984eea76707e408a53b18d260b921e8c46f09de12cc1e8919ea75f21bc2aa53ad87a2068c27953ab803a054a9d4c3c925f54e969d28184a74f1ea442152fb8e7a1d04279881584161f8a408c51725f51f163e288148fef20443fb53a58f721e429d1d32503794e8602480d48f7f141c3df523580e648d29cfc46f23a14e7601e837f273702fc9ccc79b104d1dfe3bf87f0831305240c453978eee207a9cac0d108394e460f4918b03ce4e44092539380fe00b29c8c04700fe4dba9c7c047244a00b29c6c047271748940414fd1a496154a722ce4504be3f429c4c60d0fc54e1e11685608ec7118424545598ec615629c2c76d0ab14e0e3b892f8a703465c1d952fd845e1dc497e532785120a143069326a69b188c074934d08594dfe3b0871ca6fb0e3c1d5537b9cba09847045379845e4bf29bbc86310e108a61148529268d4dd60748112a6e714b420e5371a6760df29a7c615269d48fe066923ea6df06540cb802ca6db066c0f3536b8f461eaa9b4c86310794d9e0ca814f03c9061e2ab92d9030d4d9639f87450e394d8e3cd889ca5974b2c24081e4a6c31a743a8535f87724d76313842ca6b719b43a85359844e4a6a9abc7770fad4d5643b8556a6a7182c14653518de60cf29a7c0e70c4a48629a6d29d02254d2e28387570aa94d2643a889f0f4621bc91e80e70c4a4884458826702294d1e3b6855e8a571d8c29553458eee1e529a1d2ed0c954d062ab92d903094cfe069815103c54cf63bb8894a6771f744135339a342155a99bd23d0f394cd637183b909b54cce8ce82fea66303bc217532f8dea13d20c4c18903794cb623784f4a6571a4c0ae84a4a5eb) (ReplayFast.packedGroup 6 0x91c614854508d24fc4a7c8c0f02962b92a7cc5450a8e052c56e4c0f8256212c23485450a6e108c2258c0ea7e7355c2d9848319420104a7c837c848b16cc2a185471986541c40e884b048a4fcca848481009236c42498d712a2e054aa84c4f70a8a150ca8453f3848e091425d8cc32a0e208c43584f70a8a150c0d4851127e65426650848706ea493c1658cfea7e7076469a87031bad09166619507103a212c122804927e6054c0ec9508a7e716cc2408db1024e04e49f955099bae13dc3a487430a8a34d438e87031709541e6ab837729f316746eb4cc39aae0f941f79506848b150c27b84870a8a16cc333847b004632841ba924f19fe04a46ab804106d208442a0874d0a8e36842a58bf7178630141d580fd2952330c180857d174a0f8c6c483bd0ee60914593545f91923622a2dc0550b6a0e229f9ccff0cbe11aa211c6dd0eae12ec110884b06de04ac0b5846b2a3a196c3d4887b0e76108ca0a53a39986011c12f8c4c8b67355c2d983e529f253f46c445b38b66355a556c5410a8a4e8a3bdc77d0ef52aa641b94ac8b67010c55684610b662aa29f8c4d303263624464841119c2375c8f18c709bb708843ad855315db4afc35d4aa995522ab423084851bb619ec57653a3a7e62f82576c2470a8215146e084bd097e2f842968c0c955332846ed8aad0cb22aa42d0837f1046221440e884b06d2091c61487430a8214dc3a685470cfa546c6e58dd70dfe34d40ee8dc10d9a4fc4093846b02b212ec5fe8aed2a3a08640c693a2a7e30b5468c85a102a6011c62682cd19fe4cec12f831b05d2330a556c5450a8636c41ba924f19fe0b346ed4aa9848e1d0c2a085450e9a150c6e086cd1552516c6034aa98a8215142a184bd28bd2a960ac822109761d5c96d855295430c5c46a484f87e217ec427877d106e208c1e2800306f52a6e02f9262952b54642424a9387e60dfa546c5450a86151c1ee83db00462a1e2c2847a950b15142a38dc12952542251ec31d06a5244e24187189193150c2a387b3816218341f147278cd20b022d9c1470915091e1238dc08857006c06a42479226542c297872709ee2a6c61487430a6e1d341238ddb2a1a1b3436e8a7f0b661d5c25c8a3d1222063410e83490f6636c42458497092a051c0de87bd10c21e1c43e842b09b51ece2a28543249e11fc67f82cf194116ce1238ddb0e9a1d0c36687270df2150455442479aae244ca8583e50e4e13dc54d8c290a82151429b85430a8e19dc241847d194236c40958493092a35c407e8cc30f66206c40e8827104620843ef879b10be47ac1a48a85151e2a7c26386dd0ea64a5c46488c3116a21f435a86270b660c4c1848246950b355c020891307ca542c2a285430a8e2a146c484111b4252a46eb8c710afa16741f180b119c217f4a3584570c312a162a385451aae0da454d874f0e86150c6d086552952375c2d5859d0bf61f3c2318a8d08962a823d9c041029a1ecc411881a94ff15042a38a928e4f1c9c489c9131b4128fea7c83f11b11244e3a787430a8219544898a3f150a111c5534a3f888a112c54349138a82151c5478a7f08a22a42393d50f19420f946eb950b09ee2a6c61485410a6e150c2a3852d0a5e2a944898a95155628fc0c6821d27e211f46ab8db11b8201041bd812b0926125c40e951d0f0e1eac437883f155a10bc3938554955b15045558547152a1d3c3a1844b0caa2ab2a8ec0eb01da1dca9f8d50b0a5a1d0c3a686cd0a822aac2a293f11b81543ea8587430a8215143a6852d09062aac6e086cd27e12a4e54784b9152554362a08543153e2a6c3a1874d1b821b34a87550baa1a542c6e58541155637042a58da0aa1b54346e5551b8dfa375aa86c5412a1a13ec530550d8a86297aa85d50b19420b2c67f950d2a3315142a194ecaa1b121ca85cdcb1536150c2a3950b2a2a12046eb8dc11b62355c2cf8493080e010c1bf8d71103a543442595178046007409c926319fe15f4a5183e309963622a8ac7490e861c5aa89c4fd15055446204837eaa1f12e4551550d8a8e151407e8cc302a601240238c71189a1024a11c25f28452aa6555867b1551542e3a4874306a21c72a84c4931ae1541ea7c8d88a9e715142a18541180a151c5fb8be1248653caa82c21d2a0753d42aa5277a4ee0532a80c4c329ff217440f54fd87ce3682a7dc1db01b553e62a18547248631c4510c40b1bad286e2a085450a8e53e45158a1b088a2882a7cc5450a8e53e4226845317ad53e62a085450a8e2fdc2248be0a9ef1d7422b926d29eb4b8c3264a9b8a8215142a38a8b153253d454d844b1b4153d63a787430ca953ce1dc8d88a8031aa42a08545097e5002a78c3ab011153be09d847aa9db0dd492754eb98c603f462c470d8eae1c32a74c6f5034a0cf2a73c5fb29cb1674a4b54e38ece1b5236bc7610dad53869cb85d684cb165c35982650bb14c3e100930ea9bf08b4a0954dd80aa0922a6dc5bf2969536614a8256a91b025c1fb948ca9af0b3416d8df0a9ab16f41d154d38b0a0a2aa68c7670d9a533e3a58654a99b11ac005838aa3f747eca5e54cb8d5a1302a64c6e909d9531e14a94c58512530e2be8256a98318341f054bfa6ae08eaa5ec4050c861862a5dc09707f202faa33c5fb0c86519aa5cc325058152b604b85fb295952de2d7804f071152d61748258a9671bac38c54b18b62))) (q (q (ReplayFast.packedGroup 6 0xb6469a86591ac217442e78bf49ac3164c3e791fb103a355e1bf8d469a6b11fc696835b1a25349e2c98da914fe519c2108893235652b268cc12d09060fda650c4831b220b64693835b1b220b5468646178076091430b8c511942209c3ee8cff8b32481230bc6171b1933ce2cc823a994309146ad85971941185e02382450e8615042a2874d19e600740a984830a5e356c6ef86cd1b8a0fcc30b4cf3848a011c04b8083020a36941f680bf0f36209c6ad859706fd33862a28547009e01345414cc385fa094a650ca9306fe0ffc6be4be5a7320dfa30bc6ad17c90fde1fb8c8c88cb1dcc23287ce87ef091464883f3007a165c1bf83f70df2329441091eb07e6165c2fd86170c8632525ebc4170a690fde64883f7194a04b4648824507e600f42cb837f103a46ac04b83c3104e1e6c05a874f0e8615042a18655192a105c321853517ae2fba1fbc5fb194904b609683f7091d31c62a285470b6216bc63d80fd191d2b4656884fd17a11abe63886af0d5a3452638cdc90d663472626c5410a8a2f4453d8bc698274e9c2164c078ade15a4a664bd78352113405e4ae9889a03a4111933902292a8e2a285470b6216bc510ccb301fa34f2400c381075d0fde1fb812d048a1d0c3a686cd100228846a04a9584c21762510cd5f1a9e1ab42a285431442132c6a58375249e0b346774a218a8215142a18c07182612ec55148018e9a04b43a186cd07ee091451088010d5a0b3454a8cfa90032ba44004a9f8a8a151c65e80fd1ad528861228a210b6216bc53f4a21848a372401e85972a2220748d58d911442209c3c7882906d21d343a186cd1002121451f857f17ae0e043e78a9f19960eaca008c2118aa30a613694709843011c5fcc05d01112a7e2a085432176516c25c84bd07762a7a5ebc5450a8e52a46bc4ae98b2e15ac2d885af14fe00f42a285472a22208c442867d0dfa2a0e66380fd1ae929fe2a28547199603f46bc4801881200f42cb8369016a150c4008d911b92544440e91ab14421f3c53f841517d529fe2a085450a8e0eec5fe8bf9097629fa51fc5450a8653ba510c5450a8615bc32b948d29de36ea400c03d0b2e54444118885090a165c2a2854306ea493c09d847b0cae19f437e82cd1a010fde09685450a86374c1fb8dad06ea493c1668cfc87ef4844096c12d193a32441fb8ca48f3f132ca5143f7812e0fdc12285930bf6323401e837f103a209c41091ab0f3647ac40045b38cd2134e09c82c0825b120405a85410a8a150c20d85b3025a353c6a58d411aa6132c46084d2825b09145108d851b5a025c2058369117e20748d585fb078a1344a56882123d6209c3cd803d0b2619dc096933b2976030c1a0826d04361e7a510c369117e20848f588270f3620748d5840b007a09142c985450a8e28846bf8d812676098465b80fd16ce124c6b04a21812e17ec400c3c5012e52122d9c0b5083615042a285431b1a373c6e28db51ab60fcc26584d397be2fa425d8a82825b00ec2cc881d104e46ac425879b0fba08ec135826104da16cc1f98097018602fc08284d31a6634b4265812c8b67349c16485b2825b19dca51812d0b6732dc6868cf3048f0ba48c8412da9460fcc04b83c101860f1405f856f020a086c074846d025a04bc12384d3836e312495d8cbe848f14dc61082dd10021f2a122ca3f1aae0914638803d0b66091c2d284d3035228846508481090636c46e58cc32a224cec40e884b294633fc18891910272346417493a302a52886269814b048d134e6ab85a5048a31c401e8bd7194228846e584d32a21288651f8d57048a31c401e85b3048e15042a1847d1b623704095837d103a212c23484bb15d214bc5108be889a709145eb8dcb198632846ab8c71007a209c3cd84d30186338404b945e97af28fc6ab824518e200f42d982470902120c6d88dcb1b82330c1bc881d104e208c425879b10d6030c286800d097611a251fc5b317ae372c6e08247090632840bb8d19048a31c451f81b106b634d251fcd57048a31c401e8a3f07e60de4413879b2889303e00a92aa97af28fc2d985450a86132c6d88375249e120467f82cb194128fe6ab824518e200f42d98d891192338404a8a3f1b62120423e8a8d1942372c1f281b306f22a16413879b018528fe1228c711b12232467080951aae00f41b485b3048e30a429b8a3f1b96120c6508dc102e205ac0958dd708160dec40e88270ee61e6c04a803d23c6030c05f81930dc622ac07291cc947f091463888c919c202546ab803d19860de4413879b1bae16742fe80c30a024622269ccc3048a31c46ab803d036650fa211d43f27320dea122cdc11aae150c2a382451b962a1429792431b1253f41228dcb150a14bc51f94f30a8e150c9218d890a62355c2d984831942010423e8db1048e30a42a285372a0e2f7c5f38bd7103a134c2114a3f8a8e150c1228dcb150a14bc9218d89048e16cc2418ca102ea31346ab804108fa36c41b485410976124c6b88dd700be498c2ce8a3f0bf616ac1be8be9103a118c3e74a85848a372c6ab85b3048e15046eb8a850d0a14b451f946115592a162d98247048a372c2418ca11aae4fcc40e8dd70b3a11f46d883690e9e1d0c2a085430a6a10446c48da10caa17ec60784bb150a16ac3e7846302962ba2607c5430a8214d46ab93f3103a212c2d98483194211f46d8812b0082) (ReplayFast.packedGroup 6 0x124c4c6898f06fa2074414884b180e0e2c3e7804b0cb2197c6658ca519591ac602185971b422a6c60e836b0ada15042a285370a8e0df440e88271046207c414884b0f6a217c3bb8da9197e36c46b08cbb092611ac2348bb717860e2c32d86e12a3a014c65c81ff829a1314358818d043a07fc3c3888110de10942aa4d618a8a150c1ba924f08fa35826d8c5450a8604ac0948cbb29da32b265ccda1153615b42a085450a8e1734a0085d51b622edc5e1844b197136c63a185410e9a124c9458cbb08fa1b326d4c0431536165c1be881d1052051c6d0856d0a821514103820d0a8613dc6d48bc117860e2c27c84fd0096013c5d88acb185a078c06980d1010936a654d85450a86124c65d8375249e0b2c6564da1953636261c08d7e9aeb008c00a80d49ae300041be4d61995a0b3c6654d5799961ab465e4d358e92083402e82e9296a094c2bf82bd06b6349a695c2d305ae34841ad8d089a4f0a5419e4ce1854a094a65bc44716452a6e2a285430b9a32dc5fa8a9b1a4e0dd492784811a560b3453f4cc7869e1c6a54dc36f14422a6c673826d0b3215b42a28547116e207c3bb8cc701fa35d4a438d64998f2a6c673826d0b3215b46639487197128862a28547144132de2a2854705a633941ad82d71a692a6e54d8cb71a4a35c41698d60996f2a6c16b8d70953717346ab8bf50a8e151407e8cb30b2e01041be8cb9104247ac41387dd153615f465b8ce105ae32c48eb826b1ac30d6c6724cb78b2e324465b9467198d355e2a3854501fa32e46598a9b0afa17340a380bb19c2331c648804307fa190ca738cb6996b07649d04a9b9b1234ac6b08ce5153632d42b685cd0b3209ac6ab82d517ea29fc2418d3d1ade35d40218407153e1acc0964d9185fa09626c4ca9b059635c26bfc5cd075535c665a85cd01762fd464a8ce08adb17342d585b10b5e15b46738a9b196a35c45fa83ab1841358654d8d609ae316c42d7856d19ce16ac65a8d5785960b4c6958d5719c915b6136856c9ad311ec2454aa385d20afc00e94b48adb158c01a856d0fb608ea2b6c56d104a22dc5514d2b8a8a151c6954d61996a355e02e94b49a6b349407e8cb09a5733c407e8cac9a4f15142a38cbb01fa35a268cc0450111339e2a28547187203f46164ce58a8a151c68580fd195d33862a2854729d5336e3ef878899a70b7c18d4ccd814a0a22661c11f010532960248749041a04e42d9802d014a0cf40ec81529943017c1d54c95823e4aea5facbf5194931f617482bc97eb31f45fa4c918a86151c05383e298fb17ec2fe8c91119231f262bc35b19052fd605d8c57048a32342cc85430a8e010c5fa8c9124860f9464a8c71a3fe0dfa5fac59900860fc41bf882123d6519c64a4a838446468a3ccc4cb1a191abe2268b7c8c2f1bf433e412da5264e5c1bf40bb825a0dcc12285450a86185c3578ca50f3202ec6da924f1a0212041668dde8f3315142a385b10b5e2a0a05dc03b01763144670826d19fe1f6c3c680790212369205dc5430a8e166405d87990bea0f6c1f2803b18e208ec3ed882517e931c61f2803b0b32098466392bb020a51ac3cd882717eb0dfc6ad40bb812a00ec2cc85430a8e1e4c3ea823b19fe09846288cc7008e4aec082946b01760f940d483dd151b008c0a9479986de46a43e7928f0cbe196418e8d010b66377a357c617048a16642fe86af18e22a3464b8c95048a1d3c3a186550f31225e0268896951b1abc30b812d048a0dcc2a28543249e2a3463f83e5191a31c401d859906d20dfc2fe881d23521f3c15a943a8f330dbc2a285430c8647ec5c0846317111abe30b812d0d5e1e6244dc8270f3651aa3ccc5430a8e0f6c2be83dd0046006c00982450f3210142058d468f3317f401d85990f321f6c3ec882523d62fd23ccc5fd0076166411d8cff04c2328444d8799287e06a40a94ca1a97a30fc65c8257054a4aea357c6170bfa00ec122859907ca1abc0d4943f0f36209c44e8bf5a97a355a357c3e50c2e17f4096803b048a16645fa86af287e1e6c3cc889d0fb652f411d826b194234aa357c12d0d5e185a650c35b1a211abe5fa85fd007609142cc874f0e8633346508655090609143a1874d06b61b3c3578b950c8636a416a8d1099430f942fe8599198652f430e8ca11b39330e2fe8095007616643a482110e861d34449889d23521f74a1d8279047633fc18e828f04d609841a9835b0e2e32bc61885b300ba330a666c3e51a563484a5e91ed06fd32862a085430a024ffc5c34bf587ca23243a4820d06820cf401d82450e9e1d0c32a8bf515860b64a1e86431b5216cc67b4bf58bfa16640db8bf5297a499c6ce84831b512fd644991a9068650ea30bc12d119209143a787490e86083463e8ce50c2e2fd419e8cd30caa336c3218ac306862d4a5fac8c919ca2fd412285991192335499d826b06b6334230bc03b0b3223242a18547035232840ee835b19be3344206826b0c2e08ea650c8c90e92083419e8cd305b20b2467385b319992fd62058cd48c2f1f6c3ec879923d6030c04783e30bea52f466d45d18272054a2e7c42128b50fde9cb837c86db2a141bf412d825a0fdc6508d190e9a1d0c36686170bf600ec122859308fe173c1b687d50fb620945498d4b1abe2a8c32c87ce8b9f091430b8593007608ec130826b07f217ec1b680b50e9e1d0c32a8d27082e)) (q (ReplayFast.packedGroup 6 0x4d0297bd4e106fd4b862bb857305d252d400e82c2825b165c09652d7897a51d2962c53d27c1061e1108186a55714cc9ca51898c0a4b8215cc58b0571185e2ce91888b37166c30b52938b2652f2945c3f129cd493627d924ca4cf11349e552638dea4c9a2f9c4550be51efe1a287be977316745dc4bd182822f42483c21d120d493e08f93dca43f00ec11d4a93807a2a4a908c59725ad09962d88264a40b1674a5051ff8b26519a8fdc35928b14736077935ea347064c99a519b8a5e4cfa6efc52d25ed375e1ac921e9b9716941bb4cff806a33fa6e0c267296136c602194a69b5b0d1ca0c4da9843a4d2a6d0c6f3258922fe1b488be916f0da445b4d958a86466a6bfc597115d358658c844d1639214604a88509aaf16841be4d4789ba0f8269ac225272134ae1e68cfd81f610f267bc6a5277d32e62dc85bb0ea131a62df94d89853146c6144c5b8d220b92628c555279210ba614c46f18492ee61f8837694272f24509844d177130960cd84f0984718141f14c1f80c6085260dc2d705923cca5f3c22501e608525efcbdf05960b6c8364bdf9f160b347974bd1841a2f1e9ad82c0939b151c07b8214920f13f42a94905920a241c2c746e189721b824dec9bd097627325e2c5390a7a302a16ec2b105b92f06318858e977f1d1c3f14bb781d2113c311842e95cf02bc27283e095c702941454add8e821d1c38b4ad58ebe1b32565c18b06861d6c10e84fd0aa621cc4378871116a203c91b86bd242e0b3c0de4aad844a034492b4a9b844e0d9253dcadd08962b9a53ac21d037929ce111844d28291b863ad93f68d5715042a18bc9159a141c5e6449d9b9e10146ce40b78a8a150c28284fd17bd014e2a085450a862b5457184f915c9014654d836b0ada150c2a385cd1972165c02880bb17ea120402980b718d637146d58cfb0086197c24e87cf103a0dfc1f283f12486360224ec5f50bf632446c040b780a617340288bf5090202ec65c8597153602dc62d8c690cbe04c42498043292902de02985cd00a22fd42408a9b19720e041d585cd17ea02dc54d86b118421272263c4930cbe04c4a49449d8b2e010c1be881d104e212c3c78c29188630bc0ffc493285d02de2cb8a9b0d6202dca008c2103fe223c412804306f907fe2cb856d28661754628864304da30fa05bca9b0d620e042e68d4680a72a6c1c085cd197201445fa84810d6246441748d7f0e9a17343a186d50b2e014c6e28d15008609ac6cc8bb724d5014e3a787430a8215142a385cd0caa014c3598bc717a22efc2498d9480a71d3c3a185cd0caa15146898d1b1a22124c3218bc480a332e454d83810b9a014453a83ab00a654642cb804106fa207c3bb882310be2a6c1c0856d016e131426385d51b2a151c094c44b16ad02dea8c85410e9a29ca029ca9b0702173453a83ab00a202dc65c859700820df4411885f104e1ed440e81290d62017454d82cb00a633da094c127093a04a2029cc1f109620a41b5856d0a8a14dc2a1814d14f633e424984c5070a0e2c2618bc108d61aaca8e80530a961b840ff4a7b88fa127467e80150366021c08f8c5a94eb196c35880b705a634d468a4a73a80e29e2094c12b025233e224ec5450a8610b6333847a80a31ac405b8a9b070215142a185cd00a2199c23d801500ba53c2028ccb90b2e01041be881f0eee0144216856d0baa175c18b8d1506b60b5c697442d80a236643218dc480a302dc65c8a9b0d620e042a085cd093a014425d84931b5a301c63483ab1b2a0ffc0a58bb30a5e2b3a028c49d0d6202dc02e8cb915360e042a085450b9a01441d58bc280a3051c2cb804106fa207c3bb8171103a20a42b6838507160144243836b0a8a150c2e684bf0baa188c225875d0aaa21bc438883b110e10b453a808917820114539852f02962b2a53ac381075529ce33b85410a8a081c106854307760ee43e786e1155a1a145f3853525060d040f0449d828e0ef627b8486816f051c05b83bd09ee121c2a2854306ea493c24e865b859633ea24ec5430a8a0dd49278175059630ba1dec0b7077a11f46de817518910ef605b8a9b070217341d88cb90b2e01041be881f0eee209c3c7881d109620a42a08545093a05d4621849302560ef45e1449d905201042cb8a9b188a09b4a458d98877b08841c0856d0a6e1d34a038175097617546218c1b070a11ac311844b0eba196c32e887d275d02de54d83810b9a0ec465c859700820df4413878f0f6a207435887430a8215143a685430a8e29d453b8a7314f20e0c6958d57016e049c09581291b5633e453d866929561b5205bc38306d614dc0a6951d0ee608740c683bd184630946228dab00ee127422680b726d5308e29b849b0926308c8e684d69aaf150453c854714e6150c53b854514ea01041be88270f1e1ed433b847d0cce11ec6de8c49024e29ec03b814d0d0a11349dd8a7c9a57051c2a2854309ee13f4243814d0cce049c23d4cb99a56353c54d86b10702173405d8bf518c212046a584930906354c65c8d47980e0ec265cc5410a8a2f0c2a58d46994b19a43454c5983b24aba628c26d18a131369fb885590aa22ca603c045180d30763e785f51921301e02e8cc2976f207c3bb94888d631ac465e498d864a0d4a358ccb31b422a6c2b687430e9a17342cb80430d6202ec5fa8c59131a32ec24086cd1aae31324c6c36b0a8a) (q (ReplayFast.packedGroup 6 0x169489d55d78b86095aaeac5c3053a095aae9c2611c0557460218616a72b0ff49ca55cf903a46ac1e24e1d9c3a09846ff55cdab9a391c1308e04ab9b097c1368fd2878720d41e155cb9c66097c7df4bcf979e2ecaa81c75d2a05396672c825f1fc15726ae48e0984d23822ae4cfbd04be38c2ae3c631243a565a9bdd5c726f5382612e8e08977b11145de4fa584da097c7d255c784da097c7f140df8866037a03ec8af006e01f2ad2c2352b4957163ae94f4aacb0c3cab255c396de12fc52c51818e824be25e7d181179d29d60c684fd14e957062cc9438a34725ec4d78927134626144e2869109fe468aadfc5a5267556f62258baea6871d749a155bb879210f2adcc0c9019e4672adbc203041e0492adacb5d097e295aac7c371075955060a2848aaa3f1b740c6850109b11c2eaa0870aa7231704a8f480390060b72370c75b09724e4437048178e9e181c146958f0152085239dc3550d220c24158873b101a205c88fcc5b03e60c8a774c5190e2d06fe11181be91833ba488f88c1081a102489141bf817214140df55b380aa092a0c2c159030a4fda8e7c753097e473aad8c315097e53caa15c615285556be3da8890919b0d244664bfb88922feaad6c2d71f151c164438704ab4b56940164aed8eb61a3c25c8aec941f4f9c507438d80aa0e323c0c78100f535a628b8d68a6971d2c9a58bc0ab5704ec24255a9a38e16cc24354538022514a991c7470e824c8aaa2c7470e965512ad3c2b10f8956963a7813d2a39568e8638eb108164262ac7c0ad2b1d5686110950eab3f0b24836559da0920b3487d559b8b820e9a7b8c3f31ee1566633482beab2f03dc21e5595859a3cdaac9c0f300d51fb601a87ecab2311cc2594ba78d1e1a445d3558f8c0e0a32a01ccf727f34fe4a014725aa9a1c92a77c21d29dd56363448adca72b16749ca4d618146028410a49f19ac227c422289eeab1700440098102ab13050419382baab0f018c1d155858c0e0a22ac1c2b1276156060568214aaff071406e557d8022006c06e557b82ce19cc18055798a2e13b2abbc753097e140c2a948cd8dba14040c688cca36b13f40c691b4aaeb181c14354738d1e0564a3986baaae7016c0b455718a0a2362aa8c51b2aa152a6a5483aaaadf251c4a2858eaadb08fca08556b8e821d2ca2a55698b7217b2ab3c0e716654a5e2bf85850c75468e29f91a30dc6220a466c1bd119a4a5aab2c1570d221adaab1c4452399558617e82fb02c6095aa79c7570296141ca7951c184124702aafd2d90aa5557623a83c909d9556e27d93bcaab301240a95557846208d417d55558e8e1d0438c54f38432154c43988710f7248dca7981829107218c44155538b7217aa3e2cdad068e062c3e2478b806a1e2c67f534b871e11c25e0c635178143b6876934b21b1554623a8c24aa9f12cc2578165074555361ba8371095d19ce11a83750ce6163aaa5c8f311ea163a4b2c96312ca163a4aec95912ba163aaa4c67309151c968cf84b48d7b0abc33a46b98d7a1c9435c447188e212ba3b1c1470ec5551e0548288a7a34f441725369a3464da48e6554589ea082425b5209a4124feaaa1c6dd031a1c24aa0c8cd037954fe0368800aa7b1d5c9a046b7a8e61adaa9dc325050d54e6011801d02054b6e96d8550aa6f059c18048d3847e234a6b0c54908a635827e8c44513fd1c367e8870caa6b1d043a586cca5934b242aa553188ae54c2a99c3190d9d54c62258a00965312ec594552f86ae1a4c9dc9410aa5b08944e6552b84120c02a94c15718b54d563ad9354aa4f1a3c252535584424d52a92c75d0aad541e0ab8182a80b541c3db5355a80a12fc9aa5523826e05a2a90c691061e1aeaa8fc38f0c7554760a08214830b47140c2551b8e061bfc862551789ee104a1c6c5b50719544601a8cff009e1e2aa87c4bf0eb606148e286b6aa1b059c17f550b856227ea8d3c893113a46a43ee91a7047553762da94dcaa13080c8df5459a8b250f2a83c80505cd52860a094a0a9af112c57f5439807651aca1c823a83db111458f41c3a9ae37f41658e28838307040f681c2a9fb00fc11d54f988fa4742a79c1f3037953be2838da92472070a3dfc7570f7d0006000837ea9d713dc20e49f593ea27c4a73c44b13e553660328258a867028ca1954cda38e0c02a5ec51d0e2d1de6034825680fb1de403e540780ca501a517c04d272928965128a2f088a287aa58c4610919529e33d93f6a9430c9c1605493844212fc34881570eb6524aa4ac51708de1212a49c55710e61ee440388b518b6060c16786b6a91b11f425754898ea619ec35b5487897e2e3aa42c01300360222a3ac69102ae486aa33c05d00b60c02a30c75b044212fc2ab442b802210aaa2fca6109722972a2cc4bf097a2dfaa1eca65172212ec5c15433839603529dfc049277d50668f6837a90631f8441890baa80f0bbc12c4085802602129ffc04f28fd4fce96d8556a7e32bc4581830f14814f860ef80daa79714b429880daa77f07640a9802301a94ebe026947ea74f04fc23d4aed95da155a062caff148212ec57d40c1818a000c0605395806e4e529d1c3a900be53529cbc44d16f14e5603c8779115d4e4695f8556a45b1044916535f9d760fc475b534b87e63b1299fc0a501b1021600d8084a67344f48ae83f31e09336e66d8078a66b011406c532782b2) (ReplayFast.packedGroup 6 0x2742b4923d19c60a444338cc504be0922623c591188e00dc4578ddd24d63762623cc4f008649aa285c82310d6142c6278c4707fa3322285c591006e3774411886b0e6e14ec0fb81f10e5214e416d8c6d1bb237346c7963b0a1614340848701037250243234c6d904621ac40e91ab07fa22f46648d771936360c082810905b231b469880a71969359e3f5944d07fa164429f853d24ba012c02f8377103a208c414884b10d60e1c32c8cc91ace35b4640c47f1901497692e92b91901591614782ac99030b6416d82d5190e0d6c640544da4ba16440218ddd1bb2372c40e882928964ae416d8ca2a89714fc29e804b00be0e1c6b94dd987f60ffc1f38dd8a4bb04142c88d7707fe0fec1fe83e7008637646eec37d24ba19626ecc5751b8f37346398d8b289636ca6bbc53f0a72116c08ec84706ed035e022921d086a029c2728215023a035a32cc6590a7614f42334d5d80ba31a2664c53b0a72332263bc0a700590dee29d853d0cb231dc1bd4cc98dfa142a63bd25d08cd1fae3f58ddd1ab9216e425885a98a7028405387e28fd71fac6ae48bd8a7e14ec2fd83be903714fc29e944c8fd73324654853f0a7a14e4b22964b1b8e206c40e88271046207c41487dd10be211426184c108b2116c0ba8dd918a6592408287370e6a1ca429e85cd07521ad40418d77117a22e402290bb0fd6227c63b864704de5432b25ccc91952371c29e8539103605dca80564790be130ab22cdc7199232a429f853d0a72206c411881f10be2114261845b02ea04140458c529bb3591c6ec55f38a7614f40958468999333246ae5437827600b26e8c829286d36e60278386999314fc29e85a51ba2314c6648d77009e0e1c414881d1bba22ba6c7c53f0a7257ca664cddd1ba2314cb228cc900d20dc4118853f0a7614e46e5881d103e46ac425884508b6042463b80491b7200b404780a70782363a6dcc53b0a7a049c09d84691b7137761fe8ddc9ba3592c1ff8dd118ed592e023853f0a72372c40e881f1052211422d81050106592629f853d0096017c1c38d76abe7372c423845a9ba30fec1f38dd11b1e076caf9563b8a7e14e4b1d56478c863772b22c25f0b4a4ebc082810918ee4cec1f283fb01b6076c6e853af8b4a097c9d755fda352026c13d818f0ee54f9e3ae8554975f03bcafe4a0f941e4f9c5d9844d175d590e34d87509543087c0398aa0a98302c4a6047c38bc2176c2c741c185b60b34795410f843e052c05c81c10f821f0c3dc87a302fe07e408744b58d4212d29eac32d27a959062be85750bdd58fe9ad82bcac7b19bc3358750ac77372c4238458ac7316fc12c563788be211e4238820ac6b19943318750aabb1bb4aae56338de6183419e56318bce1952b17c14f02a203e2b16c07315314a36077928c9a2b345410a562b8c4e08fc45856298d2e1a542c756278d1e12f435d56258d321b32b11c6992c430e3c8f3820f088152ee2f394e2a39752ec8e594acaa4f056425e9526ac3f0e3c1d9561d8bbe5872b0bc75d2c2d58762f29230ac371d7c38b5619871e4faab0bc22308ae155ab0ac02507c1477e8ef903cac271a6425a44238816108ab08c5c50ea1583e11882a2885b123c2168486abfb189c9ae95fd05250e961b9841280c70e7c1d280630fc5583602f8086ac1718241ed56098a621c7ab03c7470e7a1952b02c5dd0bc648c2a66c16719ee47443bc94ccac07149411756018d0a2b52affc5e10bb648c2afec8410ff557160288244aaa316f41d485ecaa0b1d74a82403380660df2a94c30f2a5111c634e8470a663189c9984d57806e355aa86c59f243d517e3769550a75b1a94a8647798b921de2232c34f27590dbe1b78464a3630dc48d84c138a7e304a1e8d3b507a15166ae29524a87b09ac12e8fe8a45750f4a2c945e9ddb48ac452ceed07fa2292afdd0b104c23ef2afbd5f72bf357e41fe84051d4957e6754840b212157de859909b07fe3acaafac75b0aa526f61f5908e9137226c1bf490f802a0074044490b921626f4487490babea242c25e89b6abeb12fc25c8904abe7011497755f18b1e552c4ae84bb12a14bbe20892ee914b22942028ecaa2472d945b5844b16d93bb677683ed07fe448a776ced707ce3bb2af7c2611de957b67ea826122192c5e58b8b1508a22c32abdd57b23a157ae056832f0282069a8b0c017003e02227f0cfe104c24582596cb2d164e12f452555e98b7218eaaf3c38f19ed579688182611f9d578e7e6826121ed56f602e95d6a9af535c58052e59f92098486b4f0d9e1a09847b74cb79fb2098489541ed83da56f42288cb69fd72bfc52084bf16053836706826d04be3faa594c0ef1bad170e2e18254949f3f3c12f8e428c971d74972864a94932ca452784b914912ca625f8b2882532d7c0948b5c9c23578c134825d1c21578e71c825f1f89398e73182611c1557867f2825f1cbd07b659281ed1655535ea6b8af8ab7b2c742258b18a50f49a494388509cd756f47f6825f1cd556f613682611c214b6e11092daa8c756f45da4e69813a518a706ce0d04c239a2aefcac32bbb112c55d55d384be3a42911c26904be3f1a66dc04d19b537ae02a92229bc337841308dea927723c449b84bb12751dfe095877e9c6f16648be4e0fabba38dc135825d1c1d38deae98e36abbb09a4136825f1f85576e72a83e707fa395aaecc5990b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f8c219875087af092425b9261005e14ec29c847d07b23312124c4b724c214ec29c824907ae0f661c78bc887af12dc01783d70cce33121ebd261049214ec29c8bc90a76498429c8249138a270c25b83d7178211041078c4703fa2fa21ebc02f0a7614e42d383ab1791092625b824908de2052124c4b724c20f24124820b086e4edc1ec4249879212dc93082490e8a1d1c220838f0a720f5c5d94249879212dc930853908de13c4104824908820e3c0fe8bb289e70c6454d44b7a4c214e429e8b7e88f319943338c2488ef328c1fe8c8a88eb069437a833a886b16f4a2444338e8a129c67143d9841e14dc3a883d9086a0e3c29c81f117650f6625b84e7087507f60fe859487af14dc0fe875109c616520fec3fb03f90ade31a8399088107c60f88d8b07ce35620f8c3eb07fa34fa06bc7410e7e5882037c57f0b060e6425a402fa4c20f640178c6d00de1fac29e853901ae11d41b8838f07260e444db8737090a122c67184f70a32145c28d8147181a2f84572847707aa0f5c219858f03e219d4b14867b181507c629c853d136e2a640a387310a6e07dc0f88729055e04e43e2802d175a011c02482b7076a2e9433d8349060e2f14385925f2bf111de29e8539136e07c442487e3175a1d2c5e086bd0f8911d606b83d918da11d41eb8cfc88eb31b4037802f07b20eb429c853d198a26e44db848b08ee1bb4242851717c2011c23a844124261d2c604867508aa04e49c98a2a88eb011c23a4477808e2f04220847581ee03fc04140d787b200bc636806f0a6e14f429c837501ae0eb423789b708ee11d45e0843b08820f5c27484dd040a4e3c24740d786ea0f640178c6d01ae01bc29e8539071e0e444db873708ea2f042c783d50fc6082c07b84f308f2145c5f0883707522c9cb168c3b07ce30d223cc53d0a7223ac515838f08f212d20cfc19f00590f661ec802f18da01bc3f583b5075a16f429c853f135a26bc39b853d17ee07c49cf846f090a122c6148ba309ee14640a38adf17fe2a344248baa951b14fc29c851917fe26b44d787370a7a2fdc6148adf028e145c27b939f174611bc0f891b909ca2a341ef8585177e005415f833f1757569c5d54bbf8a7e14e44d789ad0a7a2fdc8cf84b30d3219ec5fe4a8d8a7214fc4d689af0e6e14f45fb8c290cb3004c54643d98a7e14e44d789ad0a7a2fdc0178c6d01ae01bc23784850916145c0238bdb07b20ea46aa83fd1ba90f66237847127de12c43a286a10412467c2c783d909e900be29f8539005e2eea2f4c3cf2af100be636802f08de17a225acbc1087611041ea820f096a163a2f4c53d0a722f0a017c53d0a7200bc5e144ad8412083c5df84f4805f31b4662802f0e961d1c2199427096500be6368d07041e1f8c01784e3090900be6368d07041e1f8c1eb8161198a0e6c1b880d70fd612b46d786590efa208c06b87eb0a7235544c985a106fa00bc01644ad998a341c25683990a6e1d443b5806f0ede17a2683ccc507320dc4636806f0a7212cc3a2869d19c61f8c1ea89930b1d338e105843509e9331625884af041e1d2c2204c9b844a495a639d6150b1d31b69308c4f8a7614e45c34c47896a479c3a5869d08760f2c2c7485b887610f43a5820f096d205627684ef0e8e2052424c1a5265d20de6c383e71aa91f46aa2843a8e6f1bb4378858e8e6b18b43f146ad88de2fa22cacd5107fa37321dfc0f7088109263a58433096d04d62dd869d0b1d047614a877881af1fac06b811d049214f429c8d4d1a921ab409a84c084931fac06b86430a7e14e42ca83bf01ae1fac08e84011aa211fc12445958fd6035c6a6811d8b2a0472285c53f0a76142a09ac85b0cb1035e6ac87eb0b2a035c0218ddc81af165409a8db30b2a373423f8ca30082035c6e143bf88b2212442f83be8b6f1d9c32a45918ece589222dc4352b0d0efe29e8539299501be03787eb05b20b5468f835b1a0d092616d8c8a83fb10046ac4133814e012406c409f814e0362037c7eb0b2201bc04f8133026b0fec22d81fc826716446e6811d87fa047429f853907fa190c22c40d78a7a14e435683bf06f9027e03787eb0b2214fc29c809f07fe00f422d813306fd027e03787eb0af615e42ba85910a6e027c1248ddd0cb200bc01b8041109a1df4415882310360ddc1f283fd07ce328c6b98c4f1b16076ca2580a7245a00b409a80d68a1720b44148837103a0f04001837e84931fac03784f70aea09241fe83e71b8d09262c8824908b714f429c86ad06ee0efea7f84c0849316440fec53f0a720ddc099c81f108a11643218dc2813f164429f853918e60ff4321811d08b101be3f58d67188e142c0378c4f07fa010c1bd8c4108fe0b6c615406f89ee207c422881d23561f7c2c8853f0a7200dc6ee824907fa116c22c81090b22027c037933a813f0b6c40e8591006e208c42f8885104e1e3c2db8c6d05aa01ec12f82cd0ff207f439b8293102614f4414853f070e0b648d588bd0b2237748d483690e6207dc0fd8323077e04cc007809f0bfa09da1dfc7370e6a22ec3e883be8b6f16442db8c6d80e64cea2dbc8b50a7a20a429f8387006e1e3c39b873505aa01ec12f85b7077d18460ed93a0877f16441b483bf0f9e184439a87290a7a14e48d243bf8ade19e430b42498aea1cdc29f853b03fa1ca46ec8d8f2c7604246398dc70c8e0f041df88a10012) (ReplayFast.packedGroup 6 0x341e021937099fb115c3df4ce38ed61c1a596d48714c529265248b2c99bf1a6465fc6a50635328e3b294b2993b0a24142860b067532563bb83d6991702c420b4c778b8a1a641d34c6f87fe00f41bf4c6d83b25562627c4051d19311e3308f030cc2311c77a4c3587fa30d2624c03d2735311e33083fd1da930ee1d3857d07c530d61f59120985314d426e848a964711245914c27a40e42b2605c0f701e20f7a604d0f307ce43a25fed261140d2a462268a9097ef12e418b81592412549a5f2d4df01052f66316959a978b1a6436a4bbf8d3212ca42dc18d10b52eb610e84fd0aa92eae1348c3e974b1dd42f590bc974714cc20e4b2783465892572caf513fa01cc52b4a8d8d4a54da516c38f077d28ae1a28a1b85624f14a0793b09387120c79549b78816101482b49938c12138c1f0495b816218341444901ac8e20ba47fc4e32c151e0e3c187ca91530b3416c82db1e51220e44182cb05ae414a441cf6305923ce23c8c1570f2254a242ec4512a09216e10e84fd27ce4ddc26c483784da544240ad27b0d1520363428716900715fc2bb85ee8fff15149b047f3a6b60b0a3f5c75524311f462478d4709151f3614d8256887f460421f47b1871e0eb20f7c047286d045e14a94c310cd044608881ef022d136e1ab81570f51099e2aa937709b5098e13182670d751ebe3759270837f114c0df47ad8eaa50aa3a7c38f2b2d1cee40688a880af0d1402b44f38ed613ca398c28501525602394c23f01ce1894458870da66e0452385c7470e9e1d0465c92288e0f0c6434d86d48ddb18943ae961708ae53d235ec57d0b0a0b04ab046638cc63c1476c83fd1df11ac648088ff0059199e2e9826e8ccb100c2008ed68cc7198c1ff840b22e1198e89e8405225d198633083ff081645b2330d13b080a44aa320d523042918fe1ff803d06fe02f69cc80bc873f0ff41cf41c18382417c1658f728b5b0ffc2d645d78b4a166484c45ad97ca03022cad245080a0ff476845718afa15d42f5454f8b0615ec2f545378466583a26accf70ef24eb2261c15f2a3a12de34d82fc896b4dbc0f0449d8b3e482ca8643d78b62175a1cfc8cf07fe0fec78043218bfa18720fdc0950ee5042e2288b76820f354c08385a5021631240fd863d064222bc99d882104be47ac65f8dcf23ea186466f85f510cd07ee08381fb06430c846ce41fb821631242d2933b03f6097c1348cbf1a2e16fc9148dd305b20d6c69943218a86151c1f283e724863612085c5a50086041c2a18547021607ec11d87db104a0dfc1f292431b3a0f9c6c2410b820e047c6ce8547274635bc03685a50086041c61385410a8a14dc2a1810b1b0a2324648924319be17d41f28dcf0c2e0dfc40e8821105247ac8fa86450c8236f4190839f089628ac516849309321b7444184d4873f151c9d18d6f28b6301c65f4321820e02d42a0854715060b762278b76821736742a393a3064235ba083cc270a8214dc2a1854718de00ec1cf8c4907ae07ec9d18d6f1aa616941be8d9d1b7a209c1ff879b093a04140858107096a361420a80970842286c06182dd17b22f6c24c849b0bfe18040c6854f243512d6637803b1b3a354c1ff85a506fa209c3cd849d104247ac4648cdf020a354c6378d9d07fe15042a38dcf083a47d450c844f17b5127605f946b012e337c4648d8488ef28fc2424433a3d647d21ebc3d71aa50f6622b8b2287af31bc01d85a504761f6c41288bf1b9d0f0e9cd88ae873f31bc24e8c6f078636144648cdf012a0e7a1e1cc6f012e0e7e6a9803b0b4a22bc413879b017e04246ce432187ce10846e5881d105246aca2d8cbf0b7e017412b8e69052a337a16ec3e70786372a0fdc24504da098462495c50d62374c16d8c9d0176325463741f788a24f9a0c8c7570e19063e2cc826d19fe4d5ca57405786120ac434886df0ea619ec1cf87ff1166230c16e94890d6a1c24383803f0b2613dc0fd88131b5a485c191832103ea07cc0fb818f032217f462d873b1012203431f85ad07ae09b413083d9029a1eb43d887af23d6217430c8503098611dc3e787730cc2124c02b43d9897e12f423b83d9105e20ac3be84330ae111de117895a87b30f6442987cd086711a433043d98fe6003c13c80570c4e0e121ebc03f05c7519411d41fb8cf61b7c3a982b106120e7c46187070e1213dc34888b30d6a164c2e687ff05ba00fc40382e32a52316c13085b103f6056c39d86210c7e0f6411783d687b3141c0a695af0bad0f5e59583d58ede19521cfc805101e447a124c803102507f6283821d277907c634c84ae83471a1c340858e833f16f41cf402fa4c200ba06bc1a3033d01be0228c76805f00bc29f853916ed00be017806f07b2035c1ea83d70e7a14e40f883c9176607f46148483049107c61ea806f07b2035c29c83d725f607c421943d987aa0f5c037802f0a7a14e41ec8be103fa120c28d847715ca052c54c43d98a2e4ea21ebcc4f07ab1dc403742498a720f52037c02f24c212dc03786670cc60f6442d838f049212b425942498a7614e45e4406f87ae092425b9261005e14e403785a707b207c49be84338a2e2eca1ecc02f07ae092425b92610a7213741e48cc5071e2ecc241851b07ab11dc567814b14f101be25b83d707aa498429b853900de11bc662838f13250f561ba837306e21f42037cbc100de12d439b858f07aa)) (q (ReplayFast.packedGroup 6 0xdcc1ba891b057e0b0434d8d5510920ca44e089b50ed61c1c1a5892302960864aa187550eae26ec4dc854124f1246e48d903320be0b4c4e1491b8682246c49192eb03ba14bc28d89b9133e26d41108531138224c474c82d31ce124c61ff840b2499246e01580190352052c0a98f27062224e246fc3f3124123161b8837520b2124c82a484f8552021a41ac20d0ea11e7e02185a507de52943cf47c983ba054a32ec69b05f5118e2108c6f106a52b21ddc199066d06466e6961683130dcc0c4846303220eec89a915507ce457a1ddcd9d0b1615e42c3858112ae4c2427c895c8323064423181db03120dcc1dd82d71eda3df41f88f928777064423181df077606220c8c1910311134616c82d71f29118e0c483e5004e006406e819087770dcc60490d483230dcc8ab8ee7223a0fe4768418992960eec0c4837306ea14bc24381d9082906261dd8947004e0dcc0c4852d249e106a0c4c37508c6121c24281470cee24c44b4858b0af2161c2c0895d0682246c10e837306ea141c3ab81fd032244d48b991552a86154c32e884f08da21c491b818888c7162c015857900320dd4231868b0a39118e4a384d10f92120c7b682d308c642523e4c3750056006428e44d1805600641ba8dcb103a46a4268851d82a6122a268c9470906134428e82c50596118c7a3451d928e3ccc1698463207913464a3858b00560dcc160831d064a118c26882d31efa49f479144d1a15249f48044463804200641b886c929e10eee2c580210af216041dd90d52b7e372c40e884b09a2118c3e4851d0d1624c446284831eb60b2c169904b210652d436495e4918b0dd487e837321d200ac880879f11be412c8e984ec8a3b0dd487e837321d21474296907322011f261ba90fd06e643a44a38021003214bc88084870f3e412c95688c52849118e1ba910708c614bc24244d1a1aa372c413882123d61ed440e882900860dd41b890e100560084013858100323764268910705aa0b6c1669083209652d424285311f9e1ac427b8527135242ec55289a289a3162c2bc87c913521a2c97589a309a23674746910089a319dc0d4837521fa0dcc87484f70906146c7ad89a1025605342688221277937660158021004e00644908463220e37642418f5b1e23052c35847c986e643a486a86f9240a4412231c02b00320b6c0a98f5a87770eec3e482c905ae118cadf8f110a5a252a788c02b0032054c16b82d1004215e42c08c1b256a3d1c65294b50d923c441308f9091531d5c8da47c98776162c2bc80270b0e16041b982c905ae252c2318dcb103a46a448d88a9068614741d28957051208bc4ae84fd22aa49f481644638032416c2e88f6c8777251c010801906e61f241dd82d905920b5c8ac906508c63df23e4c947004200641ba82d905920b5c8ba906f1f1a118e46292ad090649121ddcf8f0b1600ac1b3837106e60dd416882d905920b5c297925d1eda306c7a38f770b4a372c16082bf103a209442493fd05d220a44d0899f1e22118c2da945b07761f2292ec52f09ee162c0158021004e00641b883750d6214c42418527135241dc4d182bf154a4ff44cf4f8f9b3a3e3c839c4cb12ad3e3e4a3802100320b2416b90731f1e23149569245a84a252a773c3f108163b9a91ac5fb07e2186290cc373082d3fa612f8fe8928f563c4a3496f8c4a188c4b78dc3133947b62ce861923da22ba909c7450e7a1b42905c5b52b65482604e86032b9d481e3a287189ba713e49b4451d8a3a374a8d0c37106e6565a4e4c22302252586073894f844646842aa49318a463762492c37106e636ca46fc925139224aa454c34912d11fae2968412874b0a941d287eb054e246c498852711be13dc6e1894e910722a4441494f8b1615e42c38581129e25844ae80e90c46113c111926d29ee21d413692f2a34b1d64074844f0c46174c93f49b185e209623f5c9b10fd5460625f84bb1366371c4d5514b82ae0d5c99293d2a27714fc48147eb91be06a4013801901aa0dcc3f580b922751fae6e1894f01d225a410d8373054e258422786230fd644ee20b894a97af0dcc5eb49b193620e9288fc26d2ba526c6153852511be13dc6e1858b0af2161c2c0895d043626c42c585790b0e16044a789612a9624c4074923524d93c0e2c585790b0e16044ae4f019e02273c3ae89d29e031d643ad89ca9b9f162c2bc83750d1612121d2c0270032373c1d280d89daf4ab4ac74ecb844e0d449504e8d89f626826eec3f1229527264e489d09bb300ac00c837502a6121a4d8c44d08ae26c24e4c4fd1391375625d88ee9ba70dcc1ba94c89b9f0dcc20d88c11295249649285010a0e2712492c92709f624926e6c8750f464dd26e3c6992a99370e31c837106e604042214dbd8412080c0f24db38c5a10ea6cec19b2769363e18c869b05fa0bec10881632baa1d422c8c5e70b21192e22886150c95362e85a82d121f5361e7b082db2221361616c8882908f211c22e4d83843a13f49644d778076010c7654d73815e0f8a273c5c50d325122246c4e709190f4628b83d09adf12fc0ab830f27f535b61a495b09a0f16946834d67872a1a94abd4d5985aa0b448834d558d3650726a9c1db262135465049397171d3536ae18b6a965715d4a374b25964a11345954d49951a34fe0a291d09a670fc48524d3182c22efa68fc6992b21345e3a587410da9) (ReplayFast.packedGroup 6 0x11141dc89150dba2064440846d8c4e23da214c37106ea12c4104954d0e8a23846e382af0b1615e421484bf124e14c4345848b0562077419d898488530dc4aa6874b06e60dd4258820f088608243a284f51b8e273c49489c71366257422283b910de20ec1d2d35d12d50e0e1b883750962080c2b0425b8a4e247a0dec3f321dd04be2c585790b0e160438387c9025e06f449185271372096c1c189be84b714bc4cf858b005600842c08373074a25c42798979057e096c49c823f1f563eb41f98e86837b04bc23681bd0056008401380190aca14bc1e2c9a309761ac20dec12f08da0f1478184bb12221c1c097846d085215942c5802b037a13cc15f41bd837a0b6424189468acb3754493449586e20dcc1ba849488db148c293846c892f537c76b4495a2a2124c89f446d835a2482097d261025d06b61b98eec825f04bc1e281ac885320f44b483f310c50f1625c8f02835b04bc3e4858b0af2161c2c081ad13720e0e25f8904835b0dcc2918eed133d04be3e4870706e604bc0d689bf0ed2148c2928513133e27044da8349070626ac1dc93071d7626ec05c938711d10e0e6e192f9124a25c447485f3137506f616b8930835b06b409781a90f921c1c29292730692162c015801913aa0c6448a8153057e23120d6c12f0e0e00ac0108027003220f44b4886307e6148c1c184831e220dc41ba8f5309263d62097c7c909ee0dcc1ba8497025e26e44da821d109214644c189c10dbe36b43ab83470f8a203c0a388c3256a19dc384412f892e1c1c1b8837512ae04bc4b481ad09260b6416b8ee1090639e20d6c2d905ae3bf42418e7e825f04bc0d881ad03790f0688d8493222506f61b98375037a124c7bd82d90906454a0dec37106e63dd416c8483228106b60d8858b00560dc41b98375035a124c1c1848312620b4415f82c1037a3cfa1c1c375091606a4015801902a506b61b8837508da120c0d682d9228d06b60d881ad043a126c1a4837507060b648994383812e14f41b38375007a0fcc1bc881d104646ac44283c5078215942b78383085219f43b98db70f0511b60d8858b00560dcc1ba893105a20afc1608f45037b212418c89c6825f0dc41ba883d012e218c01e83f306f2207441191ab109622141e283c10aca15bc2ff8601025e437c21090f0825f087429e84f7092612542368d23025604bc0de8f530f7a120c43e90e50eae19f2431c37106ea218a4abc37106e60dd44e288490a2e14644c289a313a20d1c41e896907e6218e86984932199125e24b8957135e218c4ca4957892e1f244ab496986e20dd475c84931d7d255e4ab84bb1206218c47e49579356263c431d1a11dad147695683ac892f486426481a90f9213dc015801906ea14d424b851d139d20f61b8837306ea437424990e6892f063410e89570b1600ac0108579004e161c2c08019120a1ac422288f707720d648e6862701de20f46098863092e135a4abc1a9005600641ba84bb137e1476342851c8f931c1c1b8837306ea55342588dc70d1a1cfc3a2874b02aa0824101820f09ea110c3e488e105ca202c4ab8911138e26cc4b48929043206344bad1fb12d70e944ba49699b8e0dc41ba84b1041e0dccaa6874b088626cc104874509ea271c488868d02aa2384172880b10ee080c39f895d237e273a4aec2210a5e14c44d389d5088a50524abc70706e20dd49fe954d0e7e12c410187c9041e0dcc3a5844304121d1427a858b00560084013801912ba12fc484890312d223bc29781e112ae1ac24b4c4bf06e20dd4258820f06e655343a58443120608243a284f512121a340aa88e105ca202c10e818d23f623de1d288f692bb1c1c48e954d0d1a0dc41ba93fd0e7e12c410187c902aa2384172880b041e0dcc3a5844304121d1427a890d138a26bc4ae8927043206341d291fb12e525762c5802b06e614bc0f089a312af120c15f83b920ce0b64823494b8a46149c490491daa9a1cfc1b883752a1212c2470c37106ea12c4101954d0e7e371c9fe88f912fe12fc4bd856125f21574291852512fa238448e8977130217cc1d2896a8f930c0c1b2470786ea1c1c6e387c912961c54245494b8b1615e41ba868b091524ae34d86d08e0f0d6c38348c5925627040a589308e0f162c2bc85870b021c1c46289050b1600ac1608325063a0dc44ae848312ae25a44e18a9312963a9c1698e7895270dc41b98f7505a6427a4e1d00105a63c724b4c371211a0b4c7b249578926255c1b9837505a639fc7b58f7b12963c824aec58b00560b04192831d06e60dd44ae89690926454c77e902b129644ca4b4c37106e645047709117129640724aec37106e625742d182d5213e3a9c800908d012e2a4c30194771039257624982d512af0dcc1ba90a71d56401c849894b812e0fcc301827b11bf476c6e548c586e20dd44a988df0906251c16a88c4928f0dc41ba90710926418a48dc21b0f89237e1b8837512620b4c462d035092640ea383c58b0af2161c2c087c9256a19dc38a868b0e0e12ec46292eb12b9231625d87c912362314498814b11be148c493493186e20dd479884931e59237e1b9817702963a6446f90369237246c0a59261124d246e1ba83730b1600ac16088490f924ad42bc87150d160afc34d8677068213dc9308927138a27444ca82192a8652ec3aa89ca8f9300ac00c87c88e0f0d0427b858b0056))) (q (q (ReplayFast.packedGroup 6 0x1d5436f853d11c6258c347887f116a174c18b962691c708d411888e290c715ec118858304663e7c130825d2026218c7fe402180422386155895e918b08d4118823306720cdc3a2952a914b080c1b24881844e4db2010c537051e0ab444089590a6e08d400f8231002e2294462892d12ce237445387570446020c01088e1128208fc1648e0091c3003c2c682350af616241188583151a2544af888e112ca238e18c865c91c305643ab83170d1e543c9fd87012abd008629b823504623814010823f04c2179c4a08963151a2a844a848c591ba24b403988a78b1a15ec2c485832a9522962c6857b0b12160cab748818a6e0a3c92c82ac90c70c642f54855851e47a2010c2310042383a41ec9430686245a40cc967068a250a3e4c23504622a342c6857b0b12160c32e890a8a6f24b449f82a70a6d1ef6af78e8e8f071d8432a477b8ece58c229bc93f0ef6257c3c187bd0a6e1f2440c854f0632007c00b8083046a23744a1894111e60ac40398e229033007c118801701064dea3e4c01f0462005c04195c88f7b1dec4af878306b61ef23c1d261127e1c1c3e4878311d51f26930893f0e0e115c22789ac8f7b498449f8707003e08c400b95c900da021c46e894d12b203a4311875d044604543ce87a51076229c5db8d890c991e0e22588e68ef70a9449f47699f8a09848634537846a08cc19b833904161d1c29b45158a2a0f8a3a9d11f1bc11c1e08086390a6d1c161308ec28deb179c8f846e3a2160b3482646b1855617aa33ecfd704be392a0c4c1a50311189e31982a28c03003c98780cd26dd17fe1a892708be7003c34287452c3a2b5219dc33b066e182c666458bac4e2154a93458783b6029c994458197a62b3c2808bc88af316c42cc8a948acb115c22889fe8ac31a5c2e5455f808204ac93b837c8a53003c37786f30f851476751906d25123fea276cebd21ea06cc7ab4189846a08cc37a833e801f003c0c44497847e380a24ace13059a3802236c76728a911963a3871a888714b443644298d360bfa1e2c7870f7a06e21e0c7570aa50e961a58a9a87074ce4777912507f23b621bac4451ba50dce11093f286e31d6c4834367a5b257d2154cf17059a3c9212dc34b077500ae1ad8f62804f0884abb402186b6573200cc70510e1003e015801906ea003c2438153001e009c6e38dcf004e0dc41ba93fd0b1600ac15f8465004206b61818eca804306b41b88375004e12c4101800f2a9a1cfc2af874b06e6083c22180210e8a13b40aa868d1b8e4ff412d891112fe271c4c3822103260ac417289751015096e0d6837106ea009c2588203001e553439f855f0e960dcc1078443004214fc3a284ed02aa1a349fe84bf0eb623e448488fb06ae1b8c1588c5b100e11b443f41ad86e20dd401384b10406003caa6873f0abe3c0a097c3052ad903b627e821d0eae550a007c00f004f254c01384bb11e9009e9308f02804326bc8c08902801f03b4293802106e20eb4097800f004e47e2097c0ed0352371c294812e81db0dc41ba84b10406553439f800f004e46fc010924f075900866e382a911f9003e00780ed004103ae3ae844b0c460d9a010d21901d6003c0158021004e00641e240eb81d6003a076c37106ea03b40d6825b07f20e0c76740ed86e20dd4076849507e63bec2498ede8707124c764425b86e20dcc1ba83c0835b102c1f8838281db0dc41ba913109264452075c0eb01da148c4c48513270e24944c8825b1316238c1dc80b9070503ae0d680eb0ed20e9429285230a2626244c8899b132e096c30a84950772262c6e192f912da17cc47143a5835a125c075438386e20dcc1ba8edb09263b920d6c02b0042009c00c8373097a148c77686b081db0dc407640eb8a4603aa076d3870a3903ae0d689a6801f254c6e3800f01da252c0158021004e006409780eb0d6104be09783830a5e23ba1c1c4bf0a5e249a097c52f125103b61b8954d06e60dd425882090e8a13d40d480ed025e2f5a1b3c88110ee2eb2154c995097e2662097c02b0042009c00c812f0a461ac2097c8e10a4608641b8954d0e960dcc1ba84b1041e110c104874509ea0d5c101873f1b8e269c4d0899d135214ec0c687530dba158497c89a511ca25bc074947481db14940158021004e0064076852d0d6103b66e3852d01d7268c25f89a6801f0dc44a9954d0e960dcc1ba84b1041e110c104874509ea23841ab81551b8e4ff409784f706ce03ac0768f010852159410c82a9139e271c4d989d308a22eb41dc886f1aee218400742a9843206a41f2837306ea13d41578367097e27144d789cb031a0ee422386231aee003c8d1886906761f1c1a093d281db24744a940eb86e2254caa683750962080c39f91bf025e254c1c183712a9a1d2c1b983750962083c22182090e8a13d4470835702aa371c27b83670aca086407589cf138e26cc22283b91aee003c432883f074903ae0aa8373097e27144d783b91aee22940c6853b04320d5c1b3800f10ca21a441f87a926ba03a44b982a911d9003e0c688ab09ae1cbc098942f1826214c07580ed001d15961b38373121a2444484890322761d6c10e818d088a0ee45d68d7710de21843c384d701d603b4098877b285d0e0e1c1842986e255343a5837306ea12c4107844304121d1427a88e106ae1a346e384f70852243447789111212240c89d875b0a62) (ReplayFast.packedGroup 6 0xb2c681447788ee123a201c01129350fa6a8c8cee816f02dc1f4840107ea35f21f4cd8d07d2369205bc5430a8e490c05b8c750806369205bc401081a319a029c0b700a526be2968685256d1236271848c83ef13e40fb48a58ed6229425b49ad85b656524d5c01323e526a6022938a934f1de467b408d83aa02324d2c13918d9268e1f892091b951a7634e81610961268620893e0933f0b6c793499d8dd252f24cdc6990da123ae0c688ea8a47148c24749998eba19324cbd03905963d0a49ac189126926560ab8159106126460c4892c931f019c60f498b8bca177c2c149898a0607da0f1c7f503c5261e4b281e2930b0f84304871c930708f495285bf2b89092612493c49303089c3b283510336365429092ca92ff03fc016497d88de4f6c28c91c092f75074b00868515ba497a4bcc18d043a099a4bbc457044648ea4bac44f29cd1a762578cf70d3a0afa4b9c6e90e3125c6051957e92df507c916884892db1b7427d887d10de0f02325c5030c9520c6418920a92d71704b08400f801e2c9a0f7c00f03dd068e00781a280df003c0374737801e1cda09ac00f0269035e00780d6896b003c25a4969801e58ba4b3c00f247d2596007936e92c7003caff495f801e58a24aec00f2665255e00796048f87003c3e14955801e56924a9c00f2be1254600795b8929b003c9a5494b801e2f024a1c00f1a692506007941a91bb003c51a48db801e4a423fac00f271d1bd600792c08d63003c932465d801e48c22c7c00f23391636007919e805b003c0164583801e163a2bdc34527890cfe33784df08f5096e00791c90c16068a0c9c7f52441062619f83050326008411a823104660d6c7d382cb05620b3478489431f8e062412d834d12aa245c4b384830a023f0219fc193046a007c11880171282251c32e88f306220cfc15588dd010601cc701433f92c6064c010823112be153c2e9835b1f850ace3b386f484e709848b641c384c23d2a0c9c1930a6e08fc11a801f0462005c4a08a8d12a2251c32e88f312c60c4425e81c30556020cae541c38a6e08fc4a0833f128608c411a865d12c623cc546895111b6090c119895f0a9e174c3ac900b207e3ac42c58273012a0aca0c9c537047e00844a0835b004208c411a858d003e15ec01280170cba23cc2c1808311ba03549df807303261a2c0e145838af608c42c1811f0d62383a46bc59d11ad0cfe29b828f046a08c42c18233067d25267d28e1c928f0d6c010433f85f255841048745067d24fe08f841c927b00f41bc49398bce1a64a7149379d12098475844638b3a118a498c3411b0924a63b58d8e924f1ba477442b98b1a0ae2492c04323a9248e28b955c805f00bc6494921805e351248fc02f187924760178d9e922b00bc6cd4911805e343a486c02f19b1242e0178c64921300bc6d14905805e35ea481c02f1b2523f60178da691f700bc6b148f9805e365a07cc00f051e14dc07c48f79ad2123a477c44f260923b6280954291cf571c1df48e1869253ca3c5c26d0f15231629e952e90c7167c8d3483d86ae4b1215cc69f0571206610c91ce856b0c54a4942719f46097c70d42298b1a15ec364868a83270d44010c00f004209c441e82ab11ba14ac4ac82291292114c3b081930b1a15ec2c48583244e31cc4738021107a09c42958959055623741118193046220647e5422990c609c447088dd045224b41118193046208cc15a8f9e90c709c401088e111ba08a4496853711ee088c1f281930df208c413982b51faa57447e442b58a6e08fc477427184e223dc0c98537046a08c4496823f118909c64af8021107a3b2c18188f7032614dc11a823112822a34279854f10c609cc138892d11b625444b188f30eb2174c7e9904f0b16090c159c239046e0ad41598dea90c7250411a8231151a064c119886311f223c449b84bd2021238641e92ab0041064e0c988fb1291064e41e802111da14ac4ac819308a2238247dc83d00424aac0c948ed832620f401092ab129208d41198021258e250c0c98105004a08c4476831f1f5e41ac2cf89b71d3a47e444b8e2291db25242c4883d0326089401088ed046608c47d1802523f2386c12f892c91db14c41f281e7231e23023c8c0f70fc508a641e822912b1064e46e892d107a00844768761244e3b2c47b88fd11f6258c4aa853b032614dc0738359003e005c041879111e523ee29b80e706060d6411a823112c625544a0853b03262a344a888fb11e523f641e88f7003e005c2798083128214dc11a8231047e23cc15880731c0123de11a823300424b1c4a14791843e1e4418f88f691f712f40ac821f00e64e9247cc83d127a13cc499483da4c220f247bc537046208cc11f80731bfd23d60178cf491cb14b49b2483d91ca08d41198021258e20f2472c959122e087440c88e491df23bc4a048198a6e23bc40c894091df08d41188a8d12a2238c49688f312c6097412f82610eb62352472c017046a00a41188fa905962392476d6450a6d23ae28093d291d300bc69448e7a1f20fc486845158a2a0f7a3b6c76d26f1229e01e943e903308fc49640218a6e08d401482310466005c010892d12ce08fc40c825b122e229c1a4814b11cb054c78548198a6e0084496823f046a08c44a18819118b0ac47d44021804223144a04021928214dc010862506b208d41188a8d125a259c479894312a2)) (q (ReplayFast.packedGroup 6 0x1c1709191250202dc1628cf8816f02dc6778c3703fe05f40278269006a51ec42940b780a60f940218dcb103a209c425878f03fe30bc0be804f016d0b86029805107ca08443a682ff197632cc8c88dcb098e32b2003c4f700a61214243838100a20f94108874d047a0bfc8c8800721760de451a87f71a960b8412e920b0fc220941bb859d1b690de627b8053090e1214028874d042208f417f919107ca353c67d82e106f20ddc40e87df0b410de61bc8d4e800f13dc242848700a60f94414881d000e353c1bb83798b3a3712003c829103a20bc3be80510e9a084411e82ff23220e0402983e50f0a1fdc6778cf906ee0de42b380068f0b20cc3c282e10b43097490543a180a2084c1088207041a34544e5879919d2275465783a1139e344a1d0c05113aa32bc4e583a100a634241f284f7090228fc68e85850b420ddc40e88291a22173c6868c9108392756028879904221d3417e89cb070206ac94083ac8f33272c1c083a100a206ac10682130422081c68a888b09ee15143a68543046a53b409c84851a264644334849305fe16fc2c18051041a084c10882071a2a014c2a085450a860eb4688805d008e152c0168c0507a61e624e8d4ed232212124e5c0511a1233946858547274630c402983e513a91aae2de83a68743014464184f7090e54641658ce8835701442a286ab0356320c27b85430596272c67441ab80a2067c3558d0b041a084c10882071a2a06ac657874d05fe1d0c1d086d1090246446898ce9139f124c51a945d285d0e8602886ab041a084c108820707423452355c1ab0d56273c028874d0a8215144e8941d27f127462a0854314ee29e427d8a7c939f01443a6821105fe15042a28307173e12ec5ce49cba9da121a355c9c5035601443a6821105fe1aac4e3c2d51b91223602882130422081c1068d150d574644244c2c519f506ae44592c30e9a0144a0e823d033e014c1098211040e0834355919b111a2fe40d584891a2a27161698c98911b081c029820d2336222c9618bf91119222e2d3888a911b014410682130422081c0cf823d0356122468a805309ee1d34a0e86ab083a076441ec2d11a5d122602887430a8215143a693f90da212242a58a7917862c544dc84930622320c2408d128913344461f817d1756290a0d5c0510a82342c54f8d6519ce152c0be8a7880a315142a3805101fa08f43a48743035612244c195c50b4e1b2495e83ad054e4c6232dc04702a5122602885450a8e03f40d584890759166e4e58d3b0592340a244c4f700a61214028848f0276011c95d815308ef034498f41ab80a21d0c2a085450e9a122432d84770d9a4fe40a380bb00a2196c27b87490e86271c63581d9035511de028865b138a20f4354848900a613dc24284772a32195c355859b1a060b2469d888583b210722cdc05307ca168c1668cef06ee208c442859b1a01222e27b857708ed20f6028865b09ee200c23b465b847a196cae2448980a208f427b883d2b8a122423089b2907b123c32dc5a70d924b0a265c5bf0bd910662a285430a8e006c00e83e9950e0f8a0d7c2e9063506ae38b86aa80a301440d58d4e80a32744028824513761b241d041ab9376014412286c913a215042a293f91376014412286c913a2150c2a381af2c8206ac6c0948507c506be1f4805307ca16941bb881d0fbe20a44dd8051048a1b2465e81af1476097c669920a87d327440288245033e26ec3648d6b074315042a293f8833f15142a3819e83570edc4dd89d100a60f9465e8d4f0b4a0ddc02188270fba06bc26581ab047506bea8c848119f60b2c64c41ab80a613dc2a085430a8e097c62284191b32047c5094051911a051c4dd805113a20c0c27b85450a86151c1f48487085a5464093801d07422a5401f859904c2014c1f28377103a209c165865b10521f7c3da8cf12802053402a920b29ba222c85d81ab035e03bc41e488d9376274402984f70e921d0c44686a9139e2326a758052911b17345fa80bb00a2014c1f285410a8615e4446888f104a372c63081d90d561a145688bca87d3014c1f28579111e20946e584f7028e121c16583e8911b091402983e50b3215e4447888d104a47ac6e58d211ab6014c1f2870323760c844644a95859633ba4e8c05309ee104c4e8805309ee15142a18547083a0ed41d580a700be30ea549ccb104be30ca51dcc45185a310c51ac4932175275612f95be93a715042a2922a93a3014c27b841d00a626ec36484f70e921d0c4e7c41319222cac1ad871c8d5715042a185810d5613f427d8ad293970b3416c8cec936b04241e149b38a8615144d994ed136a325a4ddc05309ee26ec4e048c99a82232466a49c1aa2e014a4ddc41d08ee161464849b982ea05dc61847f799f2124c678454da42e1fdc94640b784d201ea029c0b7138202dc27b87490e86150c4dc89bb00a6272c4e78ad702961c5c11086770d0a27445f5854d062a4b5a4e8c6770d0a1b845f549cf816e26e427e8ab89397544c51d49c79a5e0b646e449bf8902132e6c084cb1b5526e62a180b7137e26e24e2c4f72a29270e6a78cfb1b561e7c6c0437382b20dca370c221062a1b824ddc0b70a82150c4dd8bf317d2140456c49bb93762b6c27d8ad6938315045b549bf8e9213dc2ff49bb89fa141c5f649b996d213ec5b849b585b636ea4d9c9b319560b3463f49b385b6) (q (ReplayFast.packedGroup 6 0x1c12d47f7800e58fa3fac0072379190600386408e63001c39847f3800e1fca261c00709851e7e0038bc68f33001c6b04785800e58f23a8c0072c691d3600392e88e93001cb214743800e2f9a384c00719711b9e00392788daf001c36b46b3800e4d6a358c007236118460039388827f001c09f45a1800e1fd22cdc007271915b600392248ad7001c8e1455f800e1b9a2a3c00725491516003925e8a87001c3584541800e4722263c007242904de0038136898b001c8d94493800e1d4210ac00704291226003963d274d11b64af86d088d701146614375961e2c345838b1516160dd45894419800e07148de43bd800e181c12d43a18c8647d21bcc669297109fe11f8bae84fb077c92742458afe15dc2f642138b9e1084554882c841b0a9494f41ff8fae06ae3bb9482833f06346c1412d875a16f42f5412b8aee17aa083c3b527f102ee95e830080a7298c15a8b4680a3102cadf4007800e0d6c0284007800e041c02980bb02560b5c0ff412b80a602ecae2824504c2341c69040bb80a6014436485410a8a48ac0298007020e120c69782d71931014e0cf8d3b017637240d58d03025601442a38d5f0086014c0968c55274635e4a05881d105228d41088cca825b067c69d80bb05ae32ac0d58d0300a21d24106825f025a332a05dc2d70356340c6558007020e02ec63c804903b61742103c26d1a0d067e16c8d2f05b2081c0d58ced05b632240958051000e041c2a3819f008e4e8c2e88d2503b6317c690803b281620744148a351962084602e94da833f0b6469082d9035633b402885410a8a067c1748a93063229220cfc2d905b632241038c331aae209c3ee881d105204ac0d58ced0272168c028874d27820afc18d857f042209546588a93146a0134a3f8d25020a067c23682ac84231d24106833d000e041c13f82a5052a18445498d372a1a317a103c1ab19da0b6c6448139000e041c05d8c5f03b65562096c2e9253e349c9e0412b825636ec16c8d2c8257001c083846108fa11fc4d94051825a014410982110e86081c106874d0da2274c68a40b780460a2a028c12d035633a4003810704221d342a185470cd2014412295c5047a0bfc8c882bf004602dc38a8261025615d41f18d091a3634341f895be82571d0c3a686d51949014609681ab19d2001c08385a700a204ac6528715016d04ae09685430a8a06ac67494ed1a260144641820d042608441038d150256001c08387490e861d342a386a9283a342402080b706f24e8c68584932816207441191a91052212c42f8a3508d613142608caf0ade15ac0a5898307160e1498c8009051e09f4393890f2976344453d8445089614bc5f1427d863a0c9413e8cd086f3169400381070a82150c61889b90066157c41181a910be14d426283e5284633920d5c2c9035507fe2418bf483570b2c157812d035607fc62b42e180224eaa0ffc007020e120c096835b059a34720d5c59b00a23222096c2e1138a06ac0288007020e06ac23e8379025a097416985450a8e07fc07e8c970926323a1bcc12d060a0c4418182110a8a1d341bc823d05fe29b21bcc1ab0cee04b41888303000e041c2a085450a86151c17080b706821c5454c8a9715162a7436e87570e12232c4618877247a29cc94689db054a29a2170c051035704b418983030e8615143a686d1170606ac0968007020e271c23f82d504ba36ec2498a7e825b04b41698007020e120c6838c8c83ff0b4c63d41ab85a60b54655412d85aa014e6838d5e80a3001c2418106800f01440968007059633a40a385430a8a53b41de4007825a01443a68211000e26ecae2823d05fe09142cc856d00a60f945fa80bb0902464462e8d091a2633a41b483770f3e197c40e8c1d1a1904b6028874d0422001c4dd95c5047a0bfc12282610ada014c1f282d317ea464424486b3058a33bc021812c816f02dc64182d1191102de16982d71a09001e028805307ca08442a2874d0a8e0e8400381ab03fe03f49d180b705fe012c17083790832131c02185a1058a30ba2d0c269289e2232263cd4f144230dc12e817d006a01ea20cc78f104e372c1628cee86f307fc05b84f7090a10644e042e189ee15142a189d083ff06ac00383a100a601441f284f7042215143a685431ad634f4170804b03fe53b4242919105fe010c6e5805d104e30e43c7945083ff001c0ff83a085c3001c1d081ff000e014c69e82e103560e84445805107ca13dc10885450e9a150c11a94ed090a46442d9866905fe0c746e582d10b7e20744138d250b0646a43ee83250bea335c1bc8c39134a09a48eb8c6286f316fc0238257005a0a3c047827c85c306ac00383a1003a04e405b81ff858a33c20d5c007074213dc2a28543085a121c00e9519016e323c1638cf0816f15142a386aa800f02dc0039519074206ac1698c7e83570b141d040b79382001c51f858519222322003c3a100a6222c02883e509ee08443a685430a8e121c2428007016e32f46a782310b7e372c40e91ab035607fc2c183e30cd2006c6c841ff8462014c1f283d32b7e0b141348cfb188a04e402e8047005906ae27b8485090e014c1f289c31b0226fc2d9944719ba0c9441e40b7911606ac27b8487090a0e84003805105c208c42df82110e9a02dc17e86690b0604e41c083ad0462014c27b805d008e00b41e98412816f13dc24384850742) (ReplayFast.packedGroup 6 0x347e0b08d1e9a97171c2494d498432452a1e1c037078503ae29d80ea9a8b17f48f64d418eb24b9a69fcd6719ed16b62cb85ac90bb141442e4d3d8d4a53324a1c021128534ee4f88b1c849f477412786729a670b5c16c8f4e8b2b165489b8eff07fe458a690cd2107fa34ca690d0ab07ce42ca200c4011a4134dea7494ec8c1f264430745158162145269ac48b091e146c23d4c5598aa50a2272c4e5082d34be20b83e31a5b145c20e4d2983164f4a692c2fd2aae163a621cc4304620be2619cc330bdd100669283fb0802426a693cd072121138629a84e109152576aab895c9a4b42cc8488407215d348e0a58e729a43430c84b83fd215d118e84a90a11d5a42fc85684632151347601089409837306c7ad82cb2095346e34486f49a2b089428d81e68c1f1bd43074d1392c6315a5d8cbb11bce0fc46f64bb188160fcc72b442d890e04fc216433f867e123a26fc4df091500663ab80190aa929c65d88a708fff1ffc2494d1192c61512687c9bf04ad34362f185829a171bfc7304d09818e03340164d0587d63932681c1c5261d30fe25f8c3e9a031bac62b4cfb8cee582267cc6e9092533d69fa818299e3398c677c26d1fd133b6b03871897b32f6432a4ce984d209747024ce7a1f23af420590d099cb339413582691c8d3396843826d1c5516b601e85ac99333264135825d1fa533766fa825f1e153366467839f21b2335e1fe84051d6d335652b8b5d09762d62668c6550c5218ac0d14ccb84c23f12661c7671a2e195265ec68f16cd32ee92a8e2c987330e4238802d07a6160a65cd0bd04da38ca659c779076532c6ada8b60995f09a412e8e0a98c756346314cad8a8e0952631d3230de92fce546877927f92f363b386510d8614a2246c4930f0a123463149a7934e2a32569ca5916ce12ec5b549d18c562fca2c0c58113a22b4c27e8bcc995708b40924c999f6e09848434c978042079c0f4804712c924f610480b30b1d02f601e80bd12791806010860103c9324e06380cd191d324619981410585323e2c7802d042a05041804c8d87ce3baa46ec0d1044a56dc98781250e8623725f6d30f24ae2fb256bc56d15ad25464a895b69873058461c4c899f72098484c4c8392be14a263fc73f299d31ee0168c79826e04fc2454c7598de0ffcb1b4c73808616c41308acc8e0b1c1474544e587c6139420e40d7815e035c1f1484787fa211c9354a2f8b4a097c5174c6b897e376a633cfd907e23f7a632c04d04be4e52631c6090ded2ec625d8bb098c309a472f4c5d98ba4d7a60ec32f1839317e58a8a4309762c4262ec3f9219d316e0b386a5042a0cd4249433f867e122a353c5bb0d4d2a7e27d8a9e98af1d8438c4c5585a60b547c54c45841e1f8a621c6a305f930fe3468dda987b0c9415e858515c5183e3078582987702b41454c3988e612c2379c6f30dde262a61bc709245130ce96194168d771d6435d4c318b4e1d443454c2f8ea21e142454971809225c246ec0f111b930b63a587410da1307e69f91dc9793124c2638bc886570cac3984967818e259a196c60b0659307610a8c13827a29a2604c045286620ca602c76b17892fd625d88e097e718a40d1956a961f006c5874bed800e0e9a196c32d050d2fae1e687e297d31dac4644be7937e094a5f1c74506520c025b4cb691e992f5e3af874897a75244aac42598a8e09625e5c2f109251a760f5869c97931bbc2c147ff8ffe1a842c14b278afa2c9a28fc4170a3e1eca5e3c4dd0f652f0e7b88f7e978339dc74183f11cf50e8e41783a28d471a8c34f8582970728645c14bad851e14dc31b86331757068ca9a4b9d8c12124a5c1c45314492da61659040964f16143534b138d821b1c2494b0f804605a2195c32b04290cee052833b05092c36010876112ae1c624d8c5c713612c2e3af8718960f16741fe8847115d2b76105820503c9075e0eb81cd042925be052860d253225bc1f14ad98c7a520a56bc16904292b5684582db1e752b4609c8a6894e729cc87d4acf92be150a566c59725ed2aa62cb94e118dd1cb6174945689b304e401644a18242046410a449f90e621bc42b8861093e128439684d8953f1b741e0887310de215c43084a109b307cc26c4a99a52a51aa38bc65d0e2d2a5e39b8a3a94ff29fc4fe4a95815e0852549c13d02d12a2e381870122e129fe5ab844d16b929f62c684b094f703240164a778d32553a236c1a308d929ce16d8f5694db3d6c16d910694d31acc15f4a3f8ed61c2251dc60907c5288619a828a93db27b42268b0e851b0cd414645298a52124a327d1c70c9e53b2509c99705a60b1479749db9d1e097475449d5855617c24e9c76b0da1274628384fb159906760d0819d0059273e84881771ed1272e4a081248e4b04d439249c7a562105a2f4c46f0bd1271619291c6938703e415149c1852a256a4dfc06500c208524ddc20b2482463c31884409373112c4ee49b5806e0ffc4da49b380b601fc4d4c0590ad5263e09182148217111c0854983808e1fd24bdc6eb069a1c6a4b5c4bf0eb654848e28d6e919702b410a48c98d3654ca35cc5d3062e1ae2461c22703320d2c0f0488d96be2d5430a8b6289e30f7c1ee860909e1222e10a89650fe9214e3528167299a3524016894103420852003c007131d20f6003938a9067001c4d4482f800e25aa0f1c00703c520b6003897a84b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x179c53188e30bbe17941158de7054a39dcab086bd14b51fa62f384bb1b321fa4404cc4514051fa647185df0bca08ac6f382a51cee55845b986bda942112c72b95c8864f1dac5ce85f50bce238c2ef8b8f0f4a08ac6f382a50d7a55841938e5712a11e965308a0700e6385471c8e2f055a027414782791c5a1fc44128bb88d7b238c1528c1f0d7a496c70846478ed61bd42ef85e70bca17349098c2d0da2398c3a4868d0d2a1a644a9885f0c8e3b2c4d78ad30f4a1fa45318a5314ba28e4228821d0a0a4f9c43988072b0604bc9d88a5514a20abc1a68da08fd312ec6cc8073157a2cd4312885c8f4b1dac5308b450c2601cc5038de7054a0d3459b8b510fee08fc37dc2b11f4d191e2f385cd118a191c5318a5314ce297437d89d708ae32b48d68a5108ae088c3ae94111016202443b87a5113e2624a0a88ef14b2297c9818a5a8df7294c0ae85cd054a294494f87e88c8f14e42e684bb27ea36640398b8516861d745018357054a2cd494f8625047e191c7e382e70df64ee2462c5cd14c22e3c5a28b9316fe184c9fa8073140e0a943f48b3690bf38ec16682db1c3e2b446f947e98eaa189411f8647118a1bec7e3461396fe2d1453085cd047a4a7ca0882a51012281c3f4807304dd13065c986a916fe13044a2885f1c22208c309861506ee32ea6cccd99171d39de4a5879092a310a4708895117a9395e4df9316983f379c46e83528d7b4c5c00e86bc8f934c5cab089bf0cd25282127c5e50f924eb426a91dd183e474412787270c661bcc2a04cad847a5722622c07308ae38c2323c625047e191c39d82e6928b465ca6c96128deb39dc57a86f5128a0aac5728e571c6528fe3b5892a928b1bd452b83111c661dd45728cad0996572a37aca3f19aa251434c8e790ece538c36885a70bb61a0423e81a32a9e1bd45df8b9d188939e666a8699147e274c343847d1c6a07c473c8e0e947f28fc73bccb1062639dc57a4e35a3a2465c25784b10b8e536251fce7b15ea28fc65c8c0519a928fe51f8b5d128a39ec2d38e7f0556176c5728e350d021a1437a8b630a8213ec39b8b5a9cff28fc35f85a715ea2d7473d85ed0b7e16f4ae58cd527de1a145ad8b6309f638d412f8fc09cf72bd472bc31114ad32b670792850ed6338c1528cac9b271dac36a4a3f947e364c57a8e571cef1dd465c92c32b95395e51f8cb09b2728fc189cd9306220c4c5324a3f9cee395c71986d3242628fc1558ae4947f1dd451f85ec9cf316f42f64e77a42630b4731c76b0e920c167318311060a294a731ca41060e2bc272bc99b19a938763b78a9a9c17420c16c90c09bff05041604ded8ed62a6a6f5d41f03d611d26f3c22b0ed60d92327c64f12b653a2537c311062629ba6f0c94b0875137624584dd091d376e1ff90d89b930b2c82242a985520b2c16d8ffa8d8f1b1c3a88dc89bb323dc3e84bffa63e260a5fdc41d082e138c51d4a37859641a2467d04905963d5a139c2731fc9199616c95ac873f233c1cf8664946711545fd46658cca44e42028ed2945328dc5148a33089e2ffa514c44b08ae28a26eac04703a6072441e48b998f223da333c6670ba61fa445c86ba9ba72b040c58b509b9f15f495386269b9b3c3c1308f868f7f448c3df4dc98dee2c4a6e3c2eb064e08526e2c2d90592417a646c3ff1919370e01e91ca9b77530439044d7831a135a6dbc3cb0b0536d621e83bf0c622b9a6d6c25d2b7d2a464dc8457152136ae0228c17935603620e5c1d503960852601c57325a528de51b8c17089a300a6d3c44516f136960a0802c9b4712a41d54d9f8c56172a6cecd810345366e57a8b610ba62d7a5e1cf4b059640fa5e0cbc117860fe42058f669b3312ec5c04a87973a0f6a3e8c48b091e1f4426e8a869b2f56640a0c141027a08526cacb9d07c129be1828a6e9b272c0c18a8a409b23181430485450ae11b3e3af86ce9b1f31543348a129b1b09acadf4bef8da630b45f74cf98eca33e25cec60517392eae30286351755287628b93d69433286450e4bddab7a0efa50fc5fd1531286650c8a1f089a2f726b5c5790b3252fa624d12b1ad645325d9cc4918dd29c63a4825893bf29c45d949d982725502429c853046a2a324dcc9df137227626c4c43d08764fac102820f102d361657b8d83862229626c0c60b0c0e2c4a4cdc76b133535f65ac8a57097a2d825edc04317b535ee74389b71f6535e63af871a9aef43d477981b11f0935ae1f98ef49ad31de41d549c78afa15d42c289c69acf15f42ba85ec9acb552447b4bef87520efa5edc03b007e39da50eca1d17b6113c5f74d638e8a1cf4366456596da15945b54d5b9f063bc40d890f2964f356c5934bc78d22055cad04b2796de29645b5896b16812c968fe945a95d72dbc52c84bd16cd2b86a318bb293eb105c5e3841c93d32c9c249412b8afe04aa4bacae113d2113457543d993ea2c944fa897507b135864a584409abf49d42a34b1b9642291425e8b1a965b2cb45ca4d5b96da2bdc2e98b6e969f2d3c16b82c91e692d3e82782cb1ebd1efe5b88b6b15721efc5a745298ece14a24d9c01b13650e862c983a086e712ec1b9497989fa25e26a2c40b1a8912d601084b49aaf167c1904423807a108a28ac60d0a29355610e91d88bd31bc42f4497b8eca25ea452c3191149161e20885869a9f113c97a4c918ce2324221ac3a90869) (ReplayFast.packedGroup 6 0x1de41d6443380e6087c8d24327814e104a15acc19097a303207cc25f1f6d03b637a80ed01f218f41558313056a38cc01a83272b9642fc856859f092e150c22984328a870c4c85f859f215a572c7198035055618f42a18a011fa20f94219d095075a0dfc08e8821086640222a1d0ad0c7a107c5839094892f29840398a06864f03b418982b501f22bfc15589eb215a114c19342b5856a03e4155849713ae298437a80ed1fd648ac3d88a5b089a572415384d5253d125e0768feb0a8612fc18980f90556281c03986f524560eb41cb82a7166e135498b84971689150e0768feb24560c4c07c82ab0dea29945c88a0b00e60aac50587b11c6213162268b7a88e742c41368e3087a30a9c3bc417b85b2420207cc0ed062605ec5208a6514c6174c07c87750a8642f207cc6f5076a03b4915817b14c6298452088f306261bd42b8847301f24af471a85a708de297c2bc84c514ce0f4433f8d4c8af3112c1d6838f14b503e691580f914c111ce076922b02f6298c5208a650ba6298418989d708ae11cc95e8e350b4e11842378a5f098a299c2bc8d4d09f253dc3978ecb10b628e22bcc52d091e1c7c9df9372898b2994530867b09f6432c9dd90c50c2a28e42978d4c88e705ec5208a6313ae184c530417b82f60ad61da86f482f703b4189817b165a15e4580417b81da0c4c15a857901da48ac37a8313056a153c2b8817b097e131423983d116de1144ae492bd1c6a169c33fc6bd18a911ce25f831325aa2e6433f8e3508e611bc5c584fb0db21ec49668c548db311fc86190c50c2a0b645b7908518da107233fc7b1259a5722262c0ed0626282c9f480731c6105ee076922b0dea0c4c15a854f0ae219fc0bd83d11a9a131495e8e350b4e1af424785311582052c7a68f3d07fa315235ec47f080113169d68b45098a0a947658b37158208fc3f444c5a75a2d14095822b054a4a8459b834d047e134c37d8b5087a30f44262417b9722153c96a8b930cf6432c71d925b02ea05eca4a8b8711ba2334560467f81da2e4491586f506260ad45038073043e4694156961916ed0ad62e68b0315fe088425f8775174a554c95e85bd1f7e428433f82b515da20c233fcaff29ae115c1df89ea8c8f14b4247461388ae57222bcc7750a874af4ae544c58f6214b42439373082611bc06483e287a31ec4296937311ba104c06480cf05c2035c1e883e28327046426240ed8d52064c68b928501da398c85e8e3319fe063c3eb90a10eee15e47df8ce3232d03b60768193180a0312260c0a5077b0a64ac2424f89ee25ea124c2cd2169064e37a80ed15fe29041108193060a1dac34d86d104921a143b5869b0da219dc2f38b01125a17942e68b05049e150449486691316236c5ce8aef077a1bb44f5424f925a177c2f286d90de61cdc5798afd068a556a124c24f0189064e07686f50326092434285e716022c1485f8615064f56fc84a4249a42630b486091df05b63d1c09c876b0e9229a20c9c0ed15fe290411086f50bce2c0449685df0bca17340628699283a347c582819315e21dac368846d0cee1a04acc8b9d077a27ac12485410c42192ca7b8af709f60c9a124c92d0bbe1794379873715e62bf41a282b1049205d470f43bd8bce2c0449685e50b9a0a9473b8aef15f203bc1b5d301118d0c9e2f48afc8327179caf394d71a4d03b607681931a2e4a147318cb88327064c18281930dea177c2f280ed1c66572c11891972c724a7c4a28035053a0a54850804b003a0a3c804836b064e1afc36285412b321d4439b81a3207a11ec5ce90b7215204c4a4f43278ed629a48ef41938dea177c2f385e501da1a6caab83270ed61b441de8caf0326130433f885f0a8513062f285e70cee17341888a6713ae298c11186ed08ae294442e8541125219a446d43bd86222982193c69b2aae177c2f395cb147e1b140c982ad051e0a5480481a3217e2e7485488ad0fe220945dc909483271a6c1158de7054a1f22076c6f501da383c9c08ce301db03b418280ed0c8e1afc33b876b0dea177c2f385e511c61a0434281a306222e7435e8a6081db191c34286f50bbe0c9c32384c10c2625142f380ed14c603e63d8940d2b9103b62ef89451322179c07682ad0bca179c3b585df0d02347c0d183bd11b6189c2a0820b040a083c07c86f306ca2efc1a9847d23365724200856481db1afc2f3876b1c22177c6f382a50682068c0768b9d168e2ce411f8e031f7608dc945925481db1afc2f285e71c2219dc2ef85cd0d02068c5ce8e7701da1d745a58b3d16fa08fc2258193251903b630a95c92246112c2f488dd16ea2aec0a580ec8c271afc33b876b0bbe179c2f285cd0d021a144a98589173a184c5318a5314ce297439d89d7044646b422b885d14a2236c2a0473b854a39dc5288a5b0c4a04bc225873b1331184e2ef85e512a616242f384bb1b3220245a185e5020a0a9473b8b35253e2dcc11f844b1f79130619386470dea184c34285df0922179c2608b8e8c272d1453089590d7e1dac2ef85e70c261a140d183bd0bea2e7470887a517aa0a9446e8b37082e2b0411f8119098a1fa60a58f08864f191c35f86770ed61bd42ef85e70bca238c12786810d0a068c1de8b9d064e1fa435eca6314ce1af44eb822308ae21742a0885f91b60ab242ec5e714c6177c2f286d90de61cdc52a8a5f068a13ec92594148d7b)) (q (ReplayFast.packedGroup 6 0x2f2452249a7a4561652396c2a70b220c6c4d392611a7d16a66ea92de8b23179ca684497a63a125a263c5a90ede0a9c7188591063634f435284c70e5938c63b78e310bce39322d4c5e30b51393618d835b0ede122c7188651110653b471a91c69c73255cb03464fa9da193c8e34e35a3ee0bb423a45c58b8a0e9a59ac5fd166938c61da83ab00be2f626edcafd15fe13ec5824cd799ae376a5a8cac117260d1c5a84d059a0a394a6edcddb1d8938be77b8f89036243e2716cf9708163a026f2ce531c9a0fe46f246af97261abc506469d99ee1a726e2cadf23261342656cdc5195937be77c82db1cf913be27884ee9a9706540f24c4981ce03bc5004a738142040a3ffc011003a32ba1f6c3ed189119be539866f0ffd32364f29612950b09542e192751a95257e6fa826d1ebd0dce3ae83728dab31bc1ff8a8487db32341f6447388e609a41358e5c88db257c36a85df08d934ce6f782d11a65387e1c88d60815702ac6b04d3b927a10a2641cad509a640c22f0c5e119053456a298d3a989b066c68a43a1880a0e82350c6a1189938561a5935899470d3465142a18c0e0a8226cc23509b1324e1128c9292db14ec4b64c838ece320a300c2250c0138461008418830b12f40c24985814e2612280cb93170e14045604d898c722fae6578bea9aa32b548c99030995f0e4c6c449e79aa20b76a9882dd140d2796104820f195d25d64ba89e708ae25d44f289e69c1737a41368ef49c0f0d0c579496592ca079a6ddc151029e00b26bbcd752ab106d60da8d76995704e48c98cab05750bf649e82fc89ff13fc5604d8b81722bda05bc0b7092515966dd873a88ab159422a845308a2282269fd22b15bd0a86150954688ab281c22a8b8e8d3f15fc34f95609a670b548854ad59a7e34cc56a4a85807a2a120bdc17b05aa362a701c3ab076a017c95c417b82f6362a096c12d076937be8c390849a7f0b4c16882d51ec529b60a082ba8e5b34fc67b872d134d13462688a6c9acb4e442574c4d872a12ba07fc7210ef203fa4a5c97f12961f8a252c4bd0d1e056462684a4896312bc258873f2a1113b601f803b1cf906d60da84ec93b327646b24da1a95615fca5a4d9983a2071c2b6466f8cde12ba6c4c97f0881357e7a882db21b53566629899297d700b44bf8bea9a772644a4c806e976b12145da847a979f14fc07484db10d129ee0e78a7a977b51a46c441b5836a06dc73e4bb5ab56123a467c8cf05ae0b247974ba980e62fda25ac22709692e0e5da918308aa114450a4a8f97522a3a570cbcf15c211445de4a2385d251b207fc43d087603fcaeb4a1994322e0c5114d37841608140f04d2785d60bb4648883504292b6e56d82d91a4339b412f8fee95b70b64564c26d04c2384a553c2611bdd2a3e56d834515910fce129929f259d06f68c68cad07e606f4166904694670b2483a4a259a0e3da24dcc9b9151e113c5534a239466288c2238a2497530d241a18ba892ff03ec4bf4d0f9a0e449a5dad185176933b633284d3174111963a0846499a334dc8e34cbb82821fca128c02103d22fc48c58151282e094444549e588962792622cc452b9906f60de8ec697432e84ace41d383a6072410a4cb99c0e09847284caf816616321f6d12107da3b52656d045059a436a655c6711829324610a83331bfd322e6af8256988b0b2416c8e2904da41f2616c26d1c81307e1078d6081771a8c05d4a738e7e29ca60cc5d30c9130360cd84ee97171bac3fb46e397161b8a602c25517ce32442a34bd5857a4a5c3fb4bb997aa2d3c5dc8c0497ab2d3c16b8bd497730b2c8228bb91f5130167858bb91ea12f561648f071e562ee613095be974b122c0f5888297430b64acf4b8b85b20b2483c4adf95be0b64164907695bf441c166904a93cf25d44f3844f15bd29ce3a2874b0ffd19963328a72970b54d45348882944302b451040b78c160cc405b87f289eb1cdc27a4b7f8ec233b25bad4190c35232e05488ca96431e649d04a4582721e7a3e4cb210f9229125b9c99119a11c06a8d90cb0e02430a501c33114052d968f0956702292d2e56089e1089a2aea294c767132214a43cf4b3588162cd2584cb0915fd2d0e3168c52966b00f4a724b238bfa539249ec20f12792c262268af8960f101c7574aafa3b631ba555c0b11a5d2a765b58b65089a27fa28fc51f083929ee0a781c5000e00b24eec21b13b929be53793f093e327c469d485f90be2bda535ca9d155612e45574a5d8d061a242c149f3a0660b3484e49f193e22c8c4f949bd9a42426c4de9090894f11bc2538a8694a70fe4852443396da10cc5b2430d861a29aa501c60b0ded27b62a38d0e81db498407649d381ea32aa4d7c141057d09261249038931335647054959876a2bd24a9c76f23e125464f68b1484b708cc12d46ab8d560eb2496c6a7173901ae1cb806a91e71d740cf48ef985a169cab44709991600b231dc4930e1218ea46dcb6528c24b8c6a048cd8796105a462ca61281a298a42fcb6f062e2962262cb91098a282a42ec44101fe4c5a42dc0cf14f520c638485829013076406d47f18d460bfa3f4c22b02491cee31c873a8f930c3c58447a5a62e0eca39dc10105451bee1858ba08deb029c51d46d992be274a35ed3eb055919fe2cb859d218d0a0614082ac8c27169c2f545799316150e303860b0a810b0e0a082c2892f) (ReplayFast.packedGroup 6 0x120436641a18092011cadb413f8092011cadb835b055604d409f85f1048a0c64364961324c233546e2413f826a0d6c023813f063633dc0b0c2ab1b3635f46789103035e28ca09fc135008e0a9400883192c26094c678926119a904d602383ac8053041441a8ad2804b0aac08d8123004a4e8c1d48435073655442f882450112169c0238ee7004a0ea421a82ab0be255442d3899a804b048c08d82ab004a00a41e994130a2624d409a8cf7063204fc12289df215a1dd4753413f826a0f4c18c807f004a144c49a8081026a048c08d83d3098600b42ef869b023e04fc36281a30a862e7469d80b305fa4c7414e81a117a104fe1e98a3f026b0094289812307a604fc09a941315a504d629180250a2624d409183d32826046c155961302c21a74104854f0b4e1a046b08135290a2b842d08a12826b0f4c3628699004a144c49a898b0a8604d22a7c3d31336148e1e981230236047c1ad86c90a4607c4b09869d0412220c4c1847f03cd148e1e986c906b604fc0128513126a048ca09811b13be020403f8c79174a55cc445413fa502144c1e98029004a048c08d811f020a04fc1ad86c909a22b7c09b89830d3a29b4ab98610827f42fc7df90ad1d5a425485084630b3a00f4637881d104e20a43cd945b28d6107c09f451382460f4c01480250236047c15595f7073e3bb41ad86c906323644573856d042a2a4c3318ba105b2335a1e9c029023e0f4cafb859524c248ac67b831a895708fc5a4448d9fb2313c7ee43d3805200942e6806d055649845b78b6d14b22dac3ac896b04422d0446a8cf716cd0cfe9308d4c83830aac5b78b6d14b22bdc5b5810b11b504fe8dc9008805300a40128d84826b047c040898b173a3232014c303004a046c08f839f1dda165409a85a7054a4c7409f86bf291a07042208db50b7218c40148307aaae0bec33485828053048c08d85a7055655a431886c506062b5c014846c83831b1435f82ab11fe2e7431d413f8b4e0aac2f8812b0ae2153c2f58d6107b611f43508513245504d608f80af85aa198a012c11f082e04fc49d8307023e0aac09a80250ae20f8c01182ab02564dcc96a88f6804b04d409f893b004a123418381230236177c0e0802307a602bc0d18ad713b20cfc49441c1824604fc49d848d00fe0094040811b184628ec016854118f104d609f893b091a01fc0128081038204d2012c589004a0f8a246c2ab126507062f285df187104d667b813f127624fc183812302360aac2f88571010235cc10a813508fa12ac0e0831b1dbd0aa62fe827a83830aac2b883e50f660f8c32382a52bd23a34291808f023e04141af835b0926123418e832914de31540e082a916d223145ed86d50bfa2a646914135855615c42a78307095e04d42d3848a9277145c49f46d58daa0db416d8e7291e72c0457e8ab129ae23cc57f4933a90a359c1f1436d807a0db236ad0b50daa3ad2477c35b1d950c1e091811b023e2ffa0d3c483083904fe08d811f05564fac2208d2b263a16e431881a7010201fc09f88ef0b4e554c3a5895d0e824be41f2810512aa00b4119818911e224cc183841d1db6523449d49558052068a477c11b0102048c03f82ab17de153c63d413f8236048c03f808112aa1d1c3a582ab06b61c2c0108c8f005a04fc33a898b0635069e08d844102460aac2f882452ad2169c0d3804711de3b9e1ad83191dcb26bc44143399e323d3473991e31e79069e044811b0882048c2b6811f083a0aac122890f0be21d1c69595bb27d614bc0d388ef06b60c6451889af067123be08d8441055623bc2f84ee18b46169484e4edf95aa40c42e8852f28493b6e85f90951d5a40242ce94389db348cc9ae43f5a25a44641fa91289bbb101c6ee4ed7809203440a9402b80563d3a6f5c34b1bd53b5604580ec8f0300d43c04ed396be27f422b8b5c810f005400e8086820701640814ed185e20952767c21b017206ea275c26d09d53b2620887909d771d6c75d4ec58c160a22398cbf125361cc262ecc5d16a93afe0a580c09d771d745ca4e999ac62c2a5c5c75f2aaa2e2c58546ef94da26bc0cc86ef1d320cf275cc0a5146131765af845116b90e5e1cb8c5c9d6f089498781e08b83170406f4eaf8556042c1c7922a9d07019c0b44de585d226ba6bdc2eb1d0608524f4cb0f077a27a41444a938d3a2a4a68ec50509fd31762c69592918b0aac4624a038d66280c2494c3b8b62092a0e9c1dd1a3a074a5d8cc3b054520d641a8c5d059235ea41ac89709d72ec46f2428d815e13ac41a40ad815a20d4305828c9d5747bc45f4ea79ac22b8274ccccd067616144d749ad935a41fc1658f9a9d1b16949294e8b846201a40164e079c0e2ac2275c4eb07c135e6010865d1af12f2e14e8bca9d0702b419794d31bfd39b60a08e6c9d034dec1ba4d37824a0d6c69b4c2d985a43da73fc2c905b238a2221c6eb088539ee1ad80ec9cf300dca404e6d935e4a5c534427f967e2cc413f8b569ca30aac7284e6384ba3f6a729c5bd17d90e0e62e82d90705244e39f874512264d9262ecc5d21d9394692b8ae08287050c274c0af09d20fa2726c5a30fd938c616c917889ff2e1c27f8b6a9b4f0fac734410ba246042c6d38b8e8a032e3428049dd8f72215c98a953f2a4d1cb6582850715fd164610c89dc898f0d6c26389910b22380c396876f0bc6177418d82ed0ca2))) (q (q (ReplayFast.packedGroup 6 0x37e1db8416817b0aac56187410e96245c05e844b035e2aec55c86390c6a18c40d195350da21794012898b060625341d68923157a0e0406f849f0c8e14b40c98414893f12ec55f8221158e2e3454f8763154902f61558ac30eba0884310874b017a2af40ac84bb2a4a21d444f864d0b9a580468b8ac706061226a9e806d076902f655882ab1586041448b8d1f07f21224012808100fe047c1d58bad005a1de43de808f017a32da244c2ab15860ed43d883ad0b9a2aec1c088c701de0a9455943f98eba18843a5864b158e58044be85cd157e193497181f680e308843ae86211232115cb0b934310de21d443d923d10761e8c44f864d0b2610d40ad8ab30c722aec5749267176e4dd403883f9012e52bc9a280c282b7164c22b82210a720d6407388b124de272408a804d0b6217f401880950bb222243ef87732bfa4f640ad87a8886b21d43d1807326924784559863915750f7615589e10eb62ba41e9c07315610e6e1cd8ab687931d1c3a084f7101a2e321cdc0cf01ee02043f44181958206bc55c839b07922afc1e5891706ce2b0c3ae845713c20efc5168a3907020e4455e8221097605642a98873093e1ee442b84612a4e2b140d1848b028e060c0c0830302fd0e6e560879113c2115c561836786ce28e21b9c76f17b10d9e1558b4b156e2b043168ab106ce2af4b119619071e579c5628ab307562ad43ad84bf0b9a234a1b3cab1055627841b383ab0b9a179c562875b15410d9e558862d055627841c08ba90ef62b12172c62d020a314c9ee83b5075a179c1c0838f158a2ac45d48abc859f13dc16783c908290b3e9b98b8c82ff01b4076401993c2140c3ab81af0446155443a889f0c2a21cc40387b90c961924399872f0b9a006433b8ab118322b145f48a39156a01cc185815702fe0b3c17241af88a2114c0cbcac3055627820b0c46123a1053e3ad8757173100a620e8135045600a43fa822f000d00a608d813501e603c426c8021128204ec07a836702c2053c0a3822b060608bc72888c1005105860108135032e082c07880f702c1065e09a8021029e1fa4115811b121e521404487f50b42017c4dd4161928204ec278414f826a250c0a9813b054a17441b3822b0fea03dc170811b035d001e09a835b0042053c4a080670456001c00d819712ca222c320848306320bac69f400786b631340a7839b06c60a9401081a1026a08ac1558161000e0dcc1e98e15090a1e7c1ee83190be2366c83a82c922050f76155831b0d921a1436086c7150a2e747f0841b18b90f4e0a7802103a6120c2c78c1315bd0dce016807f139500a61558b6d14b22d9c1b98b6a800f0d6c03383d302c20d6c0108135029e00b41cd806706c608ac24281c903a61684003858f18260c6c01486c3076233520b0c35b004204d40a7802d0736019c152874b0e8e561460a816107ba0f4c33a84852782058c0e943dd86b6019c152958502c21d1c60a874b004204d40a7802d12820e6c1b1822b1bfe00a41e9c48307a500a6626814f004208ac24281c90a5e16844df8d951d1a00a21e9c94319a905861ad8747054a561460a874b004204d40a7802d128208ac1e98dff06b62b7c03382a506b600840d082ab0e16120c1ee8cf10b864b3c18c816087bb1d2c155807f00ba519c7f08c5d063604a45d5841487a7053c1cd806706b606841ee848317e20f4a1eec2a506b6068415586752782288c18c812b19e2579403f8d9b1c610f4e2bf82ab090a48a439386810636519c18092cf02c10e6e0338363054a0d6c0108135045604ec240894108fe313411789650c9e122400d9189083623045698ade80cf0f4c08f835b004208ac1cd8067192d0e6e1e982a5045615b402d805f0332584c1cd43d3826a0d6c010814f04560f4c06389ca87a704d41ad8021029e2504115858d1a0608521cdcd3d063506861ad81a086cf347c5f9831a83432bd40d0813506ce08ac3fa8943018e008453d811f07590d9e09a8021128204ec07880f309b203dc07a820b06ce15240d0814705560e6c27781192316327419b8e0711e50e6e0d0811908390d9e0d0822f15fd0bf625f822106ce060a0d0c35b034106be35583b48343008409a822b00ce068418c82fd03b604643fa41a18342076c0c941a1845600840339261026a06bc3fa80f7034106be09a822b029e07244a08ad7035d019e09a847f0456474418d876b1a621a645df81f102a6250403384831a12049401286cc85fb0c6c9308a4905fa1964297859515ed0bf69308021026a08ac2c781a115ea03dc92b807f111506860a38303055606820d7c22b128e272a0d0ca4103422bea09ac135002e2bd209ac135002e0d8c023804904560e0497c8aff05562c040929257076a038457c85cd118d06865808aff29ae0dca09fcec50925005e152813f06c6005c00980110342256c14495850c16124c2c285750afa39dc1d38c77197d068609f8047009208ac0d08e53008e0a9409f877919e249841da8cd48343337c0238049027e0d8c1ad8013055606841c7839525f206bc914930f2b6e12cc17e83190bca07ac19b804900260544237847f083a0f744608d790f7d0bf697c838f055615c423f8d2f094e23040e041af808e0ed40d0c047054a04fc3bc82ab034217c418d8cf123a232c423f822e8343011c024813f06c6004411581a1177e06bc92b94d4835f) (ReplayFast.packedGroup 6 0x41f413685990ef2418c56c82ac896f12dc29188830327064c6bb4523896e08c48188883039e07145f389bf05de1e646dd451d83b2064c9df44b786b6301c07640d5809207641a08cff0faa46a48d584b701aa4abc06d80a71ff60f9483394471cd222b42a6927c896f07640c940658a3a3a8c98b806100ca00442df8255096e148c15684a1062638442a7d0430a870d6c44145238a3a3a8c98b806100ca006c155842b0ad6072c44144b7863212da28ed31d1c5210d44db907e886b41fc2cf851d262e10d4025904304d241b408487ec8a3b41fc14782951ff64a1c836443586b616fc768843520fe02d411890530a460ab43738ae520da147471c8109068a2832291d31700c216fc768861f06c20d8c72b80ad102e18441708882886b41fc01a81050c3e167c05a8521017e1e4c8d48513262e0d6c030822b086a220c10a81c906cd144e14782950a25148604b809520ce27047fd451390a23fea21acea320a626dc83c8703036e10d400c8ffb044e1cc2284c59d07fa525a278c3a120d913be44187f525f2001a26ac2e1068f01640088e11039e15b2190c11b131d030e04a87ef0f2e47aca1d80c3068e0c82266c04528660214451874c898f010401e8e84898716741b644a78c4a516224fc73f240d1226389870f0ea220c2238c04d04be1e0221ad43f26c60c821fcc5210dd21d941a8871a87bb18b41c783ab087611c42f185dd1b6d0f4e7eb82cd1f510d9e09a87f485cb082c0cc8bb0859f14242828b9284cf349c4d741e18aee15cc55141978556131a0adc209044e0d6c0ad81e10303047c419415b80b6083c10482270c82019c2cd4019803228e206fc3b91a9d01c63b087490e2206ba00ccab1059e2b0c9308ac1032e2b1c3ab822100e20b9456280df02b6278400c845700e62ae40c08abb02021f8c8ca83b7157e2e3436e826703ea25da0c0d26115820b3c5618457032e2b1c3ab822101d2188c57491e112ee12ec3ce8b8d157a20ec2378699085e0e04257415b854a037e1728ac515622adc1678ac324c22b040cb8ac704422acc312864b1572056c2e6836713c206046718ab507f2055c2448ab315620b94562815b0b9a0d9c4f08ce3156a08fc1678ac3032e2b1c9308ac1044218943258ab903022adc03884bb157a28b41da8abb023e037c5d74367859e2b0c9308ac10442115c039872919c62ad20adc2cf15862acc3128ab124c22b04110836713c2115c03989990f4e056a1b3c2cf1586065c56392611582088455986250c962ae41728ac515622adc038818128b2266425d88a1157a48f41e48a2d156a2ca455d4181956e0b3c561819724c22b04038844b03022aea172cab1156e0b3c5618197158e4984560822100e212fc2e982e515661bb431284c313c251643258abb157206060c080f7232a2e32172c197158e0b3c5618ab124c22b0425f82e510e622d433d86b885cb0b3c56192611582585c1e942cf956e0b3c56280710ef50b3e93083670556278455892611582065c5638757097e08842ab88750f4601cc18b93b32a79065e0cb8ab6835f2f5c4b18be8832f4984560807105ca2b140cb8abd059e06bc1558a2d2bbd0b3e1728ac515620c5c9308ac10eb60b3c110855710e622d41ee8ac30ba61aec399945887bb498456082e5158a1d6c16782210aae21d43d18ab1062e0aac4f0807327664d020cbcab1062e4984560875b059e08841ee8aed264e174c039819687bb2ac418b926115821d6c03881af05562b0c2e9844b07b90b961678ab124c22b0403889170ebe1a142f988790e922ad4249815706161a3434c8abd05ca10d440582e7047a127c2f38545158603b43ae806d004a06bc9a0449f80e21d7c1678ab10e922ad418581570d0a4984560961b09ee127c43987b919de4fea24fc2cf24c22b041108551054a06ba21ac15710b21eec99593fb070201b407686c307650b96038875f059e124c5588749156a0c2c3428ab304aa08fc7df86c306b63a62167d261158201c448b84bf09762b1455e8ab70ebe17cc34c8492835f27849308ac100e22adc0d7845716962ae4561818105ca0b3a1fccab506162ac21eec58b15760e041df43d3854a27821e4c31909a90e6e1818ed482b7466455940bd870233da038ca3924c22b041e98ac507ba2b0c05e89e108ae01c205ec0bd156d01c65618ac50442188448b8ab7073627840388abd07f22ae40ad86370c662eb40d185cd292a0f24a7b415b84422b0c5628ab7073627840388abd07f22ae43a3874b1566056c93684f7105a2e342f4846f1ac9056e3ae82210c422464437887510f610d491e87a3113e19340ad8a1687bb0f4c562891713a22ada1e9cac1097e0f4c561862d07ba2aea1e9cab70736278422b83d3093d0e6e11086210e96245c15580bd15862b1455884bf0ba60c5c25384c315760e3ca2c81af157234ac1cd858d23cd130e3ae844b25da3502253cabd094e577457644a7957a14f4310862d0c722b0c559835924c22b043ae84a7035e115c55c89e101ee28e405e8ac515621a3c2e983172c4e31ac2c588bb11660e0442c887d2b76128c2668abe894f2b0c253868f097228e4a308873156222d42e983170d75129e562920f13c202f451c4071897601c224fca39043e2aec31c8ab30c5a2b0c3ac946126922ac21e9c223093e47841e98a38893f1e8c43a94611471)) (q (ReplayFast.packedGroup 6 0x3cf409b870916d9000eafb810500060a0c14380fc8007244415581050006023c04b809301220254802900b1f3a333c00b8fff201a165c2d8837f0b5a190c6388aa9103e31d442385f50bf217dc0c48777043a107c06b802d0baa08549e6875b02aa16345d3921a816701e4125811f0246046c03f8081004a041411a80b306120b0c0478da4858757dc07e828705063ac475486431d650a1e848909b0c864262141c67f273903f6afb95d901fa0a0c7588e8918e63a92141cbb319120bd207ed0b3079a3aa2059c0fd049601e403f808105060bfc11a811b02460504016811f004a0b0c1d382090afa02cc19c82a5050d0ce620b95f7066220bc1fd877115a50a0e040823500fe046c091824b028200b407e811f082e01e401293ad071e0b0c4f28da3023e048c08d8a6d064a0a0c42492731bce0ce2161c235042a067416143fbabee42b475690bd217e42a484a85970bf600f463842ff81fa047c20b824b2bee0094082841f071e1e4421f8d1715023ab485f90a91b864252161c2c3275a171417f42c38586510c2bf866d09660e9a1e6d5fb00765104a864309846a02c46d24305931a2b5217ad0992b823ffa15cc2ab160108f63218cca81fb00941d5407980f2047c03f81232baa092c08d8081004a0c24182823d082e0bd48ee922b057203f41d542f58462050417a8a9500590ae61188441079a0f2c2e482b90eea160a11ec11f04960c1403c807f2baa08f403682ab2bee070457b8b6d16de35345168cbd0ccd0c16182927286730aac0e0810b07b642cc5298ea8861301fc670430580fe338404082a5263215cc1af8547065a0aac08d82310afe387c2e3857d270601e408f807f02465754125830905ea24f41fd8c0306721fd41824339a63e042c124430580f20a9498c811f00fe048caea835f0b8e15cc08d82310afe387c2a3832d010215f4184893d07f6300c9c1830500320ce41a943fba6e633e454343398496047c98c8573023608c42bf8e1f063a0ce462a814b11890c266488c42860b08c4765834b130e138c645407980fe00943b5807884a709ac623424b804a0c4c6718304845b335c67341ed8012012c13c828f04ad069e3a2873f0a8e3b4207fc73f05da29a203ec76b063224aa03cd2851a2e29c2034c2d721e5005e80b80791f420aac034901f002e386403e902307f603fc116900304d20b4c16a81ed1e3e069c812407d80d2005c70c8e9504da092a00bd01f00d23a541ff80791f4208c402e8123023601f4801835b201e0a9416b82532b7e3c7c1778017111501f60348e95004a408c135824a80d301a481183091c32407c2d280791f420fec80180ff04d212dc03e40698612407c09081191c3209b42d280791f4201a478f80ff00fa05d4810407d85560414526807d088e291a034c3091c3209b42d280791f42041409b806927fe406a034c049046201a47458d0901922f4a184c079180e3e8203cc079004a408c1309017023e3a54125d01f07fe56fa03cce1904be013418490230a42092c81286c900f1092e0828e4c80f300d4026810504be01e43c487df055648a42d58cd30495148601a804d020a097c184902300f21e243ef82ab2006148481285a70a9e17ac2d5824b05be29ba2a7d01f0612408c29090250b4e400c12f82ab29be40840be88f1149a0b145258ff5089619a473b8a468613097c01a804d020a16c42cc80790f121e3c3ef88911b82176416f86a906120c6c801454d836200621fdc2ab0b7e48a41fd9024845b009498789d3045a395a106c2e90419148e18180ec8a430b5480144b782fa40821fdc2d906b6403a171c7dd19fd0196032804320bd01960328fb507f641f42d882610b3241b483f864305c50fee25b810520be01947da83fb275e38a2274c3ff021228ba25bc0651f6a0fec714825f096e148482f43fba0be12dc023802520da01947da83fb1b962074414852304ba144c821907720c64ae42e7945b217628d4607805900b6419c20f849120e20d8427482148a4712dc012852187f656fa289c025075258321fdd06d07f60f9c1ff907920ce161c75144b7a0be01947da8d0704ba153a06ac05d1a31019603282951ff60a3c83f859f01aa38a4603906d20be3a8c21acaaf10a1035603280d520fa12dc83f861f053610d475182a509e2028c1ad856b110513c61b08214896f12dc714907f208609a401a859f04761f6c412803520da49ac82f44b78a42019414a8ffb051e417c83f8851136e237a21ac0d520fa26dc21a40d5896e410c2788e2900ca08f4818907f19fe1f548d485131d4603541698f38896f148c2788e2904da00d42cc8065052a3fec1478cff0faa1f6c3eb91a910521e343bb88ad0a9a418c0ff8837096e52dca45821f269915362788e2904da019414a8ffb051e33fc3ea91a9115a419c2918ea3014e166414d85c9280e41fc2fe827900121e043c581050ad63ce40ba90768a4713c4714826d0b32019490f87d52352144c83f44f1a0fe019414a8ffb051e13c4290cc071d4513c642891a9112613c20ffc59904da07fc67f44b78b3209b4027878080cb12dc03285211c5250b45f483130a9d12de25b8e290a43019483e877920c633fc41b87d7020a148a25bc4b71d461484032907d0b324c64023942d0b8e4aec08281230236153483681a90c7e417a2a6c65906ce3492291c77700ca) (q (ReplayFast.packedGroup 6 0x295c5af8b311b360884253452799621a6466a40078a4e001a2c4c0c7038a15ae2c784a08aaf220c75b81190ddd04f615582bb2b122f5409e89cc85271894149430b861608fc137454fa3c6108c48d946a8a8f197438e454385d25662290c10b05560a0a1f5c52107e20fac8954521986a453208dc20b02350676303819c89ff167491a44ef8b2e520a1eec99107b90f3e1fe8ddc803f007c1e744e38416384226ec0030769131e00187b081ff1d2c07f44b780c21f32259c34d0f5d112610e8590887700940454439809229ea1fdc22512cd0f9e3ab896c879f0044657434f8dd614c41a7886c83eb160c1e7860e837f07d40df43db80e64ecc9e343cd8032362c4f540ab87c202ac1ed439d80060e66155812886e704543d3899886731a1c2f286d2865700d401f8df680d301a47c142558e4218d421d8399073a1e442de8373055908c62978adc80573e6c7b982311d0a014412a8f99065600ac6fe42559f363dcc1188e8500a209b413582611bfa3d3c78a8255285a0ba42a142559ee609547cd859d04623a14205837f103a46a419c42319ee608c41958dfd005656fc7b984391f3508c67cc8f7304aa3e6c2ce8231079a37f408f83e704c23c548d78f250bfa3e2c1fe8c7087cf341c7b943cd840e3dca12ac0431ee500ae12f82691e2a00ac7a742319f1608c46fe8f73006e3e6c93588270fba167411d82311bfa09541348f4e84ab09547cc82311bfa00ac12f8f1484ab08c41368dfc8463095402f823084ab0954118c2311ef109561fd82551ee60f341f38e85008a010c1958f990c7a2b3463985ab1e2a0fec427931887cf0f340288f9a879b0cac7cc85990c7a098478a8f73023a0fec7928c0704aa0f9c7cd425585563dcc1188f7904aa5832118cf7306563e642cc863d04621124a41423186563e647b982611e2a01741188dcb104e20843cd91eb07f602242598045083e3e2c210848b079a3e02259cf7306563e641188dcb103e18f42cc8f95096e3e2a118c32b1f32098478a805d1ee608c40448255808a3a141ff8f8a84630cac7cc826b032e3d3a015c02b054e08c4015c5bf04aa0ba41818931005508c614e84c7096616fc11885eb0bda1bcc2a244c7853a150c17494db25c200743f986cb0ca64af225bc5af10561ddc42283850baa12e422c418f84da013c01a878104761fb40c781ff043e1f543ac92d71ba112ce0f0854288bb151407644058b32190c20291b709390fee7b983fb1f351126447843f904a50c21fdc32b1f320fec135843f1e9d0fee00195bf00a20f941f883fa888b01e4441443f8606000c1958f99181e00ac21f8011008a3a1402882c904c201946d08f14887f000c1958f990872020cadf805d04c23c5221cc3fd1f150a26153828887cf17f4263949686573dcc7c5802506560f941ff83e707f73a1404f8f808657009419583958752022a195c32b083e3dcc2d280431ef24fac98e837f164a3c52195cf730b4a010c7c593a31ef20cac7c083e708420dfc40e88292356173c7348f151aba3c92195cf731f160cac1ca43cd9f363dcc2d28f8b1d0a0e9c79291f5089e00e21d3c9f523710e567c58f7327463de41ca8f95008616941bf881d10523e6c1d38f1521761264a2d8425146a16d441091eb06d20f3479284dd0f650f366548ca70bfa355c8fa87cf0eaa1b6c43f835b0fa60abc44143a78422150a1cacf9b1ee6010c2d2837f103a46a41ca8f15263a0174634828f1e4a21446038e84872b36b47a7409f808a027a1c8c40b16a90ce614a828f10a23c92195c3fd1f350c26162806485ff15fc4c886a3282e1b5c16042f5803213fc68e922e85871d1c6128c228517480c076407f808e01fc045808313660a2a03fc11f00fd0a2e023807f1356303c95d848305ea3854161828a85eb2a6c70e874113860ab2161cecb1bda2caa03fc48317e2011c001822517f24a6c20e839f0b660be403693091bda01fa143c7012116421437e908885072a741418a07088a2802141c44908a62dda133c439075502a605482a11d8a1512125c43b054210f20e0c26b1911067614c95e88237082419540fd8eca020206bc00301d90206115836480ff0aac593400380060d8c08f82a506b6048c08d807f0102009403682ab075649841c0877901ae0c6442980bf2456165407e84170b8201e460d40fd95ee2d9c5b78b6b17ee296206bc11b0246047c001835b004a0c6c1b1808101ae54d403c84ee81af047c001835b24c202fc152802507561de4091811b1b2e035c7768bb881af000c18d86c10246046c6cb82ab06b6498405f82a5004a0eac010836300fe02044ad8b9d0b822c4c3a880fd072a0e4406b9601042a0cdc56b8b0f0dee28741ef40fd8042068a05fc11f0246046c0038366816706d400c40798d66099a01cc03b28d5000e03c824b023e0094afb80031d623aa47598e891d4a005e3218c728007047c12580b300f2048c08d807f010200940018017011e025c040807f016608cc01c80bf033a0a9464e4039807202fe152828480734f54125807901660204119807f005a4f3408f812302360aac0ce82150b1a0a941af895b146227a420b90a517ca042a00bd5f7055604141419091213642647dc82870b2616c400b80bf0f2a1e6c3bb8845113a175422e845f23fe4a4c354841f0a92423c2fa8aab0381005e11995f70072) (ReplayFast.packedGroup 6 0x206c3038c4a8c7712041bd41318cbe04c4a4746158c2a484231bc53d0a7205d448086068c6b00dc0208c2a86f723f41bd890b05b600bc16682d911ea2694474440d90d6208c6e5437b91fa242431a891506f6240c206886b11320b6446882cd11d224344e288f48c6b23f4484837b1902240a1bdc921007a0dea319c53b0a7a14e43568be086f7102c1bd438d8a7e14f41c6440d881a3322204c90b122a10244904615a3fa206a307c59d06f9181e29f853d1b7114a61f888bc893703dc1fd8c9a84a7183c24d82530c0e0ab42f38227181214a442f460f84a6022a294c25d091b14a4246449b8606094c4d58d8523f2126a303c60706063872303c25305590c3630383170619181e37d8a8884a70c0c29184770006047c012825316a917e61c0932a827f04fc2e187fe8bdb06641a581e48937126c0e045e989ee08ba2ecc24d00d516d61a18d288af339ec6f343c58d9217c2191c32300560b2c0324323859a267a0b9c18b064505b60b681730789156e0a5820c89d313a4afd44c9899224da0e0c1c1191114a629483ff08163f92294ce9307fa3a3a0e0c1c11cc513a612e826b1fc5132e12e826b1fd9132612e826b1d21126e24d8769081624da24dc25d04d63a442058fec84a7094cafb443394b22dbc21989fe89330a74ade44878cb64b7c001890e886b08cc2bc442785a63dba132c2d5005504fe3bc95d7077d02de10c9506800f04e407f82650d96001c09f80b70a8a291421382eb17c5001e132860705323334a9d8006884f1b2c2a28a450dd604e407f8ad1148a38d45014265827203fc1b0826506c6109a132c2eb1af6232c968829704ca194c2b840a98ca214a2003c6cb046602a418c8361000e29b45e682ac884f464c5688651025510963dd8cf487df104424343cf879e453c1f7916884974fac4ad824a84af18b49f5885c841b3d44037cf611eae08347af84251cea072441091eb07423c6c40f87770c860ff42658df500de01742ce80510c32186c13582950ad21be479d8257285a17542b9857f05d21aa43458882884b08347af8f611eae190c1fe84cb1bea01bc02e859d1b9620848f591f5022e3c6a1c5c59d07e251e4456420d9ec23d5c2658df500de4c74147805d18d23c6c0a18c071ce9050e2ce8434802f0ff400b406f9e1613a47a985b500aa010c7b0859d06d208346428c8728622074410882923d60e2ca2d841f1eae0ff42e78425084e3d547ad806f146a126424d91b91eb23c6c2fe91f51aae1f3cafe863d0c8a19e436d921b143200ac10b847d0ab501be2748f531e1650c440e88290b6a01541c5849100de2764441406f89d23d4c78585b500aa50c440e8829071612442658df51eae173c7aa8f5b146a3d64a2d841f02863d841fe882310d60834010847d1eba10742a585d9028a53b403784c90a1a06a421545d9899637d4022820d1e520b142678f3a89d33d5c7858f6107fa13a400b8f5e89d3132c6fa820d0729132e274806d12be3d8426595be89d301b410684e902fe0ab41b083631a0e33742df84b7053a48a444186b31bc913a67ad803700da3d842ce863d0ca2194c7ab80ed07fa49ac41091eb23ea3c6c09f8f0b19ba13a473a85d919be1b0c524876d163517660528493054e3b1209fcc69052a006c0d3813e89970ff47ab420d9ec208347ab83fd1ea108367ab820d00060ed4082820d000637d47a88a2f1e160a9424b420d9ea217640128df5055604145178f0b0996169c01582d51e76083444145d99ebe0aac7b085d18c862d7a196c29d262d046e14a832d06ba0d7c08d89ec8b8f3aa42e2c35b1d790e4618a94a685434354028910484cb0a8409f423d87ee09920e4c59718dd070e15580ed0bce022a091c11f004a3224afd89370246165c01e8025020a1da411e884718ea107c2a4839c82470094afd8c89023e24dc1ff8003121e52148b08123020a1da41c8841d038616840e4865a8387322401e81c287230094644811f126e000c1c887688387070c16d90c903860b5c5e1872719320c741928a1f2015070e0e18f088b831de45ee45b180ba308400192b88b5b1a7466844cf86c220f2253c4b92be906c682881b11d41111e7218e670dfe39921f5d1f906d7047c4d5427f8006020a03bc36124ae04a2018c10900621e3c3cd807700124802094c3eb036a0a941558a5716be2d5c59880ef06d62d7409482210eba129c18c827f167e16b46eb81570d821fe43fd880710ee21048fd812f0aaa4cc42678b5907024fbc5ad43eb96ae0aac5af8b55088e06d415285b107d645b41308d9b04da3f9418c942d1cbd0fae5ab82ab16be2d5422385b1054a17046cd83ea8b830aac4468b5716be2d5422386850b5916c615585f10d9216b21b5c36325fd06d61b581b48b5f14b4259436b86c62be42d792610342047c1528af514822bfc19582ab16022bbc077836b0b9a2004998884310761ff4437928d28c235aa0dac1a106b60d8c15282ab15de2be45808a4101de188c2d7926115fe1d741108af500063adc00c81b509ee3144a1095048b5f0aac5808af929ae111c97f8af68b5b0d6c5d0866506b600841b182a504560aac09c81351282054c00385891cd9166e3428b0a8b23518443988b5097e1d6c9aa869104c6456a003c22b06ce001c014808087d70fac1db8b6116ae2bd45988ed91a81129e65882ab16ba))))) (q (q (q (ReplayFast.packedGroup 6 0x111684a817f1c6600948568775088a554415693eb24c2279a222c04323ca42fc856863d08d23ab422286510ca618f4021859d132231bca7288210bea17ec8f590a90c364a6437c85e11862262419291de88d31944329863d02fe38cc02190bf0b3a479401290ad008a144c935882123d647d4804933f03f2092c989926b104247ac31e89910eea539427f802f0bea42a42ee8ae3256225bc3358bc8888b2c8c804428385062d0c22a4435952226e2211c18101d9074621d80ec838f071c0e8821488431af450c44059b8e37fa0c7ce61228a063c8b7432989260ca43cf43a1888a2b521b9c2d705b200aa185d50d26ae1012184c2d506110c169f58bbc85bb43e4142c6fd21e909e611183728393039c08a929d26b9050eb1587e506150256afb8ea9200a42cc8488095098504f68fa885510a1027e7a18f3d1e9a03b40e486431e960ff431e8025055a372c40e8829235604f473980450a263cfc9f5809f1e82173c2108f091b4e0a5478c409f813e104411782dc827b0ff40e486431e96372c40e88290c7a0094156828f028604f478c82851e12169caa88f3f0496173c4f38f410a2a08ba09ec0431322017424c85bf263a31a41478f19071604f47a086130d8a142a0e4cf4d07423c640e48e7307fa010c13c8df30a1256fc2fa825f10ce3c2213cc1c91ce60e8478c82791e96010c1fe80a5008a047c9ee85130496539430785f50bf620841828f4123d6169c91687b30c3610ec23c86f9086a20521d0c0431e9a0d4e1fe8b22855302542d289b4839303b47a6859d03923d2c1ff803d016a0aa47848c6f29ca20742b485fb0bfa20a47a08f1906a60ea47a38f3f00aa0e2451a841f074e3d121a9c95b054e2d7a154cf4d00ba4c74634828f02863c620e4c1c9104247ac0768f4d07420aa478c805d23fe3d0405894c685533cf400b8f0884f33d3479e83fd0c86164c00b8dcb1e1220848f591f51e3227048ff8f40846b089c2f6413d80563cf40218323055e372c41388210f3647ac6ab86fd1e92153c7398235027a3d0211acad503be029c92780ec827b00ac79e83051e3217f40218323046a2b5404e8b231b9618f440e8821235247ac15482791aae0c7414786f90dfa0ab41a98f49044e0d7c234813c860b2b540468322850b3cf401585a315aa0c8c20582851e320c9494c8f41117e025c2fd882106da47ac0d4861d0df20c12142cf3d081600ac2d18ad50bfa3aac37c842323c606a451e408d864a2b8c0528c3d0b0a0a1416094a11bfe00540af84a10119142e35f8b9d0015136e02481371d150e6e8b486ff22d50e1618182a7070a4c74076438587360a9c3298303044e29bc0d6865118620aac4c893ad070a4f3434f82f9041203b44d585a11a690e161d282ab070a1e7a1cdc2ab0bce0e6a24fc4db093e1b3a26dc9911a2511a60e680cd018e15aa233c003139510362838b7088130c5c3488d6f02ae08fca0243f58e3a1a2432e40b9890a1e145da406180c229ca042c085017226a49e743f189261cdc6ca4033941627e40198a06879f161433743c79cc21bf472f426585a609921ccc3cf07e905b60b6879f00460a140a041f9814a4f720c3c45704461d6c03984bf062e51649e381870e7207e40f993de840f48dc103438d9af6365a1c3c0ed004a0ab21bdc35106f50a1614b8284870b303c076437b8a6219a411384b326ce0b021bcc02906c905b614c9574800300040b642e780023522171c00109b5098e000936a840f00043e541b780021eaa0d9c0010f0d04c6000887c824f1bac66340b980b64f3a02bc0b9003100ce3ad89d7097e1aa411082df02ae0c3c348803310e657d427b8057141a049c00c814b03061adc3db8677100a25eca859528824f0c6c7654057abea13dc16f8d5509f600645028deb00ae27ea019c691061e055c3ad84bf0f72201c45a93fb05ce098c4f5402f873229fa005c5a70ea2160a000c8f90002247c005892102ea06da000c00100be11ac0d94001800223ea005c92106f600cc0179431103a212c8d5837b0016169c0d98049000214fc29d853d1322240c47d846908ce04c42de800d024e15bc32b88f509c631b41e385830b6658cc482400b801624720dbc53d0a725404a18400b801606cc041c4d5023e4ae2005c207123d00161718826800300140008921001618fc414881d0106310445b8dae810718ec00589210c6a000431f8829103a0df42cb8dbf193e18dc625400b801600141bd890300671204017400b9242185400081b328622074414838d180e3302000c00107ca06cc29f853d124224242ce800b008a00941bb881d10520e1c0258082800324240028903001600940d9837b124200044828d15261211f431984071229002e00289211206247c2ce8607105220744578033080e00bc23f8914800314fc29e859d07e214a428591ab070e20740004005924214fc29d853d036e11a42338005001506de29f853d109a1df44158823070a0e1c2b18d708017002c2b3947d070d06ce1bd81b3005e120c4848921122a10240d9802f12160dec45f882310d606dc47483790902240a1bcc921121622fc40e884b06f614ec29e84692946049c47a872706f20c748f1890c83670dec287890308fa242c490853b0a72102448a81b3081a1432287c90b124257cc3be8823117e24220dbc53b0a7206dc381850e8c7f) (ReplayFast.packedGroup 6 0x155443a87a302ba044c9f280e715f21c84577415d876e02d420b40e1854e2bba040c0eb15f613dc4f580e1010103ae57f821d09ee03ac4f5815d15e902060408af082bb0aac5808aff00060ed426385cd15f2535c311950281d703ac07380e915de2be4b0c8af481d72bfc57a80eb1b5249b458483dd160103ae0c68aff043a21bc43d88612a3e11848e88af105c62902070c15d0d2612441ab86dd15fe08741558b01018a03ac1e083e711522be4439862101c2215c2fc844081032bfc1558b0114820a9457783590c4a0584581876b0dba0c640408341079203140fe867700f9058611084bf10320f9c437868f0d22218457d8af102c2547a050c5e7014102ee74382611d3d02e62b880ba814b0b7487d40a18ece2dcca68406183b2073c0ed93671aa600840e280490302029405c80a112d225fc4a0843900c2068c1d981e926f62e840c5869d18bd07a64a88a1119e231143b7823301fe1b320d1c1d9004202e4050843903b625a405281a315be1a743278484834707a42e681d9004202e405084390092073c0ed9367128225fc4b480a5038a06046a9823309e6058c371854b075a2c5453c8b9b142a2eec0d18b9e84670c6c1d6940283d3076401080b9014210e40528d5317421a740b1922b0317459416c90f282c713cc0c540b9814a073c0e28d5303b20084024821501720c6c2c782ef05e6058c1758c9301960a0c5d0418b800e32aa05cc1d909e6073c0e28215014a06040ed8d53090a07ac05c80c70196029c58784a9075a062c5d041a380e6050a05cc1d90ed613cc0e781c5042a02940c081db26ce354c0108049087216341d6800f03d2003c24281eb0ed602e4328824508f6068cadd8b831741068e32881a2817312140f580210172151422087850de21f0c0d141e9839e07140c083ad03b612140f581d91aa6008436683d518fe068e5088ba0814b073c0e2818103b2076c9b38d530042012424082ff042a159c279876b0d0a1a0434386c90d8246441da800f014a36ec21c89bf0d92068c1de85610465068e364802107aa0ed436083bb03460efc2e58a110e8e2eb4161841326f60dd20d1c0210346189c0f440a58042006c05380a5161e30344a583bb095e29dc93a83a28acf008418d81670b1e0bbc17981631926032c91582831cb2343a17fc4810cee073c0e2818103b2076c9b38d530042012410780a112d225fc4a0843900c229f41d6856706364fe42b58cf10be2590440192f10ca20bfc96e456b96062c4458a8a4312a21b822b3c1cf038a06040ec8021014210e41d6804903b64d9c4a0896912fe01842408d5309e61dac8c881e9077e0ab21bacc2506e907a636086c90d0e00840d18233173a07a41dd841303163a0225cc4b927ee4afc25345639e1a0b5c972454f8b0a24b2150c2a11d8107560ea850d01d907ce01081f280530d0c014430f861e2f1a29fc34911d5061e2e9818682cb167c8fa406b82ca01aa146cb9d051914f608f92028a1f15cc287453b8bce10ea0cec6510339007e00e801e89c701242714129855604a229ccc15033219c419b42ff8ae60bfa294c4bd13b9149e4648b8483eb26440fa45158b2e31c21cbc011072d132e60e8cba8913132c3b4446d8b4e1222038c8e300e106be47181ae86cf08ac1b34339867211b2287c57f1c3d143608f8c08899b047c266423384663672194c7071b110bde53482f7065114261358f8689ff027c135825d1e250b1e0158065058e0c8a27ac00f0115130e98d8a1083e755543418d1a837721cc43887b9246e060c0f981ba88f315b413f44698d3225f21a3cc630f0507a62be8b9d09e902ce0f480b28677047c06d406f85a60b4403741f9808a07e462c8347067508f62cb823c88c7177468643098e3230a2005c651001509261848248888b010c01d8ecc877f1a5c2ed8d9e856f0efc1ce42b186a2111212dc00324ad0956249928504b61b420e9c69b12b9062e5c18db3141d04a6317862d2a71034600d80111146047ca19856c80a72e3c0298b94817f3b4cb0c89e6816f052c0ab869105624f4405b402983164f0a007d261055600a42f8800f08c604a407b82a519622bd405f81d301a102fe0148af5055617c4007835b017d03462348cf0817f32c41558d9b08c60c6c5a782e919e100a60078463025203dc152835b04560aac18c846929be00a405f8af5055601dc62e80d1003233c4ae68527069258045b140bf848a1b247724077a6f61b243324029a9be04a407b82a5063211a4007846304560aac09b83671dae06840338c5d19aa3962007c02929be01dc014831904aa10ec487812901ee0d6c0108363045602fc5c284790d8233545ce82b7001d11e618c80bf1836365c5c24029825203dc03b94850876243c1ad82ab1b364984658831b0052440c16b8f9084ab01dc21d812906c60d6c15587912b2e0954318944908f2366c1f6841716a911e6010800e88d31de42e1844083a70d6c010822b026a16241b34029804208ac09a83670052163c0e94463823e022a222c0211c7249c221ec00302510f5621e8bab08810cee01092af014a07140e784d9005a0cec14b813687970f2c6f041e183c24af213fc27f011103e667480f91c55045e8568445217a045c84a417f89320f5208bc17f1c66165c61390bf0c86372c00b88211f7e47ac02e91f5201204744e0811708c5)) (q (ReplayFast.packedGroup 6 0xbf496d8b9508aa148462e8685000603dc07683671cf61342013c02916da00640138b95044e02dc5cb852b0d0a0fe47658351171e2e2418c84f90a620d3c9b382bb0dc502de0658019004e2e54531805317024bac5c7822109760f0443987b9100e02dc09f931506322c045a38073025e28241528b388197009c5ca801900522db428192eb171d009e00c802726122e3a013c053170200a45b68a6304421d6c0138b97035a26041a88b8909f233ec25c40278eb6298c0298b81097a00a45b6802710e622d41c8402981962e5c9308b8f0052298c07a852f1ada006207ac0f501962e5c9308b8f00521d6c0298b810d52298c25d82211ada19ec1c8801925ae12e4252818516be22ec0a384fb070201b442c8b89075e128ca2f92dd296103d6014806b14c5032e0148a6300d603d45c4852d0052298c9308b8f00a62e044c881270b9a2d7c3ad84bb044214a443989070032089c1a8936726e617fc60092a90826032c5f58a3a824f03d45c4852d24c22e3c014875b00a62e043478a63097608844c894730b1623546358aed028e0e0403684fd00320d4446e823113ce4aa422040f5a4c22e3c014875b00a62e043478a63097608840ac8765130200640a583150d6e19dc4ce4029972a049c5cb802916a60d342214029972a03d400c80531702298c9308b8f097608840ac814b00521ee40cf818280532e5407a80190686298c0a581530e46049c5cb9261171e1f044098a75005205cc5c48b47055e1ba44944153824e2e5c5ca80f500321dac0298b8114c649845c784bb0d0a054c27e899d1711054e1108553247216d2093cb9501ea00649308b8f00a62e0453184bb033e238207ac76b024e2d4c07a83a4824f298c9308b8f024e067c09fca6300a62e0425d8116824f049c5cb805317020c0c18c8b4714560d6c29780fd1711049e09f876b00a62e040d685330d0a3b2c4c0812706322e245a98a1b168d04fe3b580531702298c9308b8f097608841a08ded09e60c0c5a3813f172e14cc342812708ca2d4c3fb95831262202c0a38424827f0d145a980f58a5e02f611a80611c2902de0b08b0080ef49845c7406786b61c12029ca6300ce014c05b80bf0559019e0298a0900ce2e5405b8b8f0442518443a87a316020c5c1ed406b862e2c02029cb5f00ce02dc0298991000602f415280f500ee03dc24d813f00d503d65a38b95171e16445804077800602dc029899100ed02f60018067172a02dc5c780531322059c0a9946110de20ec0aa810f16f202f459c80f50bb20fea0aac003054a2ce405e8c9b16f102f605e933082a7014c4c88003016e059c03b810f80062ab43a7838f137654b203bc8dd0a41019e5af80b700a626440878b0102c2019c03b83a9135633dcb0981f10d3a0ab402d815b03de02fc4cb4077821e2c040338053016e177c076831906b6251415680bf0d922e840b1807680cf014c0878227000603b4364831900ce0d6c1528556821f1a6405b8d1f03161dac5e286cd0d020d6c1da83ab0006017c18c92b9057e233a05bd30900a749845c7801900a62e5c1a4814b1ada2e5468f819f016e2c041ad820d02a6196c09a8a09055a01cc05f8e40816f027c32d80ec80a7580c00c814b033e014c05b8b8f1322043c596960116be00942f98e7b0b35043e4be8b891322045c007810f0be60d6c2cd410f89fa08645ca837105fa21bc0dd8155107602d48f382a516f22ce4ab1937316d902de5c7814b04321a9434c8b47172a3aec59681572aca02dc17e8677049e2d4a029c19f2c060064087834106862d4c375859b03461a9402988e508a9068e504819f2c062e3c3b28019021e0d041a18b530dd6166c5af8b2d172a052c10c899112fa2e2427e837105fa06ec0aa8057256614b46ef8546833f0c44580410f94122e3c0a581a3021e2e24234846f23a2014a087c4fd033e3aec34c941d06b643d4087852d16d9068e5048b8f08aa02fc4f38ed316724d3c0738b892bce13f40c682e7168d062e26e937d13cd043e5808a6300e6043a0b0c31114c503ee1a480fa80af015c5b6415d86460b5416340238046004c115846682270c54581411186b603f6113819b110201840f240eb8a2e4c6a070c45308a20ae44f540818102146407589eb0102006457f8b050692038407dc757037e4f8a075c08100322bfc10e82ab1602146458282a515de189432580e18a2e2bda040c01915fe087427b8afd031a020407089eb14820aac580875d0a5a2bdc22881f710e248dc9e9814b068255c405a80fd01cb08ac007825b0369038e3908af881c30414040801915fa063457f821d09ee14b457b83cd01b6114c07187230e561d6c3ae8b0316021a1407088ab10ca21a443087a30f8e21bc0888ecf0aa205d452040e1831a0ee457c862d035e2bc4070826302ae2902070c0e701c1038e57f852d15ee114c57e818d043a24bc27b88d90aaa21bc438887510c220e43d1811302224dd407280e701c600d457c8aef0aca1c844e083b71d2e135c20793210bfa1dfc13b408195fa006457f821d09ee2c1429a87570dba03ac57d808115ea03ec4bc930d08ae2c244308b0110de129c1598b0281f700645828af5010204140758afb15fe1d5c10e84f7076e057422b8b0916021cd407d816101da4f7420b41618606065c159867709722c0a0aec3b701022bfc3ab821d09ee) (q (ReplayFast.packedGroup 6 0x15c0089379022e043491540d181a211aa086c00b024e03b400882ab0ca20ea402b86530ea24de42d3899108c60f2c09682a7092e4eb45ce868d00da19dc2e6819f016a104429e82b10219067e008865100ae194c0af419d889a296c25f8b7a82bf4dcc618412d855626ac209841708d6016c02c81d727b9015e096819d1dda049c00580ed075200440af81af033e015a0d7c1af061a1f220d7cd4d022d057e093800b01da0ea467b8057825a049c005801102be0a9c930849700ad06764c886530ca21d440938463173a04b400580ed075200440ce86a714de045cafb8d4d033f4e1423e84b0833b1a940af885f24c2269a0afc1172bee2baa0a1d22b022d015e02b859510bd04b600580ed055636aa093c2ab00163b52008c00b0386004406bc00b070d004600581d101ae002c35f8011025a049c01480ec825b002c23580ec824f177c20b828f0a6e1afc362800b0b4e142c5ce829d060d035e0a185a7024e55449f58029001604b406b8c0f13561afc362835d0a1a2fec20e84170a822e74a46829f09ca2b5a0a1c12d0bbe169c093955127d6050c005828f0a6e1b141b282051b9e0ce20a1c6bf0d8a002c0ce8254825b002c0e8412781da002e0cf86c90b4e002c96a81270285002e364831b025a067c1ad80210bba002c0af855f12260bb460d412d833e0d6c01086c9035e580c0968957037e48aa0d7c35b0d9206ba096c6c90b4e06ec1f28029025a067a0ddc1bb06b61b2409381afa5aa057e3648b2b180606ba093c35b0042049c36485a70a5a1d9495493650966151c67c95a90b7a16fc18d830119ee080c107815f085a556420e41bf86b61b249bf94f9063506ee364833e833f067c364964106b600842d385ef0b72300c23685bd0b7615fc6b0820f078a1b5c18d95a91865067e0dd819f0d92169c2f785bd08764b0c33b831b19ee500c2b5802f1cb106ee36489d4833f1b24b20835b0042169c2f785b9180611b42ac4127824e1b24298822918062cac00592d4824f0d6c36485a7024e17ac01086c90016067c5954127844e1b242df831b024e4d9c393941704a201846de4143805204b2086c1bb021a2c0c5208aff061e2bc2086c10d1666294459d8b37165e11342c8410d989204345bb8b4502862982086c14f044604343d087e7116a09bc35a84aa83772ff44f589d713ee27e42048a0a835f008400541ad92ea28a40a98434834710d418b8a26833f4d942af41959caa576c682418b8556022a0c2c57f0b0a15dc567880283074adc368417381a6040431c83290fc6065420881e482c3137c2708c292659056e030819282b309b48a6415589861602005c6530015054e1a4855a821f031c066858d021d04fe1e38e5a825f09b41308e00817307cc3c140af83e61952014d261005201140128c168053009404a8c0f005102560128394805300940458029073e3bb40128991015e1614095869515ce26ac4c98d4707be33149f5931d012a1dac249843715ae0d8419c40af80523bb44c880b925021234097898b1b22182430295f70a8202ba097c0290b2a0e7c7768025132215c457389ab13260f846a383df198a292428d825d2bee0d8c1ad8361186e168418440b980520e7c776802519ee02e498e93eb11fe1264097857113560f7a097c0250a823bb44d585b11bb102e60148eed004a264405c85e50bbe262c34d89ab0c0a1dac1f840b980520e7c7768025017226ac1b185a9132630dc3e840b9805212342ca95f704ba2922059ce9d136e41aa014c025025e00a204ac5e506321a6c03e82fb085219a460f4029812a04fc2d3827f00b6017402c802901661b2421440b3932215c4aa980b90fe20d8c1b080788053025413f8059004a26ac09f85a70a26264403685cd005204ac2b88d610e4a02cc540831b02a500a604a827f00b2016c0128c0f027e1b2434082bf142600a48bf41539b06045a059cb1d163e27bc0598b18827f04fc04a8025181e133c1ad86650cb616a40cc8485238e2e8209fcc5500d605ea059c0e90c4609e204ac0b314b201140238015012a04fc4e781771f1239f41888050827f01148938ef122c6360c02840b3808a011c00a843b07520d6c1b180b3027e00646ad81530d9230dc54087452919054e023814986b6199209fc35b118604fc2bf92290cc904fe16088ce812b027c509814b1b1e0b5c1608095064a4202097cb8307521082094c5e715e9049e113823500c24a6a065c0cb0fed03d61c988e68023004400d824d12b9032e15d812914d902de3bc825680ef182c510406b808e09fc6cc82e080af48ac9d68a6e805700ac02b843b22f9015e02b802b04d613d4865405795ea00ae02b802b2195015e132804700ae014e4d9827e8057014c1ad846b1366444416b802a80a745c4035917d00ee3fc413080531e0a00ec67987db104a31bc89e40778b6200ac1ad82d7222101ae1d4914922f601ac7f885b1042226b2035c663227a372c413879b103a20a41b4917100063c1401d805528b6173c51a841f22ba45dc1d3902f03f650fc0d4814925be00aa02bc5b11fe2097489e86632b7d014e2cf8e368053071c1704027804e06a4014806b1412015c5b68a6300a62e0403b81a901b612ec2298ef080d702dc1818b5f000615e4531806b172902de9308b8f004e06a40148b6d0a0a014c5c08a6309760564470814b172e) (ReplayFast.packedGroup 6 0x24943eb877703e5026e153817d000256fc04d84e902f6126498c87830b6e300a0bec63d00f600ec0be800083e7520c1eb81f882fb16941bf882710421f748f5817d23ea45b4859826b19e505f68138d8d200905de008819701d9022631e91711cc2351481440878a7600fc076407b847e3be4119804d00f618f476689250fae1ddc2778edd0b4a05dc0438de908e20f44747408780f6013431e8ecd124a1f5c3bb84ef1dba1734155805f257208a473e407b80f63af411f8ef904a2021c6f487bd0b6205f203dc341048a021c03d8ef4810f08fc0f9404d809a08d203dc26b0b8d0136026817700f6000c52b407b810e0ab2026cde90112021c03d804d0ef23a3a03dcecd04a2169422281771cf201ea044cde904a2093a043cecd088a05dc11e8edd2862209c3c7824d010e37a41289470810f3b340448e7d047a0b2c74e824d0cd250c441387dd27d6169422282571d52002c11d83ab0f7a52ac21e808684af02241698e7c849b37bc044c089046b08fc77c4089846a08f4127828f047a3b74044824c846b0a3c11e8edd049a08d41288de90113011c02e808900220eaa128c06d04d2382c0058ea8846b3be4128823501d9094611e8edd051e16c4126ce8f049a276c3de800b04a109361268ecc847b08f4076823d1d52017c1698e7d04ab011c13f42299d9a341c16582291d3908f60bb8251001608f470583b51485094611a8ef8849f3b3476e844502ee37a4a38878f104e50c2126d4dd087e1f820bbcef1047e3be40bb8ea9001608f470582459a0e3b3211ec00b06b613d475e80031c0605f616b8e7c82ef05f46f481771cfa08fc77c8ecd088a00442d88ef5047a3a3a11fc23505aa3aa211ac2d90b8908ce0088ef484533bd43de826b248e3aa2111c4cd01d9088662a824902f604e417b421d946e3e1a108c95b204d07f612e8e1283f71de43d241f9a2861de47f241f7a4a216742cb801122d907ce0088ef883e300f444d41ef85d6365a0f4d3f9022d076e5358c110569076652c814b0031074627583ec839f071414290fa838f047c0fc41c595160e6a0dfc35b185906ee8b7826d1cc106be72f8d0b1c81068e1ad88ce8307142404f4179802205220afcdf704da3e1a096d30b22d902ce059906b02ca3fda04dc11b06b613a204cc473002201d2047d02704da386a046cc61216501d673082692169012e174836106c63012004c76f077a1952000c00120320024895804b04da09ac65b8e4f21220a5408d942d0b620ba4467404ba25a0234766950d0faa1f7c004912b0002406403a90d105a20b5c16c82c921223da489790570b660cbc3349193048e0b7c1758fd91b8230ec727804b06424ae203ac0751ed20b4c0bc407586b6424416a82c500ea04b4897408d8002406404c90d1011a415c16582c5011d026616882d7011f42440ad8f6880eb000480c82d1058a43441929056807f0d6c03b4015832e10ea004c011225e057c0088183225d0006896800921a206ec0008e4f002a047c01f806125bd005600490d1007e00542cf8ecd088a50ec16491a920ae1f5411d82d905a244bc8488011048e32da004c0011c9e01ac01f4001807e00542fe859f1a8600d40d18ecd035e4244134823b0faa1f6c8d4878d04f600240478099013606fc86881d9196a0064082800100e906fe0d781bb85a242420d7c03f0346056c76641a3806a00542cf943b23521f5467f823b225609a4008909102be44ba0cfc2ab004d00fe7b481bb06b60b5c8684015802a44bc0c1819f1d9a056c7b4801505b644ba00ac1a3063a167c00885b30cd244ac7b4803f035e424463e82c1057a3f6465b8015003a0b7c11d87d50fbe370413f8e4e835f068c18e85b3035d068e82b831f21a20d6c1629090833f0c740cf912f034642440df85b3058a415a0dfc1a3037742440d7c2d31ed1068e0cf912f016a0c741ad90d1063e415c2d987271ed2005400e84b50a99067e0c1815f85b2057a0c1c2d5212105e61ad909082c737b429e415f86b64342096c5b320ad00060bc80008253353c9e4926c824f2da416982c51e6d035e3af818280fb39046fb854d1bd101de06b81d101ae379c2f382ad00ee22942f285e70ed6035c1b282051bda379c008802101da1b641458029138e373a03bc011024e01dc03e944280ef004403b848a824f035c00885e70bca177c3b583650402379c03b80210de60cf424582810ce5035e18c807700222e9205fc07315ed02a6030955880ef004403b80d71bcd01de03b876b015237b41b282e1040602fc9e08a45065a10a205fc76b06ca08046f6865900fa04e48c98a690ce20ef419e40a982720c640b19193171649849e081eb05c21964aac8585090a58e436181390152001c156873b29d234bc29a4077a062229406b8ba124c20d840ad8077087602fc156929f02522b945988b3f047e125205fc2a71da501de2f382ad017e01dc1d68029021b16a420e40778bce0ab42f285df2aa2465c92481371d06085403b873b13cd01de14c807708b9035e3b58021004a003c11581350bbe0eb40ad837913962fb423f8d308037068c1ec40138036004c13f4057937a029cafb401180ae004400585a72aa617ac2b892bd01da035c2de8025135600a49f58d2f0516011411382e51079015e008800b0556194c32880ed1356015c086838527ba057a086c6530016)))) (q (q (ReplayFast.packedGroup 6 0x20744108ce52b9a46a441491ab109647ac01a9013055217f40b28d571d86191437c804f003a113c04688d6803b43dc86b8e4705523b0cae68ce51cd243ac053809921c60ebc1c485ab00622d3c04482e9296a443c00e95988063029c672803121ee00dc03093290b0e442497e81548133573467292470b922d3c25b836109b5013e02781ed0b92438a046c037011a026492383af13f9026601b8b4f00c20ed44f1408d8352052c10c81530cb20b84aac804909b204ec82790ff059a23b4a514035a1ae43dc1fe95bf2b9a00c401b91ae8063391c01a90f70c7a44342cf90d707fa22bcadf881d104e207c41085232b9a20a43cd884523d6539430d91f50ad217d48098867023a3b0c871810900620304a1a8bf508bd022616d820c806f435c01b8e470006047c007908700de02340444037a1ae00dc87b806d020a44341fe926b104e1e6c6328fd32b7e3394052901324d23b0c0999197013104ce08c812105d20bbc5a784a100921062052c11d01330ebc007408d8b623262044d10d1d86014486b408586c20e3203ad2d10aea18346c08ca506f61fac06d40738a42005202ac075010a045c0c5926100e601546a64085870a01d493082ab002a1dbc15389530caa27c424c825280eb3874113850d263d01ce2f38cc280e30f9402ac2ab00ae4cd4afb404b864a05b201dc1610a6900560258011007605ec02a804b002a0d840d340558076012c00a84f700e2015404480b5055628341538077167a053c4b0403b8096005427b807100aa0aac153835b0076283459e80e703920d6c27b80b5129e070c0a7403b800200541ad815f068213dc02a803b016a077c00c82d329dd00ee1ad81c8802b0054000804b00220aac01d80730e3e2834153822f007e01d2039c35b0077012c000803b002a004415582a7045e01cc38f8077141a01d659e8b9314ce01d45cc40738096004462a82ab196a0c9c4044015809600440428073002a04fc1ad8099011a1bf413490ae802b034400a4085838a0292039c001055627ac1538aef00e62c0c0428075148102be05a894e810b01542f48afe80eb039ca3088750f4602bc4e44073810e012a029d3eb15f1012e153804b22da014c8588075010a04cc039804b22da18f424e82d105a601ec87b851d1f0d04ce025916d080e0002029c04b22da18f41ad90f702661c0c0294133809643dc1b082ab22ce068c72e8ae500960aac16b8e031f0d0216025916700aa15248588075010238740ee82d31f0d01c63b080550a92012c4c8807118fe459c32a855f0c5629745bf808511de01d404040718ec2264400882a7010a01c409985dd0bc62c3438b80010626057a099c2ab00aa2cc45b089fd00021d6c073894f015f02d401d40718022021465186510ec2127c038835d01960922039c5fb0bfa08448a6405580e602bc9308aff0002015403a813316ba42bc0af8b0c80eb000423980750075015633b8011013201d402a40af8ec20d6c042800b015d02161ad8c571a021b94676407380e6498457f407382fa0d6c042801100e645c40c7c2d921f101ce1b0835b00220aac0c781a3034e283453380731cc20b6472041a783460d6c00882ab035e065c57241a38556005490181cd0301063e0e79347172505f6042801124c22e4c0008133216642d437f9081215e057e021803b21660aac31e89a125164292099d26115fe1944008876f026608847044133a4c22bfc0c585e717220c5c5304085a4c2012c1558aff140e29840008073007601d472e404b854e012a029c0010086101c5ba404b811217340298147010a04cc9bd84730096068a099cd07000102162e68075808a062c650827e80a7173403a876f0caa014c0af84991b99014e029815b08e5014e02482ab00a6021203ac00100ea05f4adf800105560f94203839902663e120bec2ab02fa0f94a7d8a2482fb56fc00040b793220d1a059c14918a9022601d800080eb000402185990b9a18f403a8fe504e60fdc1eb40758076301c2e6812d12b100ee00a8089007601d4239815f05ae06fa03ac07b00a202247c482d305ae42cc1ad90f8807700ec008801500ea01ea044c01500f6069c059801100eb45c4028808902fa01d2059c01501da069c00a82a700f60c0c0a385a50c7a02cc05b818f26f604b41238b35011e046c61682c920c241a40ff8e22834f0054076803b002a0a9c03d863d016602dc16c81be816f169431e921f00a21f5c8b681ab228502ce2d283810ef24dec90f80510fae45b464a81f88077072433b85a500f600ec00a82a70c7a02dc1bf95bf05b2208416691eb034e4a7c1749049023602ca0d3d5e123ea05f413840b78392005403d840b1dc602dcaf08d06816f0e7c1f282a7016e069c47f86e683930054076409b86b608b200ac0550022005404d417d86b619940038ba0813701542228001002218f404d90b3216a57dc16c94e518aa42042fe82490ca2194c80283251489026e16a805500020a9c98e80110cc636b47f3405581360d6c02a90f702fa0b5c7c3417d855605f202ac2ab00aa05f6701808a80ab166404d82a70ede195424c8621055647c41ad806d0c7a13b402a95e305ae373202acaef125e27ac5208af906b2312410f8b6503921e7491e883b11620a4421783d7132a180c02a88892bfa06ca04dc2a70c7a01ec04d80010b4a102c33095f704d6) (ReplayFast.packedGroup 6 0x220a04ec08b00464e0c4b884e0812f009400780c50046000c152957d03f60d6c04c8097006e0aac7068e4500ee15c407b802506ce009407b835b00ee0aac9c18023054a3ae4013800f0062027490e94e916a202962288a8e813b009400580312b2e3abc2684099804a0d6c3b280c5013a026438f409d804a003c011835b0eca022caaa87191ab21e42045c0250006022a04bc4f7014e029405384f7004a1d9404b835b0e3a027402640a78162029c00c40b1a7061402053c02506b6029c9c180b109ee0a940629263016d03169c180b98a4200c205bc003054a00dc01180b5270629845bb8b371ba62d4410c835901de001405b817502de081c0dc40b780060a94012800f09ba125c52740b181d60b3c5b540a789ee4e0c01880a70162067c228850100324c6c20640b18556009c00c80310896141c5be40a78eca13dc01280a5014e0d6c04e40a789ee0294012835b09ee1d9438e86e9009902960128765270600c41ad871f0132148204bc6e900de49c201bc0312706022401b8025012e0d8c1ad8b05013b008c04e95551d921c7a04ec52d0133009400780f70042143c1fa4097836a009201bc097004a4e0c18180371482238400c4097a7062bfa011c02501ca06240248003011e4e0c01882ab045639ec03b802324ae15c46978520811f000c1da8048811b0014136801c8117002c1da408995fe038457b408585b64272021ce0f0022488c0fe8e3a805b04dc05440178006022a002c0050a4638ac0058e4b002e00b41668e20805b001471e8e411c920ff42918e2b0016392c16d820d1bc61694016881d104e20848d4879b23d6001c70b8039020a04f2016ce3d1c9222fc6f14017800a148c715800b1c960b6c0ad820c800b39247208e3d0086007400b8e0507fa190c04294e50bea219c6f1802d0009021600e8e411c2e38f40218e490c860d4a03ec3fd0a29013e027807d002202e2027c07d002231fc3b0807d0e221c544c8804e80fb1d844c88ca300fa1734328808506060d6c688871f161a25cc2988525011a0062042c07d0ca2173465180510ec226447659261003202240428313124e02344ab93732bee1b9c17a8b6f16d630fc52c408d99622d345ae8b6115962d6a044c991161a0614641408580fa14ec73d407d96fe01f4651876105560d741ad8e7b1daa303c0ae91f10f3e032c3158499275a52a203ecb7f00d639ea028c05105564f2a03ac53d01d9014603a805106b61c7a03ac07500a2088c38f4075932238e49068051802202da027cc630925013620986f508390126001800f01d900de155803129ae03142638af4806b190c01340318062000c0128049054a32cc0074031809a013c0128149006a0124026804f004a04640908f8705ae08740288030806b0124001937b006e0134024800326f600940908119009e00d478782d705963f347d780518cd210146cb4035809a048408c8003009e0cac082803505be365c73d88ce809f056c012404d80de0aac026800100ea000c75b80191c5e102c03e85a50092041444b83c300a207c4027809702b22704047407580ea120c00080850092000cadf81bb05b230b2042c003004a0004155804d0092102c09681a080eb012420e839f00060ed45aa404f9f9a1534787404980ea02240128003010a04840059251020a01243cc80a70c3e065444b8c668093023403a808507ca0374024804e811b009403a808500c2013a044c025001645c41ad818e810b0f94012800305563bb46c88c0b0fd101d6000807500de0094005925100860dfc413879b020a0aac026803900060304adf81a90cca2e84170800729b609c203ac02502b6013a037c35b0049013e0bc802581da000e001800f00de013c00184e7004a364a037c11f00de000c012806d055601d41f295f7188e09ac58b803680eb013c0128d17004a01bc02782b70da6009400081f706ee209c3cd82ab023e0134036803700ea000c082848303063afc52b40758006047c1cf841d16a901bea6f804fa4c2013c1ce82a50b8201bc9d68a6f009e000c1ce82a50b82048c57a406f809e0e7400181e927f2000c15285c1004a50f457a404f8006067c012806d006e2d842e990b1062e295a01bc03701da0d6c0d08e4105ae37da01bc00315e900d666d8dc0800b001401a840b16d900d6205803d29ca17ec2fe8e3f1c2e02c400440058816001400e402d881600740168005800a35fa016c0b5081600f420b94e50bfa270470b401d803a435c0168ec3221a01440189087193216c40374031803a00dc0188e0309e900c60168031003a00dc0448b4f1186443c6078726806343dc86b802d1d860ffc01a8031003208340a58a58806b007401b92de806300b488690f721ae3b0c1ff80310112443c02185a5006e0dfc40e882100de2d3c8d491eb210e04f480989c725a20212018c01d005a00dc086402d805a020c00e402d806e083416d910f006a421c5a7802d00ea0212016c01d21ee435c021910d24d620744149103169e404c01690e3075616b406a90ff146a3f4a016c035210e44342fe8031003a435c5a7804f21ee010c935881d06d601142d2802100be491c0168fd3028a43fc1f790eb0716268c04e824104860dba027c01d06d6011401b80d8806b01bc86b4031a1ae24943ed8825008643dc935910c803b44342cf8e4721ee435c1fe88af2b7e)) (q (ReplayFast.packedGroup 6 0x9fc02680352862208c435805f01b213542058b0680bf011c13f805f002616c408b848701b201ac0d4807f2c1240c414384851a6607ac34e851103a615240ed40ab9a0e00d2026c117006a50c440e8829009a011c2d8827f09023f1402f90b9146a428a026d0cb00d60b64844403da3b622fa000c3512c1226041a88ecb044e00042ff92a9007a2e8c0698061009a352c067403d86a24d9495489810eca089c4c2828d03cd00062968519015614c424185f50a4a1c5437c80490032021c03d80011c5e00f4205861681571a2438787130d06031441780aa8007000c08f40db80060422066c00301ed006e001801a8053000c01440278006009a052c00301dd028600180e48133000c6cd408780060332042c00302550196001888c809f000c04c4037800615c2017c003006d008600181e0803f011419d81cd01c100569fc8c1a80130b240324003804200bc001801f00121dbc32a8629002a000c0914015802634ba001c011005e065c0108009005e107427b82a7082e256c027800324c21dbc00885e70bba178c0428015003e34b407684970286004c05380871a5e02941f482170402080c1ae854f09160cf417c8147055e006404080fd02061f1418b8a54810f0084017800926e6000c042801f0026029c00880dd07d2260c24540858042002498f402f805e0d6c06d402f810a02841e8801701da02842de8021010e0024978841708b6194c328802f24b20d8403c8a8d1a7d02860278017010e00bc008925928062d8c04b8446805f005492c802f12a6021c401831b00223542043c015010e1d9c09040739592348202ac3191805008600a8073003e49845aa802108a62d72028ce7f00090026028818b0142014400480550a790026086831b06b6065cb038c7f00a20dac053846b28ce00243938c15249d014607681230016065c028410b82160a8a028c1231cf601dc93080ed001601445b180971962111a042c76f24c247c40424123802a0ed43b78121a4c247c40174085805e0052039d26100e501c60ea8162806b00d4076800100e2498408f4071a13602147ff85fd00223b8484e863d00e219443298619112646a416d809f01063a94947831d148a27ca08fc03701ca02641d493ea810b004408f8083010a027a08fc001023e3ee484d8ea52bee498409083a9211a092c1098521211e271c5554121a4c203945aa9485138e0a2208fc05d052a004ca62403581da047c01a80012132174484d411f806a05fc0e08af4806b000408f803524c2007c29040358002426c01a9098823f0f9484d811f0382301c75281211ffe04741d54121800242643218165112646a4428828f1ad1047e84c909b07ca175c0008643023e027ca7e87d90fae47ac3bb91b70c31047e000830b1d4a190c0e38fff02ca17f44318895267a0a3c3bb908d07ae1de47dc40e791be214201cc8510072229c073829304361c3208cc49905ed043e1068487000903d61368fda815f04a41db80af082903c6024807a81ab1a145858d63007e484a015c02b1cdd018e1da8062812b004400a8029012a2f7c05fc69d13b100ee0e580b08007178c2ee8939003e03b41d486530ca233dc07880f514de03b49308015022e148402a8013249e498400a8bfb082e271c0fa83b701fa006400180d5033a29845c38b4516ee06345e7930c803f254c086801f021e0044247401f821e18b400f80ed014e004c93083a900aa11ac32980111b6630bc6ec80bf009e00ea087c76f0c5a195400f825502ed04360088196817f233407a400f94b202fc007410b97960962084cc5d2c3e042a019c2c91e55000e0018032820b000c9e541038006131207ec0030d5d03de00181ac8037000c00d40f59322118a079c003027903c64c883ce81df000c21940eb80060f32072c0031da502ae4c880aa81c3000c26740dd8006040a06dc0031da9036600185a881ab000c22440cf93222faa066c00308a9032e0018e028193000c6ba40c780062c82062c99114b902e60018402816f000c6ea40b1800610aa053c003181d02964c88a96813b26440f140998006279a04bc00315c9023e4c889688117000ca4e406f8006562a024c00301b500de00182ac805b000c4f5402580062832011c00313ad008600189fc801f27fc001c00f044a0094001802d24ae0184010819b0a3601bc0f24021801e0894001802d24ae031c0128061019a03dc01183e511ce00dc0ef81cd00421ac4245800b011d00de024802307ca003c112800324ae03d4012806100de1802016c00f2612008c1f280b88047003c984802d004500c628d80fc805b11dc0074023801e08940128003004656dc98781250e8626440788dbb1a6d008e05c808f001e089408c802500c20124155800b126a008c01f812b18f234d2011c00f044a000c0879256801f00941ad8025011e003c1528497004a023c03b831b004600c400182a5055604ac01080c9019e003c115802d072e214a016c021004600dc42d802500160464012802d0282220a01bc025001603cc17088b8806300940078003054a00dc011938300620aac04c80c501ee55f475c835b03f6025c29a94e9011657345a880a5004d022e9c18099012e14d4012800f018a008c04e84a1011604d423f92ef0959022e11580c501ee008c012800f0132025c155835b00ee04ac1528eb9270614d4a74808b1bfe) (q (ReplayFast.packedGroup 6 0x3600180150135000e00a800300360b4c16d82cb009a0d6c00681d900460074130802d023a57b47e68643004d00b61d580168047005c1ad80a700220ea401f808511061a7447b400d802e06a4461800d00520ea4182851e803708341ad811b009a13fc0088264800708e411b837f103a46a405380150036000c106835b009a09ac16282650022230c3938f34800708e411b837f103a46a400d81a9002a0b4c16d82cb009a0d6c4618003001b005c053801d00463b1c2688d871a720032011c01d0e4e3a6c60d8ceb001a414200dc0a7002a006c16982cb009a0d8c1ad9261004e00640a5802314c2115c04a801d0ba6299467180d50a4e1a0415f8a671d3606c47f98cfd2875006e053806d021e0d6c026826b058a0994008835f09fe046479a40158036005c01a853d008a020c1f580e1039a029c1b0835b005e05cc00a9261009e00b439388ce805b020c247401b803609ac235805b00b200ec168801c80370c0c00b8071003e0184930801b012900ae00282d705920b646fd8e27048e00aa000d26115fe012400c802d24c2000402f8dda805b00b402b8049004e49b44388887003200c41a0834b15e61b7c3d6928315ee19dc2978885091d00c602b8a4115ea012400c806915e61b7c1aa802724da21bc41d887310ae1d5401884f300fa2c0c57d95270d1e0e04098862300a600ba018c05714822bd4024801900d2009c936886f101e00c46f680ed14de012a018caf115e6012400c8057006215ec57e4069844e009c936886f1076066400a806903ce051c05b80ed06062a9457d807d15e2055c17e8b030ed601dc241962480fb009c67b95e707022edc57c405780022c12024c001160a00b402481a924c20004520802715fe02043968cfd004e49b4438923708ae2bcc29f8afd00ae204457c404995ee498401680fb15fd0006b018049011201f41a880d51606580c4c0804914822bd4000802f0112009c57b8aff005a2bf4a30886f1076037c071407d81d603c2024d60315fe16bc520802700920d44299802f01aa2c0c25f8af500021c8420d8af9016a064401640498a5a01f45818a41009212fc03f808b003212fc0a58e07041a056c150408b94822c0c25f8049022d01fe1ad811680fb0354342835b01ad01861d4806080cf019c264407b9e26097c6fc407984c23c1a03ac01102a201c403a903100d603b203ac08509a60664113847901d901c60768011075200a403880bf02b901c62438071263d0096533807b004901a600a88c280c70a6c6cb4061a7d600ba024c3110225007e0ad84e30326089c2114015802a0664051924f01da0d6c00a81990146493c07682010412031c0d2801f066a57ac02483bd1626220a024c015034a066400f95eb0146493c07682010412031c930820b1106306c18d8363077a002c62d8106803f01fc00a81990146493c07682010412031c930820b003e01243a383330742002c46783b50141012600a81a50146080400f802f04160664058924f01da042c31c8c230412031c0248413005e0a74024926108221c8403080cd00f90186930801100c1007e00a81990146493c1b180ec802b0054076801f044e060200fc075002b0d6c00f80150a7a081410780c724c201fc017829b0202018c00580cd076a4dec57a4063802a00bc080801f040a083c063926100c3013c332401582b6007c930853d01160184005835b06c2085418d82eb02ce0ed400a406186b6022c441831b05d613c200fc01f00c202f41a5822701160c6c03181d71af6059c60d93092455018e14b802e803f0d2c60a873d005e1d1c1dd8061017a089c03c8101003e00442ae80b30a5e148200fc08b017a01841a58c150e7a00bc1138747077601e4080806926a248b403f855d005e0404030801f009e02ca00fcc03012214bc23e801f23a24fe403183b280d30d2c984804f00d1022e930876b01260c640ad809f044e0d2c05e8077014a0eec29c809d135e08c404540a5805e06040ad84c1052e132c0eb852f011602e40b480db119d027e049815b06321dac93080b501920274017836106b6130401f829701aa132c2938475169e19dc01380190a02027c0118a6114be299c22b93ba813f009c0a98b05004a2e4c1368a82813b0c643b5835b007e0cdcacc852681271dac1d2807481235664297808a80ff0d34375810524e101f69bd808080f7009c5cc8b05030e2e4a02fc2270336146c08880ed0302029c009809c80af03a43ae80ae806b00d4076404d81da012e01a8016808f1cec0174041814a2bda01cc20f03dd00d601c8041006a011c60384891a0d011e01c80470096027a020c039008e0102025c01105b6432a020c06d006a50c440e91a9013e0b5c84482db0056049c0208eb3005e0d7c1ae828f009609d48064041863a029c39340398072010401a9431008e027c16b882123d620748d485a5009a000e04a92610005013675895a3003a03cc1af835d1786012c80540418072011c04f82d701a200740088ad48073009c023809f05ae190c01c908100ae100413e95f68073190c2e680ab04c201b401a9431104e1e6c40e91a909d20eac02e811d200a00e4235807a801b01042ce837d103e21143bb88270f361ed4036944506da03040068093012205340b8816b036606dc3ce883f022a190c03e83ab0ad217dc1c085d5086212fc22c4047808e) (ReplayFast.packedGroup 5 0x1a00041ad8015000e000c00280d524c2229401f808726f60d6c00191970762025c032802a800b0d6c0038003001200140058010800b00241ad802f002a001c001801d1cd6009c2cf80050592056c05d89b7002500261ad8009003e0012004c02f053a0a6c1b1836106b600540038003002e002c30f82150012014418d800f05e20a340de4017804e00bc14e829b06c60d841ad80150006007411c82c906360bc41778215051a0744009cb6f0ba6004a00ac00301da0d6c00a801f000200160038883000a002c1368b4e802b000c6d8800106b600bc14783e5000e08e400a800b001232b4028918d06fe097c40e882107a646a48f58295002e0b3480a80f32221005e003905101ce3fca00ac00104720d6c01783e5000e000c00e82c9002a498445280170762004c8cb812e802f0b2400380030142025c7114015803a0b2411c802f07ca000c00983b50131004e0018db1000e41747128e9f20f60dfc12f88211f62030c14a8ff880230024028825f07a500160038003000a0b5c1648df08013001c16c8008800f00540018017000e00840764007802a000400b8085006e004401780130036008c09c80072326134c17594e90e76006c01183610152328c00c808f0c21006601180030cb200641f183830082498420a802508fe0d248e8922b149d008e0018373041a0b6c33e401b800603e416c8042802f004c03b8015805e004c001800d06c20d8c000801d002e00548c88ad1053a2b6a00ac2d706e6018c00a40178026000400e82d705b200341b0802f051e000c174801b1cd6005c00a80731292056c2d985fd0ea60c7401e8276803b000c04640158006005200dc2971af5005e00b825f01e9005e0018cb8802b01ec1368aa680270d6c006c0ed0007000400a8003002600341b982651abe0d6c0264013802a003400880030026013413584268027004400180a706b6158c2a1801305ae3722009c0330419000e11b8239014e004c00a800306820b4416b82c9009a0d8c1b0800d06e6004400d801d01fe00e4acc83190e4e005c02394e900462e741f140239782105c0204017802e0cc41978493042a099c14c806f08f1007603c8b4e80370d8c1a08017014e004c24c805d1362150c2498e711e6e22fc4db882101863c5c14a80ad26a60fcc98c92a300a9003600b80a70cb600740654003846e08e400b80a7002a000c03585b10cb6036466c837d104e1e6c00683610036007698f8028803706a411b801d00ce0984a1f94451f3e3f2c30693ec801b01d464c4003802a000c1f28029001a013413582d31c59)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33885 : (runProg 6 (evenMask 217) (s33885,get4 s33885 0) p33885).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h26 h36 h76 h82 h84 h86 h88 h96 h98 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33885 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,Z7425,(R u1 Z3 1)⟩,⟨(R u79 Z742 79),(R (R Z4791 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1938,Z5835,Z1938,Z1938⟩,⟨(R u49 Z2717 49),Z6766,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z180,Z3773,(R Z7636 u104 104),Z180⟩,⟨Z1064,(R Z5023 u76 76),Z1064,Z1064⟩,⟨(R u106 Z2172 106),Z6123,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z2994 106),Z6898,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4088 u76 76),(R Z7723 u108 108),(R u79 Z346 79)⟩,⟨(R Z1393 u95 95),(R (R (R Z5205 u22 22) u84 84) u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2358,(R Z6444 u118 118),Z2358,Z2358⟩,⟨Z3196,(R Z7032 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z587,Z4468,Z587,Z587⟩,⟨Z1765,(R (R Z5405 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2532 113),(R Z6612 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3326,Z7151,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,(R Z7463 u108 108),(R u65 Z27 65)⟩,⟨(R u15 Z765 15),Z4877,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1978,Z5910,Z1978,Z1978⟩,⟨Z2806,Z6807,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z221 65),Z3826,(R Z7655 u108 108),(R u65 Z221 65)⟩,⟨Z1171,(R Z5048 u76 76),Z1171,Z1171⟩,⟨Z2211,Z6160,Z2211,Z2211⟩,⟨(R u127 Z3061 127),(R Z6969 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4156,(R Z7745 u98 98),(R u88 Z393 88)⟩,⟨Z1469,(R Z5283 u84 84),Z1469,Z1469⟩,⟨Z2384,(R Z6496 u98 98),Z2384,Z2384⟩,⟨(R Z3229 u118 118),Z7076,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z658 79),Z4604,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1813,Z5623,Z1813,Z1813⟩,⟨(R u49 Z2549 49),(R Z6644 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3394,Z7299,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,(R Z7576 u118 118),(R u1 Z44 1)⟩,⟨Z923,(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),Z923,Z923⟩,⟨(R Z2028 u104 104),Z6007,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2862,(R Z6832 u104 104),Z2862,Z2862⟩⟩,⟨⟨(R Z271 u22 22),Z3868,(R Z7681 u108 108),(R Z271 u22 22)⟩,⟨(R Z1286 u90 90),(R (R Z5084 u22 22) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6283,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3101,(R Z6987 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4262 u22 22) u86 86),Z7775,(R u65 Z449 65)⟩,⟨Z1500,(R (R Z5343 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6540 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),Z7110,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z696,Z4692,Z696,Z696⟩,⟨Z1893,(R Z5774 u36 36),Z1893,Z1893⟩,⟨(R u113 Z2632 113),(R Z6680 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3454,Z7339,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R Z7598 u104 104),(R u65 Z126 65)⟩,⟨(R u18 Z974 18),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2083,(R Z6064 u98 98),Z2083,Z2083⟩,⟨Z2935,(R Z6868 u104 104),Z2935,Z2935⟩⟩,⟨⟨Z300,Z4000,(R Z7700 u108 108),Z300⟩,⟨Z1343,Z5169,Z1343,Z1343⟩,⟨Z2328,Z6340,Z2328,Z2328⟩,⟨(R u63 Z3136 63),Z7008,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4304 u22 22) u86 86),(R (R Z7824 u104 104) u108 108),(R u79 Z551 79)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R (R Z5380 u22 22) u36 36) u86 86),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6572,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3292 127),(R Z7126 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z718,(R (R Z4752 u22 22) u86 86),Z718,Z718⟩,⟨Z1922,Z5803,Z1922,Z1922⟩,⟨Z2684,Z6715,Z2684,Z2684⟩,⟨Z3505,(R (R Z7378 u104 104) u108 108),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3577,(R Z7429 u108 108),(R u1 Z8 1)⟩,⟨(R u79 Z747 79),(R (R Z4796 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1942,Z5857,Z1942,Z1942⟩,⟨(R u113 Z2743 113),(R Z6772 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3793,(R Z7641 u118 118),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1072 u86 86),(R Z5027 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R u106 Z2185 106) u108 108),Z6128,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u106 Z3008 106),Z6920,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z366,(R Z4104 u76 76),Z7727,Z366⟩,⟨(R u26 Z1398 26),(R Z5238 u84 84),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2368,(R Z6456 u98 98),Z2368,Z2368⟩,⟨Z3200,Z7056,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z619 15),(R Z4556 u36 36),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1788 u36 36),(R (R Z5409 u22 22) u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2536 113),Z6620,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,(R (R Z7156 u104 104) u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R Z7473 u104 104),(R u65 Z31 65)⟩,⟨(R u79 Z788 79),Z4882,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1990,Z5942,Z1990,Z1990⟩,⟨(R u127 Z2834 127),Z6817,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3832,(R Z7662 u108 108),(R u65 Z232 65)⟩,⟨(R u88 Z1218 88),(R Z5052 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2230,Z6167,Z2230,Z2230⟩,⟨Z3071,(R Z6975 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),Z4184,(R (R Z7750 u98 98) u104 104),(R u1 Z414 1)⟩,⟨Z1480,(R Z5301 u84 84),Z1480,Z1480⟩,⟨Z2389,(R Z6507 u104 104),Z2389,Z2389⟩,⟨(R u63 Z3235 63),Z7096,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z671,Z4620,Z671,Z671⟩,⟨Z1854,Z5679,Z1854,Z1854⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R Z6652 u104 104),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨Z3403,Z7321,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3692,(R Z7581 u104 104),(R u65 Z66 65)⟩,⟨(R Z940 u17 17),(R (R Z4931 u76 76) u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2034,Z6016,Z2034,Z2034⟩,⟨(R Z2882 u24 24),(R Z6837 u118 118),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z277,Z3876,Z7686,Z277⟩,⟨(R u26 (R u18 Z1293 18) 26),Z5129,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2295,Z6291,Z2295,Z2295⟩,⟨Z3112,(R Z6992 u98 98),Z3112,Z3112⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4278 u22 22) u86 86),(R Z7796 u118 118),(R u26 Z465 26)⟩,⟨(R u26 Z1519 26),(R (R Z5350 u22 22) u86 86),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2454,(R Z6547 u98 98),Z2454,Z2454⟩,⟨(R u127 Z3255 127),Z7114,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z704,Z4708,Z704,Z704⟩,⟨Z1899,(R Z5779 u36 36),Z1899,Z1899⟩,⟨(R u113 Z2636 113),(R Z6688 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,(R Z7343 u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3741,(R Z7615 u104 104),(R u65 Z130 65)⟩,⟨(R u18 Z984 18),(R Z4960 u76 76),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R Z2105 u42 42),Z6080,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2947 113),Z6878,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4028,(R Z7707 u108 108),(R u15 Z309 15)⟩,⟨Z1369,Z5183,Z1369,Z1369⟩,⟨Z2339,Z6404,Z2339,Z2339⟩,⟨(R u127 Z3153 127),Z7012,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4312 u22 22) u86 86),(R (R Z7828 u104 104) u118 118),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5385 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2514 49),Z6580,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3296 127),(R (R Z7130 u98 98) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z722,Z4765,Z722,Z722⟩,⟨Z1926,Z5807,Z1926,Z1926⟩,⟨Z2694,(R Z6724 u104 104),Z2694,Z2694⟩,⟨Z3512,(R Z7389 u108 108),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R Z7439 u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),(R Z4860 u36 36),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1959,Z5862,Z1959,Z1959⟩,⟨Z2755,(R Z6777 u118 118),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z195 1),Z3800,(R (R Z7645 u98 98) u104 104),(R u1 Z195 1)⟩,⟨(R Z1153 u24 24),(R Z5033 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,Z6140,Z2189,Z2189⟩,⟨(R u63 Z3025 63),Z6929,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4116 u76 76),(R Z7732 u118 118),(R Z376 u24 24)⟩,⟨(R u26 Z1408 26),(R (R Z5271 u36 36) u84 84),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R Z2374 u42 42),(R Z6468 u104 104),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3210,(R Z7063 u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z632 15),(R Z4572 u36 36),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1797,(R (R Z5413 u22 22) u86 86),Z1797,Z1797⟩,⟨Z2541,Z6628,Z2541,Z2541⟩,⟨Z3365,(R Z7164 u108 108),Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,Z7567,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4899,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2003,Z5984,Z2003,Z2003⟩,⟨(R u127 Z2846 127),(R Z6822 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3854,(R Z7670 u104 104),(R u65 Z239 65)⟩,⟨(R u26 Z1236 26),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2237 u108 108),Z6252,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3088,Z6979,Z3088,Z3088⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4192 u22 22) u84 84) u86 86),(R (R Z7757 u98 98) u118 118),(R u1 Z426 1)⟩,⟨Z1491,(R (R (R Z5317 u22 22) u36 36) u86 86),Z1491,Z1491⟩,⟨(R u106 Z2393 106),Z6519,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3239 63),Z7101,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z688,Z4640,Z688,Z688⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5755 u36 36),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u49 Z2598 49),Z6664,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3415,Z7329,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3703,(R Z7586 u118 118),(R u1 Z101 1)⟩,⟨Z963,(R (R (R Z4937 u22 22) u76 76) u86 86),Z963,Z963⟩,⟨Z2044,(R Z6024 u118 118),Z2044,Z2044⟩,⟨(R u88 Z2892 88),(R Z6845 u98 98),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z288,Z3881,(R (R Z7690 u98 98) u104 104),Z288⟩,⟨(R u26 (R u18 Z1299 18) 26),(R Z5155 u36 36),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2312,Z6304,Z2312,Z2312⟩,⟨(R Z3120 u108 108),(R (R Z6996 u98 98) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4290 u22 22) u86 86),(R Z7806 u118 118),(R u106 Z503 106)⟩,⟨(R u96 Z1542 96),(R (R Z5359 u22 22) u86 86),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2476,(R Z6555 u98 98),Z2476,Z2476⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7118 u98 98),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z709,Z4720,Z709,Z709⟩,⟨Z1906,(R Z5784 u36 36),Z1906,Z1906⟩,⟨Z2656,Z6699,Z2656,Z2656⟩,⟨Z3465,Z7349,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z152,Z3759,Z7622,Z152⟩,⟨Z1037,(R (R Z5012 u36 36) u76 76),Z1037,Z1037⟩,⟨(R u106 Z2112 106),Z6092,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2956 113),Z6888,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4054 u76 76) u84 84),(R Z7712 u104 104),(R u79 Z328 79)⟩,⟨Z1376,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1376,Z1376⟩,⟨Z2344,Z6416,Z2344,Z2344⟩,⟨(R u127 Z3164 127),(R (R Z7017 u104 104) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z578,Z4348,(R (R Z7832 u104 104) u118 118),Z578⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5389 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6592,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z7135 u98 98) u118 118),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4776 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1930,Z5812,Z1930,Z1930⟩,⟨(R Z2698 u84 84),Z6735,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3524,(R Z7397 u118 118),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R (R Z7446 u98 98) u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z759 15),Z4868,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5871,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z2776 u22 22),Z6785,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z206 1),Z3814,(R Z7649 u98 98),(R u1 Z206 1)⟩,⟨(R u88 Z1159 88),(R Z5043 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2197,(R Z6152 u108 108),Z2197,Z2197⟩,⟨(R u127 Z3050 127),Z6959,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4127 u22 22) u86 86),(R (R Z7741 u98 98) u104 104),(R u88 Z382 88)⟩,⟨(R u96 Z1427 96),(R Z5277 u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u106 Z2380 106),Z6484,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3225 u118 118),Z7070,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4584 u36 36),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1808,(R (R Z5417 u22 22) u86 86),Z1808,Z1808⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z6636 u104 104) u108 108),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3378,Z7171,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,(R Z7571 u104 104),(R u1 Z40 1)⟩,⟨(R u26 (R u18 Z879 18) 26),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨Z2022,Z5996,Z2022,Z2022⟩,⟨(R u127 Z2852 127),(R Z6827 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z262,Z3862,(R Z7676 u118 118),Z262⟩,⟨Z1277,(R (R Z5079 u22 22) u86 86),Z1277,Z1277⟩,⟨Z2248,(R Z6268 u104 104),Z2248,Z2248⟩,⟨Z3095,Z6983,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z440 65),(R Z4232 u84 84),(R (R Z7764 u98 98) u118 118),(R u65 Z440 65)⟩,⟨(R Z1495 u95 95),(R (R Z5324 u22 22) u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6529,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3245 63),Z7106,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z692,Z4680,Z692,Z692⟩,⟨Z1873,(R Z5763 u36 36),Z1873,Z1873⟩,⟨(R u113 Z2621 113),Z6671,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3434,(R Z7333 u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R Z7591 u98 98),(R u65 Z115 65)⟩,⟨(R Z967 u84 84),(R (R (R Z4943 u22 22) u76 76) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2051 u36 36),Z6040,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u49 Z2920 49),(R (R Z6864 u104 104) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3886,(R (R Z7695 u98 98) u118 118),(R Z296 u86 86)⟩,⟨(R u26 (R u18 Z1306 18) 26),Z5161,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2318,(R Z6323 u104 104),Z2318,Z2318⟩,⟨Z3124,(R Z7000 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4298 u22 22) u86 86),(R Z7811 u108 108),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5376 u22 22) u36 36) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6563 u98 98) u118 118),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3269 63),Z7122,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z714,(R Z4743 u76 76),Z714,Z714⟩,⟨Z1917,Z5791,Z1917,Z1917⟩,⟨(R Z2671 u36 36),Z6707,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3491,(R (R Z7355 u98 98) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3763,Z7629,(R Z164 u36 36)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5017 u36 36) u76 76),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2121,Z6100,Z2121,Z2121⟩,⟨(R u26 Z2972 26),Z6892,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4072 u76 76),(R (R Z7716 u104 104) u118 118),(R u79 Z340 79)⟩,⟨(R Z1388 u95 95),(R (R (R Z5200 u22 22) u84 84) u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2350,Z6428,Z2350,Z2350⟩,⟨Z3177,(R Z7021 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z582,Z4448,(R Z7847 u108 108),Z582⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R Z5394 u22 22) u86 86),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2528 113),Z6600,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3322,Z7144,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4786 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1934,Z5826,Z1934,Z1934⟩,⟨(R u49 Z2705 49),Z6745,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3539,Z7420,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,Z7426,(R u1 Z4 1)⟩,⟨(R u79 Z743 79),(R (R Z4793 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1939,Z5836,Z1939,Z1939⟩,⟨(R u49 Z2719 49),Z6767,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3774,(R Z7638 u108 108),(R (R Z188 u76 76) u84 84)⟩,⟨Z1069,(R Z5024 u76 76),Z1069,Z1069⟩,⟨(R u106 Z2181 106),Z6124,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u106 Z2997 106),(R Z6899 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z349,(R Z4092 u76 76),(R Z7724 u108 108),Z349⟩,⟨Z1394,(R (R (R Z5206 u22 22) u84 84) u86 86),Z1394,Z1394⟩,⟨Z2362,Z6448,Z2362,Z2362⟩,⟨Z3197,(R Z7034 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z588,Z4492,Z588,Z588⟩,⟨Z1783,(R (R Z5406 u22 22) u86 86),Z1783,Z1783⟩,⟨(R u113 Z2533 113),Z6615,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3327,(R (R Z7153 u104 104) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,Z7465,(R u65 Z28 65)⟩,⟨(R u15 Z767 15),Z4879,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1980,Z5930,Z1980,Z1980⟩,⟨(R u63 Z2814 63),(R Z6811 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3829,(R Z7658 u118 118),(R u65 Z225 65)⟩,⟨(R Z1181 u95 95),(R Z5049 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2212,(R Z6163 u118 118),Z2212,Z2212⟩,⟨(R u127 Z3062 127),Z6970,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4168,(R (R Z7746 u98 98) u118 118),(R u88 Z396 88)⟩,⟨Z1470,(R Z5288 u84 84),Z1470,Z1470⟩,⟨(R u106 Z2385 106),Z6497,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u63 Z3232 63),(R Z7077 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4608,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1814,Z5628,Z1814,Z1814⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z6647 u104 104) u118 118),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3395,(R Z7300 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3688,Z7577,(R u18 (R u1 Z45 1) 18)⟩,⟨Z924,(R (R (R Z4927 u36 36) u76 76) u84 84),Z924,Z924⟩,⟨Z2029,Z6008,Z2029,Z2029⟩,⟨Z2871,(R Z6834 u108 108),Z2871,Z2871⟩⟩,⟨⟨(R Z272 u22 22),Z3873,(R Z7683 u118 118),(R Z272 u22 22)⟩,⟨Z1287,(R (R Z5085 u22 22) u86 86),Z1287,Z1287⟩,⟨(R (R Z2264 u36 36) u42 42),Z6284,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3106,Z6989,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4266 u22 22) u86 86),(R (R Z7780 u104 104) u118 118),(R u65 Z450 65)⟩,⟨(R u26 Z1506 26),(R (R Z5346 u22 22) u86 86),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6541 u98 98) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7111 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z697,Z4694,Z697,Z697⟩,⟨Z1894,(R Z5775 u36 36),Z1894,Z1894⟩,⟨(R u113 Z2633 113),(R (R Z6683 u108 108) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3455,Z7340,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,Z7604,(R u65 Z127 65)⟩,⟨Z978,(R (R (R Z4949 u22 22) u76 76) u86 86),Z978,Z978⟩,⟨Z2095,Z6068,Z2095,Z2095⟩,⟨(R u113 Z2940 113),(R Z6875 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4012 u36 36),Z7702,(R u15 Z302 15)⟩,⟨Z1363,Z5178,Z1363,Z1363⟩,⟨Z2329,(R Z6343 u118 118),Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R Z7009 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4306 u22 22) u86 86),(R (R (R Z7825 u104 104) u108 108) u118 118),(R u79 Z555 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R (R Z5381 u22 22) u36 36) u86 86),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2509 49),(R Z6575 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3293 127),Z7127,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z719,(R Z4758 u36 36),Z719,Z719⟩,⟨Z1923,Z5804,Z1923,Z1923⟩,⟨Z2685,Z6720,Z2685,Z2685⟩,⟨Z3506,(R Z7380 u104 104),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3578,Z7431,(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R (R Z4797 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1943,Z5858,Z1943,Z1943⟩,⟨(R u113 Z2744 113),(R Z6774 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3794,Z7642,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1074 u86 86),(R Z5030 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6131 u98 98),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R Z3013 u90 90),Z6921,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z368,(R Z4106 u76 76),Z7729,Z368⟩,⟨Z1402,(R (R Z5248 u36 36) u84 84),Z1402,Z1402⟩,⟨(R Z2369 u42 42),Z6460,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3201,Z7057,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z621 15),(R Z4560 u36 36),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1789 u36 36),(R (R Z5410 u22 22) u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2537 113),(R Z6623 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R Z7157 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,Z7478,(R u65 Z32 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4890,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1993,Z5959,Z1993,Z1993⟩,⟨(R u127 Z2837 127),Z6818,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3837,(R Z7665 u118 118),(R u65 Z233 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5053 u76 76),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2231,Z6168,Z2231,Z2231⟩,⟨Z3079,Z6976,Z3079,Z3079⟩⟩,⟨⟨(R u1 Z415 1),Z4188,(R (R Z7751 u98 98) u104 104),(R u1 Z415 1)⟩,⟨Z1481,(R Z5307 u84 84),Z1481,Z1481⟩,⟨Z2390,(R Z6508 u104 104),Z2390,Z2390⟩,⟨(R u63 Z3236 63),(R Z7097 u98 98),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z678,Z4628,Z678,Z678⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5683,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2594,(R Z6656 u108 108),Z2594,Z2594⟩,⟨Z3408,(R Z7322 u98 98),Z3408,Z3408⟩⟩⟩,⟨⟨⟨Z88,Z3697,(R Z7583 u108 108),Z88⟩,⟨(R Z941 u17 17),(R (R Z4933 u76 76) u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2038,Z6019,Z2038,Z2038⟩,⟨(R Z2883 u24 24),Z6838,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z282,Z3878,(R Z7687 u118 118),Z282⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z5151 u36 36),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2300,Z6292,Z2300,Z2300⟩,⟨Z3115,(R Z6993 u98 98),Z3115,Z3115⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4280 u22 22) u86 86),(R Z7799 u104 104),(R u26 Z471 26)⟩,⟨(R u96 Z1529 96),(R (R Z5351 u22 22) u86 86),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2465,(R Z6548 u98 98),Z2465,Z2465⟩,⟨(R u127 Z3257 127),Z7115,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z705,Z4712,Z705,Z705⟩,⟨Z1900,(R Z5781 u36 36),Z1900,Z1900⟩,⟨Z2645,Z6692,Z2645,Z2645⟩,⟨Z3462,Z7345,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z139,Z3746,(R (R Z7616 u104 104) u118 118),Z139⟩,⟨(R u18 Z985 18),(R Z4982 u76 76),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z2107 u42 42),(R Z6084 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2952 113),(R Z6881 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4034,Z7709,(R u15 Z315 15)⟩,⟨Z1370,Z5187,Z1370,Z1370⟩,⟨Z2341,Z6405,Z2341,Z2341⟩,⟨(R u127 Z3154 127),Z7013,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z569,Z4320,(R Z7829 u104 104),Z569⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5386 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2515 49),(R Z6584 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7131 u98 98),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z723,(R (R (R Z4768 u22 22) u84 84) u86 86),Z723,Z723⟩,⟨Z1927,Z5809,Z1927,Z1927⟩,⟨(R Z2695 u84 84),Z6728,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3515,Z7392,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,Z7441,(R u65 Z20 65)⟩,⟨(R u79 Z755 79),(R Z4863 u36 36),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),Z5864,(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨Z2764,Z6778,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z199 1),Z3810,(R Z7646 u98 98),(R u1 Z199 1)⟩,⟨(R Z1154 u24 24),(R Z5034 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2191,(R Z6143 u104 104),Z2191,Z2191⟩,⟨(R u63 Z3037 63),(R Z6930 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4119 u76 76),(R Z7733 u98 98),(R Z377 u24 24)⟩,⟨(R u26 Z1409 26),(R (R Z5272 u36 36) u84 84),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u106 Z2375 106),Z6472,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3215,Z7065,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z634 15),(R Z4574 u36 36),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1798,(R (R Z5414 u22 22) u86 86),Z1798,Z1798⟩,⟨(R u49 Z2542 49),(R Z6631 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3372,(R (R Z7165 u108 108) u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R Z7568 u98 98),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4900,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2015,Z5988,Z2015,Z2015⟩,⟨(R u127 Z2847 127),(R Z6824 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z244,Z3858,(R (R Z7671 u104 104) u118 118),Z244⟩,⟨(R u26 Z1241 26),(R (R Z5073 u22 22) u86 86),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R Z2238 u108 108),(R Z6256 u98 98),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3091,(R Z6980 u118 118),Z3091,Z3091⟩⟩,⟨⟨Z429,(R Z4202 u84 84),(R Z7758 u98 98),Z429⟩,⟨Z1492,(R (R Z5319 u22 22) u86 86),Z1492,Z1492⟩,⟨Z2394,Z6520,Z2394,Z2394⟩,⟨(R u63 Z3241 63),(R Z7102 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z689,Z4644,Z689,Z689⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5757 u36 36),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u49 Z2607 49),(R Z6667 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3417,(R Z7330 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3706,Z7587,(R u1 Z103 1)⟩,⟨(R Z964 u84 84),(R (R (R Z4939 u22 22) u76 76) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2045,Z6027,Z2045,Z2045⟩,⟨(R u88 Z2903 88),(R (R Z6846 u98 98) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z291,Z3882,(R Z7691 u98 98),Z291⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z5156 u36 36),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2313,Z6308,Z2313,Z2313⟩,⟨(R Z3121 u108 108),(R Z6997 u98 98),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4292 u22 22) u86 86),Z7807,(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5360 u22 22) u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2477,(R Z6556 u98 98),Z2477,Z2477⟩,⟨(R u63 Z3265 63),Z7119,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z710,Z4724,Z710,Z710⟩,⟨Z1907,(R Z5785 u36 36),Z1907,Z1907⟩,⟨Z2665,Z6700,Z2665,Z2665⟩,⟨Z3467,Z7350,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z158,Z3760,(R Z7623 u108 108),Z158⟩,⟨Z1038,(R (R Z5013 u36 36) u76 76),Z1038,Z1038⟩,⟨(R u106 Z2113 106),(R Z6095 u118 118),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2958 113),Z6889,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4058 u22 22) u76 76) u86 86),(R (R Z7713 u104 104) u108 108),(R u79 Z331 79)⟩,⟨Z1377,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1377,Z1377⟩,⟨Z2345,Z6420,Z2345,Z2345⟩,⟨(R u127 Z3165 127),(R Z7018 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z579,Z4356,(R Z7833 u108 108),Z579⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5391 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2525 113),(R Z6595 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,(R Z7136 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z731 15),(R Z4780 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1931,Z5813,Z1931,Z1931⟩,⟨(R Z2699 u84 84),Z6736,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3525,Z7412,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,Z7453,(R u65 Z24 65)⟩,⟨(R u15 Z760 15),Z4870,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1975 u98 98) u118 118),Z5874,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R Z2777 u22 22),(R Z6786 u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z211 1),Z3816,(R (R Z7650 u98 98) u118 118),(R u1 Z211 1)⟩,⟨(R u88 Z1161 88),(R Z5044 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2198,Z6155,Z2198,Z2198⟩,⟨(R u127 Z3051 127),Z6960,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4128 u22 22) u86 86),(R Z7742 u98 98),(R u88 Z385 88)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5279 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u106 Z2381 106),(R Z6488 u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3226,Z7071,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z648 79),(R Z4588 u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1809,(R Z5469 u36 36),Z1809,Z1809⟩,⟨(R u49 Z2546 49),(R Z6639 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,(R Z7172 u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3680,Z7572,(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z4912 u76 76),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R Z2024 u104 104),Z5999,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2855,Z6828,Z2855,Z2855⟩⟩,⟨⟨(R Z268 u22 22),Z3863,(R Z7678 u108 108),(R Z268 u22 22)⟩,⟨(R Z1282 u90 90),(R (R Z5080 u22 22) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2249,Z6272,Z2249,Z2249⟩,⟨Z3096,Z6984,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z441 65),(R Z4238 u84 84),(R (R Z7766 u98 98) u118 118),(R u65 Z441 65)⟩,⟨(R Z1496 u95 95),(R (R Z5325 u22 22) u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6532,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),Z7107,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z693,Z4684,Z693,Z693⟩,⟨Z1885,(R Z5764 u36 36),Z1885,Z1885⟩,⟨(R u113 Z2622 113),Z6672,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3437,Z7335,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3725,(R (R Z7592 u98 98) u108 108),(R u65 Z116 65)⟩,⟨Z969,(R (R (R Z4944 u22 22) u76 76) u86 86),Z969,Z969⟩,⟨(R Z2052 u36 36),Z6052,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u49 Z2926 49),(R Z6865 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z3911 u22 22) u86 86),(R Z7696 u98 98),(R Z297 u86 86)⟩,⟨(R u26 (R u18 Z1308 18) 26),Z5164,(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2319,(R Z6324 u104 104),Z2319,Z2319⟩,⟨(R u63 Z3125 63),Z7001,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4299 u22 22) u86 86),(R Z7813 u118 118),(R u15 Z524 15)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R (R Z5377 u22 22) u36 36) u86 86),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6564 u98 98) u118 118),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3270 63),(R Z7123 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z715,(R Z4745 u76 76),Z715,Z715⟩,⟨Z1918,Z5792,Z1918,Z1918⟩,⟨Z2678,Z6708,Z2678,Z2678⟩,⟨Z3495,(R Z7359 u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3764,(R Z7630 u118 118),(R Z165 u36 36)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5019 u36 36) u76 76),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2135,Z6108,Z2135,Z2135⟩,⟨(R u26 Z2978 26),Z6893,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4076 u76 76),(R Z7717 u104 104),(R u79 Z341 79)⟩,⟨(R Z1389 u95 95),(R (R (R Z5202 u22 22) u84 84) u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2351,(R Z6432 u108 108),Z2351,Z2351⟩,⟨Z3182,(R Z7025 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z583,Z4456,(R (R Z7848 u108 108) u118 118),Z583⟩,⟨(R Z1735 u36 36),(R (R Z5395 u22 22) u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2529 113),(R Z6603 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3323,Z7146,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4787 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1935,Z5832,Z1935,Z1935⟩,⟨(R u49 Z2706 49),(R Z6746 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3542,Z7422,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R Z7427 u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),(R (R Z4794 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1940,Z5853,Z1940,Z1940⟩,⟨(R u113 Z2738 113),Z6768,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3787,Z7639,(R Z189 u76 76)⟩,⟨(R Z1070 u86 86),(R Z5025 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z6125,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u106 Z3003 106),Z6900,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z353,(R Z4098 u76 76),(R (R Z7725 u108 108) u118 118),Z353⟩,⟨(R u26 Z1396 26),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2363,Z6452,Z2363,Z2363⟩,⟨Z3198,(R Z7036 u118 118),Z3198,Z3198⟩⟩,⟨⟨Z590,Z4500,Z590,Z590⟩,⟨(R Z1786 u36 36),(R (R Z5407 u22 22) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2534 113),Z6616,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3328,(R Z7154 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,Z7467,(R u65 Z29 65)⟩,⟨(R u79 Z786 79),Z4880,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1983,(R Z5934 u108 108),Z1983,Z1983⟩,⟨(R u63 Z2815 63),Z6815,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R Z7660 u104 104),(R u65 Z226 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z5050 u76 76),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2214,(R Z6164 u118 118),Z2214,Z2214⟩,⟨(R u127 Z3063 127),(R Z6972 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4172,(R Z7747 u98 98),(R Z401 u104 104)⟩,⟨Z1478,(R Z5289 u84 84),Z1478,Z1478⟩,⟨(R u106 Z2386 106),Z6500,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3233 63),Z7081,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4612,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1815,Z5639,Z1815,Z1815⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z6648 u104 104) u118 118),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3397,Z7304,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,(R Z7578 u98 98),(R u65 Z62 65)⟩,⟨Z925,(R (R Z4928 u76 76) u84 84),Z925,Z925⟩,⟨Z2032,(R Z6012 u108 108),Z2032,Z2032⟩,⟨Z2873,Z6835,Z2873,Z2873⟩⟩,⟨⟨(R Z273 u22 22),Z3874,Z7684,(R Z273 u22 22)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R (R Z5086 u22 22) u86 86),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6287 u118 118),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3108,(R Z6990 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4274 u22 22) u36 36) u86 86),(R Z7781 u104 104),(R u65 Z452 65)⟩,⟨(R u26 Z1507 26),(R (R Z5348 u22 22) u86 86),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6543 u98 98) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),Z7112,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z702,Z4696,Z702,Z702⟩,⟨Z1896,(R Z5776 u36 36),Z1896,Z1896⟩,⟨(R u113 Z2634 113),(R (R Z6684 u108 108) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,(R Z7341 u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3738,(R Z7607 u108 108),(R u65 Z128 65)⟩,⟨Z979,(R (R (R Z4950 u22 22) u76 76) u86 86),Z979,Z979⟩,⟨Z2102,(R Z6075 u104 104),Z2102,Z2102⟩,⟨(R u113 Z2943 113),(R (R Z6876 u108 108) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4016,Z7704,(R u15 Z305 15)⟩,⟨Z1364,Z5179,Z1364,Z1364⟩,⟨Z2330,(R Z6344 u118 118),Z2330,Z2330⟩,⟨(R u127 Z3151 127),Z7010,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4308 u22 22) u86 86),(R (R Z7826 u104 104) u108 108),(R u79 Z556 79)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R (R Z5382 u22 22) u86 86),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2510 49),(R Z6576 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7128 u98 98),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z720,Z4760,Z720,Z720⟩,⟨Z1924,Z5805,Z1924,Z1924⟩,⟨Z2687,(R Z6721 u98 98),Z2687,Z2687⟩,⟨Z3508,(R (R Z7381 u104 104) u118 118),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,(R Z7432 u118 118),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),(R (R Z4798 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1944,Z5859,Z1944,Z1944⟩,⟨(R u113 Z2745 113),Z6775,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3795,(R Z7643 u98 98),(R (R Z193 u76 76) u84 84)⟩,⟨Z1075,(R Z5031 u76 76),Z1075,Z1075⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6132 u98 98),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3018,(R Z6922 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R Z374 u24 24),(R Z4108 u76 76),(R Z7730 u118 118),(R Z374 u24 24)⟩,⟨Z1403,(R (R Z5268 u36 36) u84 84),Z1403,Z1403⟩,⟨(R Z2370 u42 42),Z6464,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3203,(R Z7058 u98 98),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z622 15),(R Z4566 u36 36),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1791,(R (R Z5411 u22 22) u86 86),Z1791,Z1791⟩,⟨(R u113 Z2538 113),(R Z6624 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,(R Z7158 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R Z7479 u108 108),(R u65 Z34 65)⟩,⟨(R u79 Z793 79),Z4894,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2001,Z5968,Z2001,Z2001⟩,⟨(R u127 Z2840 127),(R Z6819 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3841,(R (R Z7668 u104 104) u108 108),(R u65 Z237 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5055 u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2235,Z6244,Z2235,Z2235⟩,⟨Z3085,(R Z6977 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z4190 u22 22) u84 84) u86 86),(R (R (R Z7752 u98 98) u104 104) u118 118),(R u1 Z421 1)⟩,⟨Z1482,(R Z5308 u84 84),Z1482,Z1482⟩,⟨(R u106 Z2391 106),Z6512,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3237 63),Z7098,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z679,Z4634,Z679,Z679⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5694,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u49 Z2595 49),Z6660,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3412,Z7324,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3699,Z7584,(R u1 Z91 1)⟩,⟨Z960,(R (R Z4934 u76 76) u84 84),Z960,Z960⟩,⟨Z2039,Z6020,Z2039,Z2039⟩,⟨(R Z2884 u24 24),(R Z6840 u98 98),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z284,Z3879,(R Z7688 u98 98),Z284⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z5152 u36 36),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2301,Z6300,Z2301,Z2301⟩,⟨(R Z3118 u108 108),(R (R Z6994 u98 98) u104 104),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4282 u22 22) u86 86),(R Z7800 u104 104),(R Z481 u42 42)⟩,⟨(R u96 Z1530 96),(R (R (R Z5353 u22 22) u36 36) u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2468,(R (R Z6551 u98 98) u108 108),Z2468,Z2468⟩,⟨(R u127 Z3258 127),(R Z7116 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z706,Z4714,Z706,Z706⟩,⟨Z1901,(R Z5782 u36 36),Z1901,Z1901⟩,⟨Z2647,(R Z6695 u118 118),Z2647,Z2647⟩,⟨Z3463,(R Z7346 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R Z7617 u104 104),Z141⟩,⟨(R u18 Z986 18),(R Z4985 u76 76),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R Z2108 u42 42),Z6087,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2953 113),Z6882,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4036,(R Z7710 u118 118),(R u15 Z318 15)⟩,⟨Z1371,Z5188,Z1371,Z1371⟩,⟨Z2342,Z6408,Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R Z7014 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z573,(R Z4332 u36 36),(R (R Z7830 u104 104) u118 118),Z573⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5387 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2516 49),Z6587,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3298 127),(R (R Z7132 u98 98) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4774 u36 36) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1928,Z5810,Z1928,Z1928⟩,⟨(R Z2696 u84 84),(R Z6729 u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3517,(R Z7395 u118 118),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7443,(R u65 Z21 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z4864 u36 36),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5869,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2767,Z6781,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z200 1),Z3811,(R (R Z7647 u98 98) u108 108),(R u1 Z200 1)⟩,⟨(R u88 Z1156 88),(R Z5035 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2192,(R Z6144 u104 104),Z2192,Z2192⟩,⟨(R u127 Z3045 127),Z6938,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4120 u76 76),(R (R Z7739 u98 98) u118 118),(R Z378 u24 24)⟩,⟨(R u26 Z1410 26),(R (R Z5273 u36 36) u84 84),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2376,(R Z6476 u108 108),Z2376,Z2376⟩,⟨Z3222,Z7067,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z645 79),(R Z4576 u36 36),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1799,(R (R Z5415 u22 22) u86 86),Z1799,Z1799⟩,⟨(R u49 Z2543 49),(R Z6632 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3373,(R Z7166 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3661,Z7569,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4901,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2016,(R Z5991 u98 98),Z2016,Z2016⟩,⟨(R u127 Z2849 127),Z6825,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z247,Z3860,(R Z7672 u104 104),Z247⟩,⟨(R u26 Z1242 26),(R (R Z5075 u22 22) u86 86),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R Z2240 u108 108),Z6260,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3093,Z6981,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z434 65),(R Z4218 u84 84),(R (R Z7759 u98 98) u108 108),(R u65 Z434 65)⟩,⟨Z1493,(R (R Z5321 u22 22) u86 86),Z1493,Z1493⟩,⟨Z2398,Z6524,Z2398,Z2398⟩,⟨(R u63 Z3242 63),Z7104,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z690,Z4676,Z690,Z690⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z5758 u36 36),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u49 Z2610 49),(R Z6668 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,Z7331,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R Z7588 u98 98),(R u1 Z104 1)⟩,⟨(R Z965 u84 84),(R (R (R Z4940 u22 22) u76 76) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2046,Z6028,Z2046,Z2046⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6856 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R Z294 u86 86),Z3883,(R (R Z7692 u98 98) u108 108),(R Z294 u86 86)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z5159,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2316,(R Z6312 u98 98),Z2316,Z2316⟩,⟨(R Z3122 u108 108),(R Z6998 u98 98),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z512,(R (R Z4294 u22 22) u86 86),(R Z7808 u108 108),Z512⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5373 u22 22) u36 36) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2478,(R Z6559 u98 98),Z2478,Z2478⟩,⟨(R u63 Z3266 63),Z7120,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z711,Z4732,Z711,Z711⟩,⟨Z1911,(R Z5786 u36 36),Z1911,Z1911⟩,⟨(R Z2668 u36 36),(R Z6703 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3488,(R Z7351 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z162,Z3761,(R Z7624 u108 108),Z162⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z5015 u36 36) u76 76),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R u106 Z2115 106),(R Z6096 u118 118),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2961,Z6890,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z7714 u104 104),(R u79 Z334 79)⟩,⟨Z1381,(R (R (R (R Z5198 u22 22) u36 36) u84 84) u86 86),Z1381,Z1381⟩,⟨Z2347,(R Z6423 u104 104),Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R Z7019 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z580,Z4364,(R Z7836 u108 108),Z580⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5392 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2526 113),(R Z6596 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,Z7137,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z732 15),(R Z4781 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1932,Z5814,Z1932,Z1932⟩,⟨Z2700,Z6737,Z2700,Z2700⟩,⟨Z3536,Z7415,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,Z7460,(R u65 Z25 65)⟩,⟨(R u15 Z762 15),Z4872,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),Z5890,(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨(R Z2778 u22 22),Z6790,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z213 1),Z3817,(R Z7651 u98 98),(R u1 Z213 1)⟩,⟨(R u88 Z1162 88),(R Z5046 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2204,Z6156,Z2204,Z2204⟩,⟨(R u127 Z3056 127),(R Z6964 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z390,Z4140,(R (R Z7743 u98 98) u108 108),Z390⟩,⟨Z1447,(R Z5281 u84 84),Z1447,Z1447⟩,⟨Z2382,Z6492,Z2382,Z2382⟩,⟨(R Z3227 u118 118),Z7073,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z656 79),Z4592,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1810,(R Z5611 u36 36),Z1810,Z1810⟩,⟨(R u49 Z2547 49),(R Z6640 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3392,Z7295,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3682,(R Z7573 u108 108),(R u1 Z42 1)⟩,⟨Z917,(R Z4919 u76 76),Z917,Z917⟩,⟨(R Z2025 u104 104),(R Z6003 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2859,(R Z6829 u98 98),Z2859,Z2859⟩⟩,⟨⟨Z269,Z3864,(R Z7679 u108 108),Z269⟩,⟨(R Z1283 u90 90),(R (R Z5082 u22 22) u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2252,(R Z6276 u108 108),Z2252,Z2252⟩,⟨Z3097,(R Z6985 u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z446 65),(R Z4246 u84 84),(R (R Z7768 u98 98) u118 118),(R u65 Z446 65)⟩,⟨(R Z1497 u95 95),(R (R Z5326 u22 22) u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6536 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R Z7108 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z694,Z4686,Z694,Z694⟩,⟨Z1886,(R Z5765 u36 36),Z1886,Z1886⟩,⟨(R u113 Z2623 113),(R Z6676 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3451,(R Z7336 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3726,(R Z7594 u98 98),(R u65 Z117 65)⟩,⟨(R u18 Z972 18),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z2053 u36 36),Z6056,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u49 Z2929 49),(R Z6866 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z3986 u22 22) u86 86),Z7697,(R Z298 u86 86)⟩,⟨(R u26 Z1311 26),Z5166,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2326,(R Z6332 u108 108),Z2326,Z2326⟩,⟨(R u63 Z3127 63),(R Z7002 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4300 u22 22) u86 86),(R Z7817 u118 118),(R u15 Z531 15)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R (R (R Z5378 u22 22) u36 36) u86 86),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R Z2503 u108 108),(R Z6567 u98 98),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3272 63),Z7124,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z716,(R Z4747 u76 76),Z716,Z716⟩,⟨Z1919,Z5793,Z1919,Z1919⟩,⟨Z2679,(R Z6711 u118 118),Z2679,Z2679⟩,⟨Z3496,(R (R Z7360 u98 98) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3765,Z7631,(R Z167 u36 36)⟩,⟨(R Z1049 u17 17),(R (R Z5020 u36 36) u76 76),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u106 Z2168 106),Z6112,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z2986 u42 42),(R Z6894 u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4084 u36 36) u76 76),(R Z7718 u108 108),(R u79 Z343 79)⟩,⟨(R Z1390 u95 95),(R (R (R Z5203 u22 22) u84 84) u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2352,Z6436,Z2352,Z2352⟩,⟨Z3194,Z7026,Z3194,Z3194⟩⟩,⟨⟨Z585,Z4460,(R Z7852 u118 118),Z585⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5396 u22 22) u86 86),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2530 113),(R Z6604 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R Z7147 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4789 u22 22) u36 36) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1936,Z5833,Z1936,Z1936⟩,⟨(R u49 Z2707 49),Z6747,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3543,Z7423,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,Z7428,(R u1 Z7 1)⟩,⟨(R u79 Z746 79),(R (R Z4795 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1941,Z5855,Z1941,Z1941⟩,⟨(R u113 Z2739 113),(R Z6769 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3791,Z7640,(R Z190 u84 84)⟩,⟨(R Z1071 u86 86),(R Z5026 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6127,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u106 Z3005 106),Z6919,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z357,(R Z4100 u76 76),(R Z7726 u108 108),Z357⟩,⟨(R u26 Z1397 26),(R (R Z5212 u36 36) u84 84),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2364,(R Z6455 u98 98),Z2364,Z2364⟩,⟨Z3199,Z7055,Z3199,Z3199⟩⟩,⟨⟨Z591,Z4508,Z591,Z591⟩,⟨(R Z1787 u36 36),(R (R Z5408 u22 22) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2535 113),Z6619,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3345,(R Z7155 u104 104),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R Z7471 u104 104),(R u65 Z30 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4881,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1984,Z5938,Z1984,Z1984⟩,⟨(R u63 Z2826 63),(R Z6816 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3831,Z7661,(R u65 Z227 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5051 u76 76),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2229,Z6165,Z2229,Z2229⟩,⟨Z3068,Z6973,Z3068,Z3068⟩⟩,⟨⟨Z406,Z4176,(R (R (R Z7749 u98 98) u104 104) u108 108),Z406⟩,⟨Z1479,(R Z5299 u84 84),Z1479,Z1479⟩,⟨(R u106 Z2387 106),Z6504,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3234 63),Z7095,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z669,Z4616,Z669,Z669⟩,⟨Z1817,Z5640,Z1817,Z1817⟩,⟨(R u113 Z2569 113),(R Z6651 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3399,Z7320,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,Z7580,(R u65 Z63 65)⟩,⟨(R Z939 u17 17),(R (R Z4929 u76 76) u84 84),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2033,Z6015,Z2033,Z2033⟩,⟨(R Z2881 u24 24),Z6836,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z275,Z3875,(R Z7685 u118 118),Z275⟩,⟨(R u26 Z1291 26),(R (R Z5087 u22 22) u86 86),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z6288 u118 118),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3110,Z6991,Z3110,Z3110⟩⟩,⟨⟨Z459,(R (R (R Z4276 u22 22) u36 36) u86 86),Z7786,Z459⟩,⟨Z1510,(R (R Z5349 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6544 u98 98) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7113 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z703,Z4704,Z703,Z703⟩,⟨Z1897,(R Z5777 u36 36),Z1897,Z1897⟩,⟨(R u113 Z2635 113),(R Z6687 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,Z7342,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,Z7611,(R u65 Z129 65)⟩,⟨Z980,(R (R (R Z4951 u22 22) u76 76) u86 86),Z980,Z980⟩,⟨(R Z2104 u42 42),(R Z6076 u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2946 113),(R Z6877 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4018,Z7706,(R u15 Z308 15)⟩,⟨Z1366,Z5180,Z1366,Z1366⟩,⟨Z2338,Z6348,Z2338,Z2338⟩,⟨(R u127 Z3152 127),(R Z7011 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4310 u22 22) u86 86),(R Z7827 u104 104),(R u79 Z557 79)⟩,⟨Z1659,(R (R Z5384 u22 22) u86 86),Z1659,Z1659⟩,⟨(R u49 Z2511 49),Z6579,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3295 127),(R Z7129 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z721,Z4764,Z721,Z721⟩,⟨Z1925,Z5806,Z1925,Z1925⟩,⟨Z2690,Z6723,Z2690,Z2690⟩,⟨Z3510,(R Z7382 u104 104),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3589,Z7436,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z751 79),(R Z4859 u36 36),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1948,Z5861,Z1948,Z1948⟩,⟨(R Z2750 u118 118),Z6776,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z194,Z3799,(R Z7644 u98 98),Z194⟩,⟨Z1129,(R Z5032 u76 76),Z1129,Z1129⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6136,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u63 Z3024 63),(R Z6925 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z375,(R Z4114 u76 76),Z7731,Z375⟩,⟨Z1404,(R (R Z5269 u36 36) u84 84),Z1404,Z1404⟩,⟨Z2372,(R Z6467 u104 104),Z2372,Z2372⟩,⟨Z3209,(R Z7061 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z630 15),(R Z4568 u36 36),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1796,(R (R Z5412 u22 22) u86 86),Z1796,Z1796⟩,⟨(R u113 Z2540 113),Z6627,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3359,(R Z7163 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3647,(R Z7488 u118 118),Z35⟩,⟨(R u96 (R u79 Z794 79) 96),Z4898,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2002,Z5980,Z2002,Z2002⟩,⟨(R u127 Z2841 127),Z6821,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3847,(R Z7669 u104 104),(R u65 Z238 65)⟩,⟨Z1235,(R Z5056 u76 76),Z1235,Z1235⟩,⟨(R Z2236 u108 108),Z6248,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3086,Z6978,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4191 u22 22) u84 84) u86 86),(R (R Z7753 u98 98) u104 104),(R u1 Z424 1)⟩,⟨Z1490,(R (R Z5314 u22 22) u86 86),Z1490,Z1490⟩,⟨(R u106 Z2392 106),(R Z6516 u108 108),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3238 63),(R Z7100 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z684,Z4636,Z684,Z684⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5753 u36 36),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u49 Z2597 49),Z6663,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3413,(R Z7325 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3701,Z7585,(R u1 Z92 1)⟩,⟨Z961,(R (R Z4935 u76 76) u84 84),Z961,Z961⟩,⟨Z2040,(R Z6023 u118 118),Z2040,Z2040⟩,⟨(R Z2885 u24 24),(R (R Z6841 u98 98) u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z286,Z3880,(R Z7689 u98 98),Z286⟩,⟨(R u26 Z1298 26),(R Z5153 u36 36),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2304,Z6301,Z2304,Z2304⟩,⟨Z3119,(R Z6995 u98 98),Z3119,Z3119⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4284 u22 22) u86 86),(R (R Z7801 u104 104) u118 118),(R u106 Z492 106)⟩,⟨Z1536,(R (R Z5354 u22 22) u86 86),Z1536,Z1536⟩,⟨Z2471,(R (R Z6552 u98 98) u108 108),Z2471,Z2471⟩,⟨(R u127 Z3260 127),Z7117,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z708,Z4716,Z708,Z708⟩,⟨Z1905,(R Z5783 u36 36),Z1905,Z1905⟩,⟨Z2654,(R Z6696 u118 118),Z2654,Z2654⟩,⟨Z3464,(R Z7348 u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z147,Z3758,(R Z7618 u108 108),Z147⟩,⟨(R Z995 u24 24),(R Z4989 u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2110 106),Z6088,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2955 113),(R Z6883 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4052 u76 76),Z7711,(R u15 Z320 15)⟩,⟨Z1375,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1375,Z1375⟩,⟨Z2343,(R Z6412 u98 98),Z2343,Z2343⟩,⟨(R u127 Z3163 127),Z7015,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z574,Z4336,(R Z7831 u104 104),Z574⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5388 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2518 49),Z6588,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7134 u98 98),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4775 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1929,Z5811,Z1929,Z1929⟩,⟨(R Z2697 u84 84),Z6732,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3521,Z7396,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R Z7445 u98 98),(R u65 Z22 65)⟩,⟨Z758,(R Z4865 u36 36),Z758,Z758⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),Z5870,(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨Z2774,Z6782,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z201 1),Z3813,(R Z7648 u98 98),(R u1 Z201 1)⟩,⟨(R u88 Z1158 88),(R Z5042 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2193,Z6148,Z2193,Z2193⟩,⟨(R u127 Z3049 127),(R Z6939 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4126 u22 22) u86 86),(R Z7740 u98 98),(R Z379 u24 24)⟩,⟨Z1414,(R (R Z5274 u36 36) u84 84),Z1414,Z1414⟩,⟨(R u106 Z2379 106),Z6480,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3224 u118 118),Z7069,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4580 u36 36),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1800,(R (R Z5416 u22 22) u86 86),Z1800,Z1800⟩,⟨(R u49 Z2544 49),(R (R Z6635 u104 104) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,(R Z7170 u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,Z7570,(R u1 Z39 1)⟩,⟨(R u26 (R u18 Z878 18) 26),Z4902,(R u26 (R u18 Z878 18) 26),(R u26 (R u18 Z878 18) 26)⟩,⟨Z2019,(R Z5992 u98 98),Z2019,Z2019⟩,⟨(R u127 Z2850 127),Z6826,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z249,Z3861,(R Z7673 u108 108),Z249⟩,⟨Z1274,(R (R (R Z5078 u22 22) u36 36) u86 86),Z1274,Z1274⟩,⟨Z2241,Z6264,Z2241,Z2241⟩,⟨Z3094,(R Z6982 u98 98),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z437 65),(R Z4230 u84 84),(R (R (R Z7761 u98 98) u108 108) u118 118),(R u65 Z437 65)⟩,⟨(R Z1494 u95 95),(R (R Z5323 u22 22) u86 86),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2401,(R Z6528 u118 118),Z2401,Z2401⟩,⟨(R u63 Z3244 63),(R Z7105 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z691,Z4678,Z691,Z691⟩,⟨Z1871,(R Z5762 u36 36),Z1871,Z1871⟩,⟨Z2619,Z6669,Z2619,Z2619⟩,⟨Z3432,Z7332,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z113,Z3719,(R (R Z7590 u98 98) u104 104),Z113⟩,⟨(R Z966 u84 84),(R (R (R (R Z4942 u22 22) u36 36) u76 76) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2050,Z6032,Z2050,Z2050⟩,⟨Z2912,(R Z6861 u118 118),Z2912,Z2912⟩⟩,⟨⟨Z295,Z3885,(R Z7694 u98 98),Z295⟩,⟨(R u26 (R u18 Z1305 18) 26),Z5160,(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2317,Z6316,Z2317,Z2317⟩,⟨(R Z3123 u108 108),(R (R Z6999 u98 98) u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4296 u22 22) u86 86),(R (R Z7810 u108 108) u118 118),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5374 u22 22) u36 36) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2479,(R Z6560 u98 98),Z2479,Z2479⟩,⟨(R u63 Z3267 63),(R Z7121 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z712,(R (R (R Z4735 u22 22) u76 76) u86 86),Z712,Z712⟩,⟨Z1912,Z5790,Z1912,Z1912⟩,⟨(R Z2670 u36 36),(R Z6704 u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3489,Z7352,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3762,(R Z7626 u108 108),(R Z163 u36 36)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5016 u36 36) u76 76),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u106 Z2116 106),Z6099,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2965,(R Z6891 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z335 79),(R Z4064 u76 76),(R Z7715 u104 104),(R u79 Z335 79)⟩,⟨Z1382,(R (R (R Z5199 u22 22) u84 84) u86 86),Z1382,Z1382⟩,⟨Z2348,(R Z6424 u104 104),Z2348,Z2348⟩,⟨Z3175,(R (R Z7020 u104 104) u118 118),Z3175,Z3175⟩⟩,⟨⟨Z581,Z4436,(R Z7842 u118 118),Z581⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R Z5393 u22 22) u86 86),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2527 113),Z6599,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,(R Z7140 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4784 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1933,Z5824,Z1933,Z1933⟩,⟨(R u49 Z2701 49),(R Z6741 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3538,(R Z7416 u104 104),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R Z7461 u104 104),(R u65 Z26 65)⟩,⟨(R u15 Z763 15),Z4873,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1977,Z5902,Z1977,Z1977⟩,⟨(R Z2779 u22 22),Z6806,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z218,Z3823,Z7652,Z218⟩,⟨(R u88 Z1165 88),(R Z5047 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2210,Z6159,Z2210,Z2210⟩,⟨(R u127 Z3057 127),Z6968,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4152 u36 36),(R Z7744 u98 98),(R u88 Z391 88)⟩,⟨Z1452,(R Z5282 u84 84),Z1452,Z1452⟩,⟨Z2383,(R Z6495 u98 98),Z2383,Z2383⟩,⟨(R Z3228 u118 118),Z7074,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z657 79),Z4600,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1812,(R Z5613 u36 36),Z1812,Z1812⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6643 u104 104),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3393,Z7296,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3684,Z7575,(R u18 (R u1 Z43 1) 18)⟩,⟨Z922,(R Z4920 u76 76),Z922,Z922⟩,⟨(R Z2027 u104 104),(R Z6004 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2860,Z6831,Z2860,Z2860⟩⟩,⟨⟨(R Z270 u22 22),Z3866,(R (R Z7680 u108 108) u118 118),(R Z270 u22 22)⟩,⟨(R Z1285 u90 90),(R (R Z5083 u22 22) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2261,Z6280,Z2261,Z2261⟩,⟨Z3099,Z6986,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4254 u22 22) u86 86),(R Z7774 u118 118),(R u65 Z447 65)⟩,⟨(R Z1499 u95 95),(R (R (R Z5342 u22 22) u36 36) u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6539 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),Z7109,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z695,Z4688,Z695,Z695⟩,⟨Z1892,(R Z5766 u36 36),Z1892,Z1892⟩,⟨(R u113 Z2624 113),(R Z6679 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3452,(R Z7338 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3729,(R Z7596 u98 98),(R u65 Z118 65)⟩,⟨(R u18 Z973 18),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z2056 u36 36),Z6060,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u49 Z2932 49),(R (R Z6867 u104 104) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z3988 u22 22) u86 86),Z7699,(R Z299 u86 86)⟩,⟨Z1341,Z5168,Z1341,Z1341⟩,⟨Z2327,Z6336,Z2327,Z2327⟩,⟨(R u63 Z3128 63),(R Z7007 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4302 u22 22) u86 86),(R (R Z7823 u104 104) u108 108),(R u79 Z550 79)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R (R Z5379 u22 22) u36 36) u86 86),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R Z2504 u104 104),(R Z6568 u98 98),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3291 127),Z7125,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z717,(R Z4748 u76 76),Z717,Z717⟩,⟨Z1920,Z5802,Z1920,Z1920⟩,⟨Z2681,(R Z6712 u118 118),Z2681,Z2681⟩,⟨Z3498,(R Z7370 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z174,Z3767,(R Z7632 u118 118),Z174⟩,⟨Z1063,(R Z5021 u76 76),Z1063,Z1063⟩,⟨(R u106 Z2169 106),Z6120,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2992,Z6895,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z344 79),(R Z4086 u76 76),Z7720,(R u79 Z344 79)⟩,⟨(R Z1392 u95 95),(R (R (R Z5204 u22 22) u84 84) u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2357,Z6440,Z2357,Z2357⟩,⟨Z3195,(R (R Z7029 u108 108) u118 118),Z3195,Z3195⟩⟩,⟨⟨Z586,Z4464,Z586,Z586⟩,⟨(R Z1737 u42 42),(R (R Z5404 u22 22) u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2531 113),Z6608,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R Z7150 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4790 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1937,Z5834,Z1937,Z1937⟩,⟨(R u49 Z2712 49),Z6764,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3563,(R Z7424 u98 98),Z3563,Z3563⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33885 ok33885)
