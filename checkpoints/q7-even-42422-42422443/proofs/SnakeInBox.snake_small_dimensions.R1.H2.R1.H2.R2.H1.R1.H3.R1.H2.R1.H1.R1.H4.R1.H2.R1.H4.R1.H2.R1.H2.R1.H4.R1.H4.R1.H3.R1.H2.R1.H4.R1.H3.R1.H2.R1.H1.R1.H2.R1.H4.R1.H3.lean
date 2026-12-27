import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s13207 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 81370840121364) (lf 155655) (lf 155655)) (lf 1728595) (lf 3178773) (lf 9298086856935755857978)) (node (node (lf 14429905047) (lf 9002920932959310135346) (lf 14429905047) (lf 14429905047)) (lf 1827031) (lf 3539297) (lf 6375915528)) (node (lf 319523) (lf 7852679219) (lf 9297978747454954586128) (lf 14966161468)) (node (lf 8120705081) (lf 68727329366077) (lf 9298086840443081441308) (lf 101162049536008))) (node (node (node (lf 91269532598407) (lf 828743702276407316) (lf 91269532598407) (lf 91269532598407)) (lf 1761367) (lf 3260715) (lf 9298086860234290741312)) (node (node (lf 14698127515) (lf 101162318004280) (lf 14698127515) (lf 14698127515)) (lf 7315726437) (lf 3457393) (lf 122609103093772)) (node (lf 162731479318536) (lf 16980582645) (lf 1080943082922934288) (lf 134148203995224)) (node (lf 68723570860061) (lf 115457138689183988937637950) (lf 9297978763947629002798) (lf 1098993765584617480))) (node (node (node (lf 5301739535) (lf 1098959680724205588) (lf 5301739535) (lf 5301739535)) (lf 138003542139083) (lf 3473729) (lf 981902372551442508)) (node (node (lf 120957017759892) (lf 1098979471933636664) (lf 120957017759892) (lf 120957017759892)) (lf 7315742795) (lf 3416479) (lf 122605479182356)) (node (lf 11289920815357025861650) (lf 16577650871) (lf 9298275985030361579536) (lf 120952453169160)) (node (lf 581699) (lf 8658067569) (lf 9150548926545760272430) (lf 828753594659684364))) (node (node (node (lf 12013723795) (lf 5906071594) (lf 12013723795) (lf 12013723795)) (lf 68725718491165) (lf 3359063) (lf 8855446079352376918102)) (node (node (lf 1826967) (lf 134148204101720) (lf 1826967) (lf 1826967)) (lf 16175194343) (lf 9150287701274697891856) (lf 14965997610)) (node (lf 93696104730989123407855638) (lf 140754200461496) (lf 9150422815860589019164) (lf 7248101384)) (node (lf 51132458688525) (lf 17248821441) (lf 1116992771199696950) (lf 115455700910092)))) (node (node (node (node (lf 1138823) (lf 801722102230433812) (lf 1138823) (lf 1138823)) (lf 12470512453668770955282) (lf 3424537) (lf 9150666026733141884986)) (node (node (lf 5972860937) (lf 990889780731117618) (lf 5972860937) (lf 5972860937)) (lf 12986944728738600517664) (lf 3309923) (lf 122610311200776)) (node (lf 3691372583) (lf 16846315699) (lf 8264979093723850162192) (lf 122610311200838)) (node (lf 16711622839) (lf 114852675792889672121417788) (lf 8265123215508996046876) (lf 115454224334856))) (node (node (node (lf 2885787659) (lf 81369766526996) (lf 2885787659) (lf 2885787659)) (lf 122060220809366) (lf 3162419) (lf 8265123235300205346880)) (node (node (lf 1286173) (lf 8117477220718175928376) (lf 1286173) (lf 1286173)) (lf 7047274567) (lf 3178869) (lf 122610311200780)) (node (lf 11142328850567594819598) (lf 8121147495) (lf 8043744265628499492880) (lf 1099000919389798492)) (node (lf 516155) (lf 2105567) (lf 9150449847353957941294) (lf 120953259130888))) (node (node (node (lf 11745222791) (lf 1098959680724336660) (lf 11745222791) (lf 11745222791)) (lf 9224371956933029609626) (lf 3162439) (lf 1008926169741606988)) (node (node (lf 188431) (lf 6980042812) (lf 188431) (lf 188431)) (lf 16846250187) (lf 3383707) (lf 122605479329812)) (node (lf 12550824083) (lf 66528305946681) (lf 8264925057125391384604) (lf 828743699054886920)) (node (lf 12027736546106338197510) (lf 8658034785) (lf 9298140893534214635566) (lf 97863514603532))) (node (node (node (lf 1946329107) (lf 134148203937834) (lf 1946329107) (lf 1946329107)) (lf 16980353243) (lf 3359067) (lf 9150593986731289870426)) (node (lf 2214830097) (lf 16040911023) (lf 7600842263873569800208) (lf 1004418177570586674)) (node (lf 7010591510958326464662) (lf 8255135803) (lf 8043645193033766928412) (lf 909824986230177800)) (node (lf 1495254456089550860) (lf 3219847) (lf 864793388137316410) (lf 134148203937804)))) (node (node (node (node (lf 872488965) (lf 801722104512135188) (lf 872488965) (lf 872488965)) (lf 1089990970954113170) (lf 3490077) (lf 963875879145537600)) (node (node (lf 10330573028833030750216) (lf 990889781536456754) (lf 10330573028833030750216) (lf 10330573028833030750216)) (lf 1153045214564941984) (lf 3178861) (lf 134148203995144)) (node (lf 100067236438150) (lf 13724936103172250681444) (lf 7600923328666862616592) (lf 115455096979538)) (node (lf 33539064487979) (lf 140754468946140) (lf 9150593952646429409308) (lf 7248248840))) (node (node (node (lf 42332338626571) (lf 1098959680724058132) (lf 42332338626571) (lf 42332338626571)) (lf 6510288983) (lf 3424567) (lf 8855446067257749012544)) (node (node (lf 51131384569869) (lf 990893079266000952) (lf 51131384569869) (lf 51131384569869)) (lf 135255904018598) (lf 3309941) (lf 134155384815628)) (node (lf 1581231) (lf 7986667575) (lf 8265123208911926280208) (lf 134155384815724)) (node (lf 1564859) (lf 2056415) (lf 1080959575597350958) (lf 134148204101640))) (node (node (node (lf 1224988445433233416) (lf 8117396146029278461990) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 68725987057755) (lf 3490125) (lf 1117015860944044108)) (node (node (lf 1319055) (lf 7248609340) (lf 1319055) (lf 1319055)) (lf 62129722662989) (lf 105558217089088) (lf 122605479493652)) (node (lf 16443187379) (lf 113643491687329514818043960) (lf 6863008536317934354460) (lf 1098959680723648520)) (node (lf 129207314800843) (lf 8657838145) (lf 9150666020136072118318) (lf 990893079265738764))) (node (node (node (lf 1286293) (lf 97862440943666) (lf 1286293) (lf 1286293)) (lf 16980353181) (lf 3244381) (lf 9298240000213807661152)) (node (lf 794657) (lf 13577380161132323242088) (lf 8855220860888101011472) (lf 105015709204536)) (node (lf 9076653868811560468630) (lf 16980598971) (lf 9298023790048298139676) (lf 97863514603528)) (node (lf 13893197967) (lf 3293453) (lf 9150449853951027707962) (lf 6789149498030877360148)))) (node (node (node (node (lf 4764803079) (lf 828743699994705940) (lf 4764803079) (lf 4764803079)) (lf 2007261) (lf 3473695) (lf 1116998268757835840)) (node (node (lf 6107389979) (lf 945857082320977976) (lf 6107389979) (lf 6107389979)) (lf 1925351) (lf 3285391) (lf 122607492284428)) (node (lf 3825524745) (lf 1675407239156768868) (lf 8855301925681393827856) (lf 122610311200856)) (node (lf 1126004372998078618) (lf 1056879) (lf 9298275991627431346204) (lf 111056580591624))) (node (node (node (lf 9887797112474035109892) (lf 9002956945263654748180) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 1794139) (lf 3277117) (lf 9298239982621621616704)) (node (node (lf 990879889489084564) (lf 990893080071340088) (lf 990879889489084564) (lf 990879889489084564)) (lf 8121032805) (lf 3506553) (lf 860288693830090772)) (node (lf 1974465) (lf 16712130743) (lf 9150593946049359642640) (lf 97859890413576)) (node (lf 96718788228421268288241696) (lf 2023615) (lf 9150512897748741242926) (lf 81369766199308))) (node (node (node (lf 1187983) (lf 97862440861738) (lf 1187983) (lf 1187983)) (lf 68725718605853) (lf 3162451) (lf 1135043453861691468)) (node (node (lf 1269903) (lf 111057923014730) (lf 1269903) (lf 1269903)) (lf 7584211023) (lf 702640711807500304) (lf 860288695038050342)) (node (lf 2007225) (lf 1153058410315284664) (lf 837755297698627612) (lf 1098969576328445960)) (node (lf 119860593516682) (lf 17249050817) (lf 9297996782744185028662) (lf 5906071564))) (node (node (node (lf 12282159251) (lf 97863514767410) (lf 12282159251) (lf 12282159251)) (lf 778327) (lf 3440993) (lf 81370235961352)) (node (lf 12953329821) (lf 1657395039200706664) (lf 8043600150440423374864) (lf 101162318291000)) (node (lf 466999) (lf 16846250171) (lf 1008892084881031196) (lf 101159767834632)) (node (lf 1695889) (lf 3440913) (lf 1008908577555447866) (lf 81368558419988))))) (node (node (node (node (node (lf 155659) (lf 81371108556820) (lf 155659) (lf 155659)) (lf 12470512453668972421186) (lf 3293461) (lf 9298140900131284402234)) (node (node (lf 963870385950048390) (lf 945853784188928050) (lf 963870385950048390) (lf 963870385950048390)) (lf 1827023) (lf 3162467) (lf 115455096930312)) (node (lf 352291) (lf 8255332403) (lf 7084387473004291375120) (lf 115455096930374)) (node (lf 8120705081) (lf 68727329235005) (lf 8043744272225569259548) (lf 101162317971464))) (node (node (node (lf 73733) (lf 828743702544842772) (lf 73733) (lf 73733)) (lf 48934106587207) (lf 3309867) (lf 8265105220901695832128)) (node (node (lf 12550627475) (lf 1098979471933276216) (lf 12550627475) (lf 12550627475)) (lf 7852597349) (lf 3482023) (lf 122609640030220)) (node (lf 10994736874783047434250) (lf 2040053) (lf 1116971880478769168) (lf 134155384815704)) (node (lf 68723839311901) (lf 2105595) (lf 837765193303277614) (lf 120952453791752))) (node (node (node (lf 5301985295) (lf 990873289130475540) (lf 5301985295) (lf 5301985295)) (lf 121510733373595) (lf 3506497) (lf 1008923970718318668)) (node (node (lf 270351) (lf 1098979471933669432) (lf 270351) (lf 270351)) (lf 7315742763) (lf 3506557) (lf 945837291984273428)) (node (lf 12550856883) (lf 2039929) (lf 6715398554930970476572) (lf 6979420168)) (node (lf 680003) (lf 8658067553) (lf 9298122879135705120814) (lf 91266444738572))) (node (node (node (lf 12013756563) (lf 6979813418) (lf 12013756563) (lf 12013756563)) (lf 12839492374438441861196) (lf 3178841) (lf 9298167937122211463254)) (node (node (lf 1826959) (lf 120953527664732) (lf 1826959) (lf 1826959)) (lf 16040943823) (lf 9297861653864642740240) (lf 122610311200810)) (node (lf 93696104730989123407757334) (lf 2056315) (lf 9297996768450533867548) (lf 134148203560968)) (node (lf 59928551710733) (lf 9482761497348356702400) (lf 9150666024534118629430) (lf 120952453791756)))) (node (node (node (node (lf 1204359) (lf 7748434233061047418900) (lf 1204359) (lf 1204359)) (lf 14698602707) (lf 3473689) (lf 9298239979323086733370)) (node (node (lf 5973155861) (lf 97863514914866) (lf 5973155861) (lf 5973155861)) (lf 12987084341976450695200) (lf 3342691) (lf 6980100104)) (node (lf 100617059360903) (lf 16309182643) (lf 9150422809263519252496) (lf 6980100166)) (node (lf 136902151184567) (lf 1153060609606975708) (lf 9150566931048665137180) (lf 5906071560))) (node (node (node (lf 13624270987) (lf 81370840268820) (lf 13624270987) (lf 13624270987)) (lf 1108007568553951382) (lf 3309875) (lf 8855419045659984740416)) (node (node (lf 33537050976269) (lf 909828287046959160) (lf 33537050976269) (lf 33537050976269)) (lf 6912794663) (lf 3195253) (lf 6980100108)) (node (lf 11745419407) (lf 8121147479) (lf 8265105194513416765456) (lf 7248609375)) (node (lf 516151) (lf 2105535) (lf 9298023799943902789678) (lf 120953527566344))) (node (node (node (lf 13892706439) (lf 1098959680724369428) (lf 13892706439) (lf 13892706439)) (lf 9224371956382669815962) (lf 3211591) (lf 1080983764853276748)) (node (node (lf 86441664369572614215221262) (lf 7248478268) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 137454927306954) (lf 3506559) (lf 1004423673115541524)) (node (lf 16308986035) (lf 66527500640313) (lf 8855220867485170778140) (lf 81367887151112)) (node (lf 12027736550504384708614) (lf 8658034753) (lf 8855446057362144362542) (lf 101159096745996))) (node (node (node (lf 1243008891726479364) (lf 828760191998033970) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 14832853149) (lf 3391835) (lf 9298167939321234718810)) (node (lf 6509830173) (lf 16040714415) (lf 7895990169053459496976) (lf 122607492759602)) (node (lf 9076653869361651925158) (lf 16980599027) (lf 8265006121918684200988) (lf 945853783786012680)) (node (lf 1695823) (lf 3285391) (lf 7600923351756606799930) (lf 120953259130892)))) (node (node (node (node (lf 1409359877) (lf 801722104780570644) (lf 1409359877) (lf 1409359877)) (lf 1810643) (lf 3522845) (lf 981890277923455040)) (node (node (lf 10330573028833030733832) (lf 9003001997752602951730) (lf 10330573028833030733832) (lf 10330573028833030733832)) (lf 942181) (lf 3244397) (lf 122605478772748)) (node (lf 126456052433063) (lf 1675407239156768882) (lf 7896071233846752313360) (lf 1004423677276291154)) (node (lf 94905178124558541550600218) (lf 139105000128732) (lf 9298167905236374257692) (lf 134148203708424))) (node (node (node (lf 42332338626565) (lf 909808495569223700) (lf 42332338626565) (lf 42332338626565)) (lf 8120901719) (lf 3506487) (lf 9150593972437638709312)) (node (node (lf 85837127663781805736280084) (lf 101162049798200) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 7584161895) (lf 3252619) (lf 860278798225293332)) (node (lf 1433745) (lf 16712130803) (lf 8855419019271705673744) (lf 81365202731016)) (node (lf 1564855) (lf 2056383) (lf 1116988373153185838) (lf 81366679191564))) (node (node (node (lf 1224996691971784716) (lf 9002839861568947552294) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 53332555816989) (lf 3359055) (lf 1135030259721961548)) (node (node (lf 1564833) (lf 134148204068924) (lf 1564833) (lf 1564833)) (lf 68727060930637) (lf 1080987063388209187) (lf 1099000914557960212)) (node (lf 1466517) (lf 113643749955258445145505848) (lf 819740899189112860) (lf 828753594659684360)) (node (lf 120410416439435) (lf 17249050873) (lf 9298239972726016966702) (lf 101162049536012))) (node (node (node (lf 450583) (lf 97863514685490) (lf 450583) (lf 450583)) (lf 1135030266232520860) (lf 3318163) (lf 9298276029010826690656)) (node (lf 4362346513) (lf 1657386792662171752) (lf 9150368766067990708240) (lf 101161445818424)) (node (lf 1515577) (lf 16846315739) (lf 927827290380402716) (lf 97863783038984)) (node (lf 1071978770998050958) (lf 3326221) (lf 9298023806540972556346) (lf 801722100888190996)))) (node (node (node (node (lf 4765048839) (lf 7748461254658811691028) (lf 4765048839) (lf 4765048839)) (lf 1810581) (lf 3490079) (lf 1135012667535753280)) (node (node (lf 10537361555) (lf 101160975827000) (lf 10537361555) (lf 10537361555)) (lf 1990887) (lf 3375473) (lf 14965768204)) (node (lf 7046897703) (lf 16712114419) (lf 9150449830861283524624) (lf 6980100184)) (node (lf 137451705688218) (lf 1007727) (lf 819750794793762862) (lf 111057654333448))) (node (node (node (lf 1171471) (lf 990873288056700948) (lf 1171471) (lf 1171471)) (lf 104576584825608357357961242) (lf 3350935) (lf 9298276011418640646208)) (node (node (lf 990879889489084564) (lf 990893080339775544) (lf 990879889489084564) (lf 990879889489084564)) (lf 8121098345) (lf 3539321) (lf 828743701672427540)) (node (lf 1974417) (lf 16577880279) (lf 9298167898639304491024) (lf 101158827950088)) (node (lf 11806492703664705601568) (lf 1958111) (lf 9298086850338686091310) (lf 81370839941132))) (node (node (node (lf 3422724115) (lf 101159096746026) (lf 3422724115) (lf 3422724115)) (lf 68725987057741) (lf 3195219) (lf 8265105228598277226574)) (node (node (lf 1564827) (lf 120953527566424) (lf 1564827) (lf 1564827)) (lf 7584210991) (lf 8043483056850111528976) (lf 105014501015590)) (node (lf 2007189) (lf 1153058410315284664) (lf 7600896313666168111132) (lf 97859890659336)) (node (lf 128656686538890) (lf 17249018097) (lf 864791189114060854) (lf 6979813388))) (node (node (node (lf 14429642899) (lf 909824987169898546) (lf 14429642899) (lf 14429642899)) (lf 778319) (lf 3473761) (lf 122605478772744)) (node (lf 15100813469) (lf 1974511) (lf 8264961079325340647440) (lf 1098979471933562936)) (node (lf 8120639543) (lf 16846119099) (lf 1080949679992700956) (lf 945857082320945160)) (node (lf 1974497) (lf 3457297) (lf 1080966172667117626) (lf 945837291111530516))))) (node (node (node (node (node (lf 286739) (lf 1098959680723828756) (lf 286739) (lf 286739)) (lf 12470404365078690807826) (lf 3375385) (lf 8855446063959214129210)) (node (node (lf 5972877333) (lf 8117513246216660074546) (lf 5972877333) (lf 5972877333)) (lf 1843297) (lf 3195235) (lf 6376062984)) (node (lf 417827) (lf 7718199347) (lf 837748700628860944) (lf 6376063046)) (node (lf 991289) (lf 68726792364093) (lf 8265105201110486532124) (lf 1098979471933243400))) (node (node (node (lf 139273) (lf 9002839851673342902292) (lf 139273) (lf 139273)) (lf 103367511432038939215052822) (lf 3359023) (lf 9150548936441364922432)) (node (node (lf 12550627467) (lf 101160975908920) (lf 12550627467) (lf 12550627467)) (lf 7852630117) (lf 3506545) (lf 6376062988)) (node (lf 10994736881380117200906) (lf 2072821) (lf 1134986279256686608) (lf 122610311299164)) (node (lf 1423205656064114716) (lf 2105591) (lf 8264979110216524578862) (lf 6980042760))) (node (node (node (lf 11745222795) (lf 9003001981259928535060) (lf 11745222795) (lf 11745222795)) (lf 120410684874907) (lf 3522881) (lf 1080981565829988428)) (node (node (lf 221207) (lf 5906153532) (lf 221207) (lf 221207)) (lf 7449960491) (lf 3539325) (lf 1004418175557320724)) (node (lf 12282388627) (lf 66528306077785) (lf 783712102170083356) (lf 134148203315208)) (node (lf 12027736550504854511682) (lf 8658067521) (lf 8855419035764380090414) (lf 5905924108))) (node (node (node (lf 14161436819) (lf 120952453791786) (lf 14161436819) (lf 14161436819)) (lf 15101305051) (lf 3227993) (lf 9150666042126304673878)) (node (node (lf 8191210140627507527822) (lf 134148204101736) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 16040943791) (lf 6715398548333900709904) (lf 14966161450)) (node (lf 100617327796375) (lf 8389615707) (lf 864776895462899740) (lf 97860561813512)) (node (lf 59929625468941) (lf 3162371) (lf 9298239977124063477814) (lf 6980042764)))) (node (node (node (node (lf 1204363) (lf 801722103438393364) (lf 1204363) (lf 1204363)) (lf 16309215443) (lf 3490073) (lf 9298276008120105762874)) (node (node (lf 5973155849) (lf 97863783350322) (lf 5973155849) (lf 5973155849)) (lf 12987084341976450662432) (lf 3178857) (lf 14966128648)) (node (lf 127005875364007) (lf 2007157) (lf 9297996761853464100880) (lf 14966161478)) (node (lf 16711688377) (lf 140754468946164) (lf 9298140883638609985564) (lf 120952453562376))) (node (node (node (lf 13624369291) (lf 81371108704276) (lf 13624369291) (lf 13624369291)) (lf 135254830145686) (lf 3326259) (lf 9150566950839874437184)) (node (node (lf 51129237020685) (lf 945857082723811384) (lf 51129237020685) (lf 51129237020685)) (lf 16040911015) (lf 3228021) (lf 14966128652)) (node (lf 16040452263) (lf 8121147447) (lf 8855401004873196158992) (lf 14966161512)) (node (lf 516143) (lf 2056439) (lf 927837185985052718) (lf 7248609288))) (node (node (node (lf 13892968591) (lf 828753594659717158) (lf 13892968591) (lf 13892968591)) (lf 1810525) (lf 3260743) (lf 1135026961187029068)) (node (node (lf 1319067) (lf 134148203937852) (lf 1319067) (lf 1319067)) (lf 68727060930667) (lf 783712101566103580) (lf 81370840555540)) (node (lf 1089973376620322962) (lf 113643749955258445950943288) (lf 9150368772665060474908) (lf 990873288056143880)) (node (lf 1663051) (lf 8657969249) (lf 9150593962542034059310) (lf 909828284765110284))) (node (node (node (lf 10537312403) (lf 828760193877082162) (lf 10537312403) (lf 10537312403)) (lf 16980386013) (lf 3473755) (lf 9298276025712291807322)) (node (lf 270353) (lf 1974385) (lf 8043564121643404345360) (lf 105015709057080)) (node (lf 9076653869361651925142) (lf 16980599019) (lf 8855301932278463594524) (lf 97862440861704)) (node (lf 12322920488879339945998) (lf 3293443) (lf 8265006138411358617658) (lf 7248609292)))) (node (node (node (node (lf 1409392645) (lf 9002812830075578630164) (lf 1409392645) (lf 1409392645)) (lf 2007251) (lf 3359007) (lf 1008911876090331200)) (node (node (lf 3959660571) (lf 1098976173398753330) (lf 3959660571) (lf 3959660571)) (lf 942187) (lf 3260781) (lf 105014500835340)) (node (lf 126455515504774) (lf 1675405039932162148) (lf 8043645186436697161744) (lf 115455701016658)) (node (lf 104466155454618) (lf 140754468896988) (lf 9150666010240467468316) (lf 6979895304))) (node (node (node (lf 42333143965709) (lf 909808495837659156) (lf 42333143965709) (lf 42333143965709)) (lf 8120967257) (lf 3359035) (lf 9298167925027583557696)) (node (node (lf 85837127663781805736280076) (lf 101162318233656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 8121032807) (lf 3424633) (lf 122605478952980)) (node (lf 1974447) (lf 16712130791) (lf 9150566924451595370512) (lf 91262015340552)) (node (lf 1564847) (lf 2023663) (lf 8265069182209072152622) (lf 801722100888010764))) (node (node (node (lf 1224996691971784712) (lf 91266713714726) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 68725718605901) (lf 3408207) (lf 1117024657037197388)) (node (node (lf 1826977) (lf 111057654448202) (lf 1826977) (lf 1826977)) (lf 13429788191944845590604) (lf 6862891436130552741904) (lf 105014500868134)) (node (lf 2007219) (lf 113643749955257345633878072) (lf 9297978754052024352796) (lf 91266444738568)) (node (lf 129207314768011) (lf 17249050865) (lf 9298276001523035996206) (lf 101162317971468))) (node (node (node (lf 712727) (lf 97862441025586) (lf 712727) (lf 712727)) (lf 794719) (lf 3375457) (lf 9298276037806919712880)) (node (lf 6509830161) (lf 1657395039200723052) (lf 9297942718657935556624) (lf 122607895248952)) (node (lf 4362543159) (lf 16846315707) (lf 963856087936237596) (lf 1098976173398310920)) (node (lf 1843407) (lf 3375377) (lf 927843783054819386) (lf 828743699055067156)))) (node (node (node (node (lf 11208351879) (lf 828743701202665492) (lf 11208351879) (lf 11208351879)) (lf 2007189) (lf 3375401) (lf 8855365002464456196160)) (node (node (lf 10537361547) (lf 990893079265771576) (lf 10537361547) (lf 10537361547)) (lf 1990891) (lf 3408241) (lf 6375915532)) (node (lf 7046750217) (lf 16980549875) (lf 9298023783451228373008) (lf 14966128728)) (node (lf 35738222026781) (lf 974959) (lf 8264961095818015064110) (lf 115455700910088))) (node (node (node (lf 1140973575) (lf 81370840498196) (lf 1140973575) (lf 1140973575)) (lf 104576584825608357357895706) (lf 3375425) (lf 1080977167783411788)) (node (node (lf 120957017759898) (lf 9003002001051137835064) (lf 120957017759898) (lf 120957017759898)) (lf 13282196226605860044900) (lf 3187075) (lf 1004403881905946644)) (node (lf 131954281660560) (lf 16577880247) (lf 9150666003643397701648) (lf 4026630152)) (node (lf 11806492703664705568800) (lf 9445859000902036996286) (lf 8265105211006091182126) (lf 81371108376588))) (node (node (node (lf 5570207763) (lf 101160975794218) (lf 5570207763) (lf 5570207763)) (lf 53332555702301) (lf 3277139) (lf 9150548944137946316878)) (node (node (lf 1826971) (lf 1098999263142838360) (lf 1826971) (lf 1826971)) (lf 7449731119) (lf 8264843985735028801552) (lf 105014501408806)) (node (lf 134152768077972) (lf 136905708437688) (lf 8264979100320919928860) (lf 101158828195848)) (node (lf 128657491845258) (lf 17249018081) (lf 9150449851752004452406) (lf 6979895308))) (node (node (node (lf 12282159239) (lf 8117477217419641045042) (lf 12282159239) (lf 12282159239)) (lf 1843423) (lf 3490145) (lf 105015708942344)) (node (lf 15101075617) (lf 2105585) (lf 8855256889685120040976) (lf 1099000916973879352)) (node (lf 8120639543) (lf 2072701) (lf 1116978477548535836) (lf 101160975794184)) (node (lf 1843345) (lf 3490065) (lf 1116994970222952506) (lf 81369766379540))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 801722101559345172) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12470512451469747699730) (lf 3408153) (lf 9298167921729048674362)) (node (node (lf 3825377289) (lf 945853785262669874) (lf 3825377289) (lf 3825377289)) (lf 12987084341976450695256) (lf 3260771) (lf 14965997576)) (node (lf 1368103) (lf 16577880243) (lf 8043618164838932889616) (lf 120952655151174)) (node (lf 12953526455) (lf 114852675792889672658419804) (lf 9150548916650155622428) (lf 4698112008))) (node (node (node (lf 1138699) (lf 81368558567444) (lf 1138699) (lf 1138699)) (lf 135254830145746) (lf 3506479) (lf 9298122889031309770816)) (node (node (lf 14698373275) (lf 990893079265853496) (lf 14698373275) (lf 14698373275)) (lf 1892455) (lf 3539313) (lf 14965997580)) (node (lf 1433647) (lf 8121147507) (lf 8043708236831480463376) (lf 122610311331932)) (node (lf 532543) (lf 2105583) (lf 864786791067549742) (lf 7248478216))) (node (node (node (lf 13892706443) (lf 81371109064724) (lf 13892706443) (lf 13892706443)) (lf 9224371956933029675162) (lf 3547567) (lf 1117010363385823308)) (node (node (lf 221199) (lf 120952453791804) (lf 221199) (lf 221199)) (lf 16040943819) (lf 3359103) (lf 81370236518420)) (node (lf 16308953267) (lf 66528306077753) (lf 7600842270470639566876) (lf 81366679191560)) (node (lf 12027664488512300269574) (lf 8658034801) (lf 9150566940944269787182) (lf 97862440861708))) (node (node (node (lf 1220629) (lf 7248478250) (lf 1220629) (lf 1220629)) (lf 123709890977949) (lf 3277145) (lf 9298276023513268551766)) (node (lf 270365) (lf 16040911055) (lf 783705505100316688) (lf 860288695843356722)) (node (lf 135801968418983) (lf 8389615675) (lf 7600923335263932383260) (lf 97861232902152)) (node (lf 1495254456089550922) (lf 3187075) (lf 9298276005921082507318) (lf 7248478220)))) (node (node (node (node (lf 9799024774) (lf 8117369114535909539860) (lf 9799024774) (lf 9799024774)) (lf 14430134419) (lf 3391773) (lf 927847081589702720)) (node (node (lf 10330428900450144256008) (lf 1098976173398622258) (lf 10330428900450144256008) (lf 10330428900450144256008)) (lf 15101304993) (lf 3211625) (lf 7248535560)) (node (lf 127005875298439) (lf 68727597867123) (lf 864770298393133072) (lf 122609103372362)) (node (lf 136352328261814) (lf 1153060609606975708) (lf 8855446047466539712540) (lf 6979813384))) (node (node (node (lf 111061010333835) (lf 1098959680723976212) (lf 111061010333835) (lf 111061010333835)) (lf 66526963769431) (lf 3359031) (lf 9298140903429819285568)) (node (node (lf 51131384569877) (lf 8117513249515194957880) (lf 51131384569877) (lf 51131384569877)) (lf 16577781927) (lf 3277173) (lf 14966161420)) (node (lf 1071961176664227982) (lf 7986896951) (lf 9150548910053085855760) (lf 134148204101727)) (node (lf 1581247) (lf 2056431) (lf 1008901980485681198) (lf 134148204068872))) (node (node (node (lf 1187857) (lf 828753594928267302) (lf 1187857) (lf 1187857)) (lf 53332555817037) (lf 3293511) (lf 1080987063388209228)) (node (node (lf 1319063) (lf 120953259130940) (lf 1319063) (lf 1319063)) (lf 62129722712141) (lf 105558217064483) (lf 122605479460884)) (node (lf 1515699) (lf 113643749955258445950812216) (lf 9297942725255005323292) (lf 81371108376584)) (node (lf 50033081294923) (lf 8657969217) (lf 9298167915131978907694) (lf 101160975794188))) (node (node (node (lf 1220755) (lf 9002839868166017318962) (lf 1220755) (lf 1220755)) (lf 15101304989) (lf 3490139) (lf 9150666047623862812768)) (node (lf 532513) (lf 13577380161132323242088) (lf 8264925050528321617936) (lf 945860937456959544)) (node (lf 9076653869361651826838) (lf 16980599003) (lf 9150449837458353291292) (lf 990889780730806280)) (node (lf 16040714443) (lf 3178765) (lf 8855301948771138011194) (lf 134148204068876)))) (node (node (node (node (lf 1105927) (lf 828743699323617300) (lf 1105927) (lf 1105927)) (lf 1728661) (lf 3408159) (lf 1080969471202000960)) (node (node (lf 6107144219) (lf 101159767867448) (lf 6107144219) (lf 6107144219)) (lf 106994141370981130044981282) (lf 3342701) (lf 14965620748)) (node (lf 126456052375686) (lf 1675407238955417700) (lf 8265006115321614434320) (lf 122609640243282)) (node (lf 137451705688242) (lf 1056887) (lf 9298239962830412316700) (lf 7248330760))) (node (node (node (lf 9887797105876965343236) (lf 945837292856688660) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 1549304248956297302) (lf 3178813) (lf 9150666030031676768320)) (node (node (lf 87971467575444) (lf 1098979471933505592) (lf 87971467575444) (lf 87971467575444)) (lf 7584161893) (lf 3449251) (lf 801722103908155412)) (node (lf 1581201) (lf 16712130775) (lf 8855446040869469945872) (lf 2818670600)) (node (lf 1581121) (lf 2023647) (lf 8855364992568851546158) (lf 828743699054886924))) (node (node (node (lf 1224996691971768328) (lf 1098969576328986662) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 51133398229021) (lf 3490127) (lf 1135039055815114828)) (node (node (lf 1269911) (lf 990902975675990090) (lf 1269911) (lf 1269911)) (lf 1957999) (lf 7084252365015470014480) (lf 860285396503117862)) (node (lf 1515669) (lf 140754200477940) (lf 7084387479601361141788) (lf 91266713174024)) (node (lf 128657491869899) (lf 17249050849) (lf 837769591349788726) (lf 1098979471933243404))) (node (node (node (lf 5838921751) (lf 990889780730970162) (lf 5838921751) (lf 5838921751)) (lf 778331) (lf 3408225) (lf 14965374984)) (node (lf 6510092321) (lf 1657395039200723048) (lf 7084369458605781860368) (lf 105015709335608)) (node (lf 4362543159) (lf 16846250203) (lf 981870486714155036) (lf 101159096745992)) (node (lf 1974479) (lf 3408145) (lf 963872580610654266) (lf 81367887331348)))) (node (node (node (node (lf 11208417415) (lf 8117396136133673811988) (lf 11208417415) (lf 11208417415)) (lf 134155184259220) (lf 3162411) (lf 9150512907644345892928)) (node (node (lf 12550643867) (lf 101162049568824) (lf 12550643867) (lf 12550643867)) (lf 16242262246) (lf 3441009) (lf 14965850124)) (node (lf 7046897673) (lf 16980582645) (lf 1008885487811264528) (lf 14966161496)) (node (lf 68723839311931) (lf 909375) (lf 8855256906177794457646) (lf 115455969345544))) (node (node (node (lf 3154255887) (lf 81371108933652) (lf 3154255887) (lf 3154255887)) (lf 121510733439179) (lf 3440961) (lf 1117005965339246668)) (node (node (lf 120956816408724) (lf 101162318364728) (lf 120956816408724) (lf 120956816408724)) (lf 1925227) (lf 3391869) (lf 81370236370964)) (node (lf 1466419) (lf 16577781975) (lf 9298239956233342550032) (lf 5905678344)) (node (lf 1153027620231119008) (lf 8658067577) (lf 8855401021365870575662) (lf 1098959680723648524))) (node (node (node (lf 5570453523) (lf 101162049536042) (lf 5570453523) (lf 5570453523)) (lf 68725987057693) (lf 3293523) (lf 9150593980134220103758)) (node (node (lf 1237135) (lf 7248609368) (lf 1237135) (lf 1237135)) (lf 16175194347) (lf 8855139796094808195088) (lf 1098983323579875366)) (node (lf 93696104730989123407855654) (lf 140754200477880) (lf 8855274910680699322396) (lf 5905924104)) (node (lf 59929625469003) (lf 17249018049) (lf 1080963973643862070) (lf 111057654333452))) (node (node (node (lf 14429642887) (lf 909824988243640370) (lf 14429642887) (lf 14429642887)) (lf 1827035) (lf 3514795) (lf 122607894986760)) (node (lf 1008911880453062800) (lf 7852679251) (lf 9150404794865009737744) (lf 122609640030268)) (node (lf 532537) (lf 68727329366109) (lf 1134992876326453276) (lf 990893079265738760)) (node (lf 131956429406352) (lf 3522833) (lf 1135009369000869946) (lf 990873288056324116))))))
set_option maxRecDepth 524288 in
private def p13207 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10f2183c309060d0e261b38388928f010c4a3496d87d60a5a4b5c3d3063e0d6a4b4c3dd06b523d613783dd11e924a649481bc92cf0f0c128828a92cb03d414642e184c20684170496388f211ec25a849906a60e741774667846a08c4333407980f2003c0a2816c92c30b6417a417d82fa2582472c17d00e60cb40b148bf92c622fc1a488e492c70d141a588c28f7302bc05887b891df0aec477493981e224e21a7c32b069d2586039890892bf08d4473458d84b60974127858c92af082c113493580e202da25bc4b7011d24261e480f1046a24e203bc07712ad0da61b48934882303a41fe84111211246604f8918810b03d413a805507ea0fec1f6847b010a0a324aec20b0455256e4ad859104c219424adc25f04b615f24acc0810459255e198816085c302541b382e1016925562018422800f001c211446b88d611da4a9c0ed12a3009402a41938082014a04ec0950325026e04d809d001d064e0d08192929f0bf447c494d814202f2224c44903d91156235845492970f841484093851a12dc049449785aa0fce1f984969293073c4a3c2dd03d90c1e18383bc928b110c4a1c47d051925061368390927f03f4209c3d7082524f601f8052927711ec24c83fb08ea109401f82db120a11fc08e805483270d9c0c94939851a12dc04848ed91da0a3249bc42507e9246e1b481cf0479131616c891a837700fc0dd892900a50b861c482e1098924d604c823c9213242405a493380ea0242498c2d903d924be04b8259125b0d9411e42f9814e0dec12442f385f20e64179492b87120e6c17a492987fa110a48dc04103d9241e1fd80549203126417b44a7888a129a203c40f080d23ee2ee828c91eb03ec14848ef85b20bda474c28b0bbb11f4252412985ba04a2265c05507fe0bda264c3650475131e47e84c191da015225fc00708310e8647788fc8197032c1d044bd80a60bd41ffc3ff094d12ce1b2846e895f010402a44a382f623ea24dc2330935128615288f4834f069c480441384fa104a23fc1ad123511ce0c285dc88df09dc48340c187a603020dec1a70379049608181248247040c091444781e623a2145c275051507160e081c4839707040e541638356058a094c1ad0251057e0d5815e828304140a041b9834e06e2103c1c3040d071e0e081c6839307040e442038386080a102c1c3040908f613b823c83db09ec0f64445888e11121ffc44707fd032e23f80ca882311fc208445188fe114222bc47f08ad10ee23f846e87fb11fc1fe43f388760fca216c43b0859001e239800687e311cc1f8445f88e6117a24cc4a30941122e26084be88d7130423544878992121a1f6c4c907d911a6264846888a713242294435899210d2217c4c9085d122624c84ae88cf12642334439893210e2238c4b308e1120e25e848287cb12f41f24459897a11621d0c4cb0741121e26383a0852f121c14b4485890a0a5a241c483052d106e24582968833122414b40cb8836032a20ac41901950fb620a80ca800f0fb400343e587ca001a0c9c1a9032508ee13b823a844b09e4112420983860822143c275050d0a2613a8288837f06bc0df48fd81ea243a185c3d111f90196185806491f303ec47c436183820d821bcc1b106f104be0da812e83e70a0c0f9416b836605aa0b7c1b302dd05c60d98170832f06c40cb419583620652116c281045908ae140822a82d306cc0b4416d836605b2113c281044d08a61408228852309f4148424b84fe092a123c27f048d092613f824889730a0425c44b788f2102625b8408886312dc218441d884a1072024c403096101160248045001d104e13682908167025405942e1888e104a146c27505190b7e17082df053d1d3623c84b5896e12d23a0c9290e8202bc05887328e831d34055874092531d2c39e80ad0f19249e1ea838c924b0a0419f822c9247009429c4199836206622eec17f02f21772490c0a503350ab615782ad0779247e30c857d033a17f248ec2c3020612420dfc3d9037d246e01f8128833706c40cd491983620dc40cd491785d20b9414f4915820600a409249139226023404487b692271f3c04387b887df107c1f7464b8c96195c128864e880711cc2014911835e0f8407e81be921f09d41e6828a92071004214c4bd08510196032821082c306ac0b048fd834e23f247fc1a7079a23fc481843d084b1324212440f8982103a47dc32d11f51126224845286db0db41b5829e921b0b240eb8373053d242e0d781be9213031c0294907812e08f2482c2db05ed240e16d81090251240613a80f711fa0a2c221847d88fe11f247fc1ab02ea23f607b81bc91f706ac08482db025203240b148f984fa09bc14840c1863e0e3a05fc0bf019a0302248c29709220b5247bc17f02f2176a1b0c2ab0036072a1aec361074a0d72230c4610992101247ac37f03ca0b52248c491097a120a249c4b3092523ce1c0831691e30e0444d482f80ba01aa25cc341010208aa20bc0cb08d6130420b449b80ea0cac0488353081b103423f84b8891f20bc0ac881686f30de40cb445d885212f4254439585060bac0f9439387260e8c1ca444f88e6113a224c4c909350f9e1f38448883f12f420f43eb87d611721f4c3e9091d112e1f4844a91df015c476c47b07f7128c1fd48eb80f601fc007407980fa01e400748e9807e01520ddc1a70375239e32882310c8d) (ReplayFast.packedGroup 6 0x1b3a32ac7310ca91cd60c2817f0c311cc611a864e8bf7185c2fd819d0af51cb616381d6848f035c1234729833a17e2393c2310c211c0638086328e4b0f3447482f4894f129c38447238e86046c39a471d8e3a1eb408d87568e3b047c08c88548dff213c08e889e894f129c37f471385fe0c043b545d985fe0c5a24bc3cd0bb100de1618029092e00da36fc0ef0dbd175e1e685d68dbf03c436f4709879e06f2380c2330c45057e196815e8dff0f3c17a46fd928a0c2a303c089102d1576303819f03461572303c607033a164a11dc365012e096411d460d8c1a067c0d185608c1b16640ce860c8ddf114c4a346ed84b60a2a28fc4d50a3907be16381ef03ad0e2e134838a881b098428f434f80ea10341a746eb80e202fa26ac4d509ae068428146d98db2186a26ac19f03461352370c0ef01ce135a1c3c48b070d1a561d786e105bd08be1e4832b045e1a5236dc1430db606622e0c2310b8116f611a82330b791ba601486e7858612fa372c0cf02dd1b5618086d48bdb050c25d456b8ad617b40d086348ab3067c2ac4601833a1802360c6c1046a08cc33046e38c7215b40d085ee8dc30c7449346df81ce15aa36ec26104b2192236dc0d702d91b6612c8612886710cc0d2407d82da05ac03e81148c8708541134483820a120a1a8c74d06a10b9e1738642872f051c0b6435591d608b21a8c355072e0d42106c20d044d026604c84550d35101e203808e82e302040b846d7874e0ed41ab435983160d62369c0cd048d1186230809081a70f24069422586560892069c0f101a51b3e1e6828c850f0f3414340d391ca08d4069440d881a0242365c385070222f2364c7ad0f36078c3a146c5810205ba360c66f0462199235cc01f022d06e61e580ef03711ad61e480f1046a0a32184c233126506e6472830903711ace1a388e08d5309bc0ff46958d2a0a321f2c3e500d50506180805b0281002e005814c8907070c241409381e2024a01cc0290071128615284a088070a9420141bb81e606ea34dc0431291026604c891a8d3303cc49e469780ce02f211fc23f03b91a361a089588c870b8c14f41a787a2069a07ec0fd129519061e983568b0b093c47e458381f2242a256c32306b90a0613e828104fe15d42c1824f0b09124e22c8206886f088c4ba43a192da081a05ec0bd062a086c349439181ea0e820dac103054206d205ec3b107520e4418a80bd0d521abc1c2869a817b124c18a83b104fa035406e827f0d52066c34b80bd0d3610dc0c881530d31124e18a86928907017c182841a862b124c36484930dae126c1d883a9076e12b43698357068a0c54365838b03ca0dfc32c43158da60d1435a82c302061b3c15082130d8a070c17f848309520c52256c219092612b410a86c4895b1b5c24986cb03ca035406e80b904fa0a0413f86c10446190432182530ae9124e24986d6859b0b3415e44a186fe0c42249c49b07520edc10e821b06ae124c394872303ca1ae40ab86b289270edc10e83a906ae0ec410d838b0936124c37186e103ca0dfc1a2865889270ec41d4821d04360e2c10b849b0586040c15083b101aa03740a98157126a066c35986d903860bfc18a84a9095a120c24984a10d191b6613e827f0dfe1c4c3748381032210da36bc6d104361c9c37283b1075209f406a80dd04fe056c398838b02a6066c38080bd0dd606441c184368dab017c0a046cf85521b0235cc27d0502239a359c6b3068e0d1437a46b38e460d2c37e46ad880a0242346c2a90e1100e6058803886f7242c1bd449b89361c7410e86cf01121a3224dc49b0d5a1cb40f287250d661a3232ec2350cb91ace10d86cf01121c7234ac74d06a5126e34a827d0502126c38e4695875209f414083b70e3a0d5c473449b846608d4321429d830a126a108c28104fe0a0c0ec81d7001a0a74108438f87620ea4192838e8093012418b460380e202ea2eec0eb0bb3175c14545518aa206f22ebc5dd05ed1546480844086f705b423940a786f6029c0cd452f92060502295c52b0a5d036e15180da89630c4416982bc8807106405584b1080620ba25ec371071912ee05281948007000c0a0444f888a12ea21bc6030c0e094c2b1442d8912125220dc141085a106a219c429086d10062a985db033a175a1f2c3e50801106617f88f287730b4c25e43ab85861282153c04311fd08862278418836b0b0c24141b18362257c32141b1844208cc47340d3928610ca00bc0d303620eac0d983b9036a06bc08881130766005c005829b054e0d7c0a684730dce1bb433e86f10d2a1bbc2a883050bb11a5610b80890d7117660e5844d07d6022435c821712e61bba2abc2070aab0fac22645518dda088c377452b846608d4295452f8a5e08c429c43b3875606cc1dc81af031e0c8c1ab41758552071206dc3450629034e2ec86b30d2a0ecc0d883ab01a6036c36e86db016e1b54055855102ea1b640ac814f0dbe0e3436b83810322158a2a8c6db0dba0ecc0d883ab035e155c0c886d702aa1b7c1c683810ae105d60ba86db076606c41d581b30aa206440cf86d70aaa05541c645d9876606c41d581b3035e056c0ab81530dbe1b6436b86db0dba0e3436a8381032217640ba85f292f700a401c491583220b0c48a4979855200640e5497787560ee41af4975860a25ce02f820692e30c0418a496f83520d9c2434309885e)) (q (ReplayFast.packedGroup 6 0x180c05c42598c26094430d40b9817209f413f82810ca6192412c8578850308442bf82510aed0846129825f0c9902e6141827f0172075c10840b987760ec405c82ca8423084435781e10e1d08460f281df0d4102e610880b90502079434f86b10d460a9424d80010d4d0a0612686af062a019c10f40b9849a035406e821d0172105c38f86d10e2e1abc3868223015a0a0220bc1e50d4e1a4c0448676880f025c13b8041082e116a0ccc18703321b6c0b683a3080d107e118865c80070c04152838105860c5c254841f0852000a0ddc3c50375120616d8238816b03a413080b4882300d4208444584b6243a185c481088a0c2a025c04b001d08f604b80eb0479088607a84c6839308840e441ed84aa0b640f6442d84ca0a44067895c8473096c11c43ab875610b425043db86460f6a22dc25508b50e2e1b7838a8ad7012c01041b982ee06e21ccc7ab0112210a079c69901e60fd41fd8425088211fc1cc81bc884f0b6c1f0c03f08fe0f84213455f81f225322a8c2bb05ed132e02085dc892703bc0bf84928983060415d849287c30ff44a942cd82fe1b820e7c1cf059905ae1f088f882d305ac0b484bf874a101e067890a871303b4012808e8167039c20380b283330eb41d28389033112f616c84928967097c0d344b18e261dd418287a089270f3c2a8448d888e24dc23f448587be160a23bc0ef0e1108ae1da822a88df03d426041ed88ae10ec0e781ed125902ce0d080b288d7124c2544387870e11da230c0ed004a240a22dc1cf0965115619c8968813f027c0ca444b875a0e321d0c3c707410ee61fd847b05150e8602082d90576132a1cac075046224e21c4c0cd12150c4607c81be860f0f1c15d829c859b24c422a846e816b00d405a42bf83420e22120c035072108fe026839484730b4c3924225830a1662052c0a5005d081637182050abe068c3054205833a15aa0f8c6b311bd072e1ef8900824b0f6425e40038322000c09241c3846601d4230822482e30d040b840bb805607c40ec40278482136a002c0bb004e07940028811101e203415081c31016000410c88148387009c0f28213101d001605d81e5043a086c449889111120a9400082171109000611182a903820d1417f823f000a00040e5844d07ce112c244848d090a0b3418840bb804e0794404821b10ed009e01383070ecd009e05d80150386084c1028239004e220c044876a804f0aa415281c1004e017417f823f0eda216400c81030dcd08fe17f82a9054a088c1a2820708b611641f484a9096108e644580890ee108160e18219111e02243ba41db83b61dba0e1c1e5040a1dba05dc1e5047202ec10981da817708e4104823901760afc00a81e50386017411f83a10032222c44482a105520864447885905fe040c01484be874321d411fc0890473079405d876f0426086415f876b0eea1db40e1805d054a0bfc3ad876702061dc411182a9074102ee0f280bb04721dbc109876a847302ec102821304130224441420583ca076e04488888177078c0f2805d017621f40ee81db047207ac3b788771112071600c8223040902ee02e81e3043202ec3ba876d0ed21dc43b382ff03b60aa411181eb038a081a05dc21900ba078c0f28307003208fc17f820910f6222c0ee81db055208e40f581c90aaa02ea104c05d04460824103855512f10c1e0448874847f0064440888f03ba076c111823903d608164738204838b071422d4209912221fc43c823f03b6077400c888703d608e402e822311ce08220e2c44b038902d604a81a10169030e183814c80af0f041dc405180a2030c02b423d851611ac11e491b823204741a94903821200fc16d847f126e0152362c1870d8924060c5833906bd23fe0bf863691e7026c05b4719834217a2344c2c305a9099e34480bd01121c6205dc2ff0411028605080fb04ce02ea227c337044d0c6e18d829e84930dcc14f81d104910d36227834c849704cc2da41d5841608344ab8229075a0cfc06b88eb053e075412548e981b2092a1b9c37306ee0a7a473c555038d1cc6473820287b70f6c398420385fe09dc13c820284c709dc13a837f04c51bf61f586fc91cf116423148e58aaa1bf242ac467089905d613d827902e91bf613b827900ba081237ac019038d1bc60d9833907790a760768025053901b603680448253010c09443358dea1bc407240f787a203dc37e4333866a0ccc14f482f87be06342c145dd81e617723abc0f300820f3c16c84ca8e9b0cac11983528e630cdc1ab46e181e600942eec92900a9089603a82330449165e1e6896483a7074c0f9453585b20104265430b83060c2a299c337045914c61ee829089b70b240eb41b786de136c29a81b7063f0c7c1d183ad06b506de1b781b70a2a136c0c685348a5309c41c944db86de06dc28a813906de06dc28a84ed0a660b6c49f853106de0c941c9824d04e2136c15d85968a4f0c941c9437186420e4a0dbc371036e04f21b8c36f09da0dc429a8507875a13e618f864086e306041e5836f06e2141c0d4836303f607dc298852704ea0c2c16e843d090e0cac19685290d1a13e22cbc3cd0bb90bbe0e782d907820b4c12a836505de129421d8457047a07b606381ec8ad7067c2cb455d8aba15aa20cc2a50831100e00a8402872f03b4370433b867a0e5a106c33b04191b161a086c48837041420d45d78bae) (q (ReplayFast.packedGroup 6 0x11fc02a81070532046408e80810cb9014e01f805307f611ec35a41498bf61abc1a184cf0bd213440d185ff08520d4418686870e6a1ad40a4847908ea0a9425a846907260d4c1268329064e1244160836904d2184a1a8c34308521abc1a1873506a1068e0d185590ac9068e0d18718884310844378775023e2252210c77502ae2054044888e834b24540c884210872069206cc0d9043a14a21a8c6b5046a0d42280c0ef0379112e1d2844a87e725ec1f9868881c70b6416d85b88107038c04144e388f6032448340498602016c02444dd87820b4c4b04449879a23ec2ee404385b62414021844883670c8c39a41af835e06cc239442d81e203bc30a438b864a0e2a148c265041610b414883ad0da512ee25d855e8373140428e81b90a81126e444886511ba000c46d40ad815a1ee432340ad90521f6405688c6880f084c11343af866e19021d3c739000a1dca12cc259074e0ebc1c64243848600b2158c0ef01da145a146c3c3051909661c682b10d41084612c825b04210fbe4ad83ef0cb1097e12f825d0a49043e26e84d904b6138a03cc10f00f1095631482550c29084612c824f0c5d02f610880bd0af2164c12a858884e709cc10f43ef92b6166412e8672869f009426a426b84d61baa108c21109350cfe19f822685c70a1417141c9838207220f8c0e9080d065e119834e81bf05cc0f840d781ae037c0cb414b867a02c405787b6803f052c00f4123805225ec1f78122867b205c44e80ad0f9503ee07d88f2847b0f3411e407d85360cf403e450d82fe16a2120c25d0481126e36e849a84df09bc05f44d58a3e1354286819d09c5157e36c85648977157c25d85708abf095c130862e897709542b4449b8ca6095c33540b7893616f42e0406d80da02da1cdc39b0e4903e607c88f2866709ac2af427187ba0cca06cc271017d02de06c80d1016d077605384bb03b9142e2fe80350a82068428542e385c60f0c1e686748097011c0254603831a04f22fec5fd0afa068432c4197805e23aa0cac197032a0e8c066829087430aec179437586ea065448b83a082930aec301401f8292007a028c03500a1015e16c80568d5f185439485788cdb096c127862f030619b2353c17f030a187a351c34906961fba350c36d07191a7e058857e8d331b2c461838311751a5e3d7811b0eb11a4e28485168abb0c94493855d05630eb415846878c3208d430a431592420c540cb467f9242065c0a4819b001e035c06c80208c1b09b4293455d86da249a0ebc17f03ad03860c280e084a7157411a80e18c1a094a00ec0e100390136175804d025d13262648723023e04643e1466382f2178225fc227097e08a2264c7d30e7604743e043a181b204ba18cc02501da0e82189c6730466198a149c31905260c4a174c2e90fad09461288967044211d40638469099119ee25c822704520abc35c46778d1a0444089807f1249197611786108bdb081432e82bb04a7094c2f881a10c75099e2f6826703290cd61908607066917fe2ff861b033a15fa32ec20505761832284c53b033e1422326c0a5001d026630f85a90c5a02642f84601834618022a3c2db05b2151a25bc0f1096e243a129c60d0add018e06b825280c3018403145e782f2179a164c4af07fe2582163c2c705910ef607183bc8c9309bc375435787ba0d5a323c7e3015620ea305c18511fd181e1d683a306ad155e2bd82bb0af910a648f82bb0bf5094e06780b6847b094c11e421184ba08421bac3750aad0b8e1e3842883330b8c0cc40e1820e0382301c3c712c517761e388ee8533169c08485da83af061428d411583ae076414c8009022916360bf81850c65160e1e4863a80c7018c06a45578296065a2aac1e3115111760a4819485bf0b7c263438787860e1c145402d805a076200ec01d022903de0bf80f681c3005c07043bb8e4e1852107c45d12e101ee03d820e86830cfc1584171830a05fc2b74081868202040b7814f02e1020e19b80828117022c046874686370eec18d44c785960a7a107c20f0451126e2de85cc86a70f1c1a9442987920efc338433386660d5a20bc7e5068e1fa2061c3df01850ef60708116871f0e3c3a7808b0f4d07c645f81f08777244c399808b0e7d0ede3ea87cd03be1f4218dc9130e750ba63e783450fa50b9617482e506361b5a164c2c901b90ec610c835c86f70dec1bbc08d06ed0ea61d483b111a60d2446443b1868e0d2c4664049809201aa1d4c8a3113e0d1444d431f863e0cd21c7c08d010e20fa1bdc74b01161e2a1bbc08710510d6e3bb860711350d663af80870ff90cd619083d307190c560a4800e861707cc0ff42ad805a0352141c2831036084c40f42838436085c457428190aa08da13fc301075509f6111805d05fe155c18a42678146003a0e8c30b0d6906660e8837711d207ca072c1430331007e48b8045025d007600f801d01a9030e19c8358817302e406140e381721bc2070c0b90559037605c83bc81ab02e407240bd8b1a0a02000c3450546088c0008646817309f405e80dd01c6038406a83350172099c10d82830d7902f613f8087017909fe1c7827d01c20ea406a83b706b61a1c1bd8153011619ea13ec1590d2e02e413383b1075209f406a80dd04fe02dc1c68272871f02e410c826686c3088c18a855512e90c56111836085070224045867e8173093406a80dd071e) (ReplayFast.packedGroup 6 0x11842a241c5826e1362087c1310a89031645a88b103ca1f3a049c10f04be103429d408581ea0f240128235030a175c4848093073e03240628084836b0f5c4a040cb8e0208c411a862480bf017c06541af80be25ba0c8c05f082905f602f83ec82eb017c2434159842209520a8c291074a0e8c057405f82fa056410a805f0cf21a0434188e502e9017e02f815101121c120a8c1af0112113437e871080bf056436386c300be1adc04681510d75017e13d827700be071435f417d843a05620bac175035e1a2a0acc19102b21a9434e817d0d5506be13d82790de905f613c827502f906460c8872b0d1e047c00186f88323056413c8275038e06440d78345046e118c23283e708e205d40e781b4835f1a2c10b81ae839f0794131419184f609e40e7844d03b6064438541db84f209d41a28175046e1cc438141cf84f209d41f58467040608dc1a28714838f1c6c342811f00061bca0dac2130e0d06be38d80890d9906460e380190d1505f61a2828102e9056639786910e420224046817d0df5055e0c28662829f0f4c28380da82830e741a9406187820b8200ac01500c1007600a801c81cf005416340dd802a0ef205cc0150171036e00a80dc81ab005406a40af92ba082c1234079855e01e2035c0f101ce15e202ec00302b9012612b81ce802f0d1c01c4015802e0ecc4bb81af0dee047433e4003836a0174057806b054a005402483810112076c00187c480d702bc02481b5002a017404487e700d6219a057c15901b602bc024805d036a21a410387e881b706d40448014815f06d400a815901122382024c159009206d400a8089119901260da8015009202244654049836a005404482a5015e017418081b5002a004c02d8105009223140e080190dd22182057c1b5002a02243ec4049918a0aa4464401580ba06d40ac80150f621e44024876103220504215845f04261e7c3d384370f2d012600a879102b21ec40da87ab015e0e0c3c881590f6201740da82090ec1005602e81b502b2055c0a78793054a036c3c6837f0e7a1d0400a804881b7053c3c582130f1201740ac879306021e3c06d84a908b210dc3c3414f80ba06d40a78381054a000c0ed87368413064411641db802a02ac024414f82b206d402e8745040e1d8a02ec14f036a0174149877280bb0a540ed814f02b210840da821304121dac258876d0ece017420c822308d508260ed8213029e0a540da8209029e056421081b50112100c3e341db83b60a560da814f0eca022443841db829e076c1d381b50112053c44680050f8d076e0a781b503b6053c0ac8421072606d40ab8383015e02fc2bf429381122232116c4330281035e06b822d124a0eb416f421f8b02067c2ad420f825e04f2035c0ab002a016c18081910a5e01aa103c05b002a02ac48a895500d506d60be815902ae053c409882d036a211a089c127022506d64018191036a1ef44168039040e210c1c980bf07061a7a103c2a3040d06d641688131006064401c82a3036a081e1098837107e1b541a2820e836b20b4409880303221ef401c8843072602fc1c180b103c2158c0ce883482fb055c0da8159007205f40a787b500061eca0dac207020a06d40ac8157007205f41c082a500060c5c25484ab091211641f487fd0ff220040e08437068a0aa415e82970ff60b3c10980bf07261a7c3ff4207836a05640ab803902fa053c0028381054a20240e08811055224743f941b582b2055c01c817d07020a940a7829506021ed400282d5092a1224149880d068a20420bec1570fee056401c814f100e20ac18082a502fa12a44b88345105105f641381c1055206d2069c6b508f212d411a83c901a60cb448d817c83bf0f1c2a841dd8532081c3e481df055a1f843f587dd0fca10dc22c84a903ba1fbc10f82b10941081e103830504321fbc1c087da840f1f7415687e1060a086c10c87bb0fde1f9402e82a505fe088c103845909521762182c2ad060a077610e81dc860b054c10f42b18692055c3e942ad842e07720efc301060a1fbc10a87e083a70ab40e981df03c61faa156c1d303c60a6610d81dd8e861eec04487e483a71f7c0f288d7043620cc3cd808911a9011e02381d28147028c22e41a381e20ac2054c0a90a1506761bc81dc8307138c484414b82960cf43e880ab103d05960b283cf078a195a0b2c6170782186a01cc751109621243df803902c903ae05883f280730a84008817301d6123c4028191122a0b0c21183f110620aa42418839042621140f2803882cb21040468824829306142f34129913621ac427889906c2225a090c699114622741bf88a081d705640a78420810f22c441d80870f4502062d8863d0bbe0424090841d025101860308165055a003a03ec14700f9014e0d185ff064a03ac029819d034617fc1c9824d0102247c0a485050bd2060c1e580eb01ce00940de844308fa0ff414c85fb026a111c2d14299863223f42fa81f50bf1052609d8133010210a42fd891f0bd2060c1e580eb01ce168c0de843f087a10c425a842509461d34200868d0bed03ae2b281a30bfe0524075860d0af105262b281a30bfe0c841b8844b063e09341ab8173034e1aba075c1d1123d014e0d185ff0102247c30680528103068c19a85fe80a7159435781490276143c1e480eb026a169c01f81f70c1e0b7402980b1051611d423d842507f6)))) (q (q (ReplayFast.packedGroup 6 0xd141bf80ad0cb1022e001821b03bd002e00581108103009403dc1830d690166039832f02ea0c0c0b0404f809e000c44f404f8f1e0ddc468817310c6056c46987db04360ea40a988cf04fe21ca01bc2dd0919008e01a819280430e6c1c34005800a000c09b8023006e013c04581f903fa04ec01081b10d82010c065813703fa037c09980e301de129c11c858c809f0cd402780590046022c0fc81fd02761b0406c81370dbe032c0bf84a70266038a02cc0230116001400188be804700140568023009f04dc010c0050d1a063c23981f903fa01640998677041a01ec01080a3029a057410b821b00e204a41c981c2804707f4045813b006e1b0401182d3008604dc06580d90dbe05fc23b844308fa013c11a8231121e09742c3404f83fa022c09d80370d82008c09b80cb02fe11dc220849903f2013c11982bb0212196a027c1fd011604ec36082d3008604dc06584770886115c002839303f207f432f808b04d219a434d8133016d010e3338312806f00140564023800a07f40458023015a06c2011c00500460e4c225840680471a340458005009e04dc47b80810086063c08b88c110be0a943c080230112043c10d8121006d010e09b808b000a181c021808c81030014056813301020474346813711ee022c00281fd027619540c782bb0cee213c32c8381039d0206346813711ee07f4045800503f204ec04082bb015a194431f86870bc20a9c2d940ad80060d72046c1fd0276185c32781a70462093432280c1089e082c3254043800a04dc04581f90086023424982d905b604cc2d6408d83fa10b40fc83bb0c2a183c1d7844f05b2186c24b820b02b1010e002835d026e07e40fe82d3022e07940f1808d015a0f3409983350b56010c31040ad866a18d2046c17303f207f40d3849305b20b6c125408b8006001c04588df023e1e9a045c137000a000c003835d0e6a022c09b8005000604cc003835d03f207f409d808d03ca078c305858d0d4e0a1c23a86ef0a19023608b811f0e7d022e0018185000d00161928003026604dc0fe80830dbe08740fc813b0646085410c808d02aa02ec00380ad0c1616341c7808b0a8e08e40ef8005063502ee0aa808d026e07f436f830d027602ec36080cb038e06041f781c504a606741cc831b02fe155205dc4b90c8619ec23983ad0cfe06ba041c21d043202fa006c027048607640f780bb01aa002400680828413086c1c940a3862a029c05184db0c99070e0708253000d023605f802900d6052c04680ac835f094c094408b81160d620cbc53b046a1502084c2d9078e0bda04ec0950352061401283bf01d20cac03a823306120a740e181970212101415a82b9061e00f40208435035e0724162809c840f00fc4a841a580e603da04cc1a7013100160d2800484070db41ec838c80bf02541b3805e83bf0dec1ad41dd84c210420edc3b900a1058e08f811d02c50186074803500c106060c082bb098206f41ce834c814301c4050418986720c8c0c48968839f047408f885281bf22fc06f8006810b0aec042407f800612b2010c07f0041071e1e781c681b71654270859111fa11d4234856106d2162a041c08301b5070607a8250828f050c133411783ba1fb2081c3c30dd9035e0b9810281730094265405383f604e417e82fb095a1cd400381b1041a01ec34681f7026a19dc1a080d7121a19fc05c805302ba086408b4053842e01c4029812880c30b4c03041038e6a115447b40eb816201aa02dc05b07c90316475804b045607ca014c0bf0e8201aa00cc14700b9001e3be88b5114a070400c87cf10ba226c0628011020600a40ad8155021e21b448a805b000d031645b87cf11e2073c06288b1116622dc151877d0022226c075885c839f22dc10d8213021e22b4201889a819f104c067892506da06d20a8c26502a1071e1e583c50ce907163c688cf023e22720bbc1d311c5053e044810f904620840a78213103a08640878038829f208c41082a10f6e1d2400887b7103e079440b814b070a0fcc3fa4117829602fc035410f8e922064186835d1036000419f82290d1a047403f81170fe104260be86ac81ef042423f839d02c502be1e883c30b0501ae03580f70af202bc0e88564815f04e42bd80f70af202bc26c806b0686155c04240f783f615ec05784d903b601aa057c06b027615ec1a180af03fa15e435a8479096a080c0ef40af80d6129423e86b503fa15e2035c57d039e0a1408780f7046215d4035833702e613e405781a7026e1592035c1cf040e15ec26c857d01ee08c42ba8337050a009403585730082088427c80ae80d700940e782070af615f407b82310aea0cdc142806b0d1a089c2a98201041611842bb854504a20bac0a7857e821f03dc0e28565040e15ec0e7810f0aa605dc23b844308fa0a1403583cd0afa08c42ba833712d60a2c057c24d017a02bc105833f06e503de0e280f70ac907160878553040e15ec09b84d90262071a087c209042207140e7828500d6081c2bd83cd0b2e24ec08742118aca082407bc0f7039d08260e782310d1a15d2103c139040e07dc2b942078276136402081cf0aca0f4416641cf8af207ec2be85790af6073c2b2817f03fa136401281f509b215ec1e784cb0ae5080e2be818505da155c1ce82d906a615cc11a81f50af1076e18c81f50ae5073e09b891109b2062c0988553038f) (q (ReplayFast.packedGroup 6 0x61407541d583ba1294261892a83a707b425241b580460ffc2ee417b865a05ec15d8352814b01cc0524199831a244203bc077005104ee0da863b021204540cc826b0ade04ec03080a70be106d613485268333042408a80a70be21864050856f00c218ec1b781b4832705e404540eb82f2064a01cc1990055005e0878039002e0d2441e40df87de037c13c83a903ca03aa086c02502510046008810c81b7004406d41c18022083a0ddc01104e906760088262833700441714197802217b20c4c0110d81060e008820482ef0044125413d802204f20bac01107c505c6008860882cb004430e4159802216da0a7c0110cc10536008858e827300442df4135802207fa094c01103f9047600881f8823700440ce4117802215b208ac0110c6d0416008863081ef00442f740f3802218aa070c0110ba1035e008818281ab00440ba40cf80220562065c0110299031600885de8183004433240bd8022181205cc0110b9502be008854a813300442cf40978022134a046c0110cdd022e00885e2811300442ca406b802216c2034c0110c710166008867080ab00442f240538022174a027c0110b8900de192805c805b0db4263402b80220352013c079053d0076346818e8023000c0298011003a009c00380690051009e035808d1175007600e811f0022074c0cb8055003a086c0448846803b0044364807f03ee07ec09c8059026a0d2c0eb84730b1a1a3420f850d023600dc065401183ee000c0088135022a04e4029807f03f6068c143801d0b1a02bc336828b08f60fec0eb81050d4d00760fd801100fe014c0ec802b09b600b40cd81390e5a04bc143801d049a1bac05e401d8052007404c8246803b001c0148089004a08d4087825f042e054c09440118272029c09a801100a601fc0fd801d04d607540eb817101c200d404587d88023014c01480a7027209ac00888a104ce00761ea838a802309ac0148135014e04e400e801104d2099c037401184d607ec03f80290a4e0754003825301160044027401d84d607ec03f8135014e04e400e8527000e025c12981e503890076013824305fa03fc00e40b384ba076a058c2190f5d025e00381070cee094405b80f30195022e0658251008606ec05b406b849a02341db81e1115500a63c1806b000e1de43c0802901160ec410982190ea61dec04b878480d71cec0358780812f19ec000408b8e7601ac087808b04260864003877b0f0a09f43bc408b8e7601ac014c73b0efe0794014406b84361dfc003821d042e1e143bd834505fe0eac3ae401180d6004203bc10f0112001a008c007002208740a7401180ee048400882a1023a213442880b103ca0fca03bc11d109d01be045806b800e01a610d814e80bf1b14098867680b31e6439f81e30f4d01560e9811702ee078446c404582760164037813b018201143088619060e015202cc0450c22030409d805900be1864183894f0c2d017e47a813a80b304ec06b806b0182025c307802501da12bc30d80c1012e183c02080450c2201d401280ed027613441fc83f507fa10242188453094a0e2418480690c3207ec0c4861702ca02e42ed82d9098a258415982b703560cc402c80770582017c20d409783ea04ea037c26d06e10116346804480ab07ec30b40458bb604ec0608151050223dc076807300de011402a85a701660fd4137861b0c26025c03540b3818204ec14080ed095e07d43074055807e0154052c3f907ea10c421280f6812f025c2ed81ab018211a40be892f0082073411f860e808b01cc06080ed0356019c0478405084a10bc07b80450b4d01be067813a808b03040768067011e1014234813b02a2184c30d807100de01ac25d8045012e02cc11d892f02fa17a410081cd00820294062860e82770a04060861501ea04ec30784af07f611ec35a861903821c9c06a86b507b618620e0c0c10c2a03d414682890c3609341b8413b8c2a03040fb8617010a186414080f502761b3c13d84790192102404881b382e612b209dc0c103ee185c042861905021c9c19b844f0402255c30981c109f2186a05cc0c10c2e0c6405c8619066a059205cc0b901820a0429a8616817312f405c813a81af06cc06b410580822542024c0410091015e020805681d3009410a402381d2008a02dc10500b50a1e34a855c85030094060410d821a04f213dc46f0b2d09e617486a3082d005e00b810e832f074c46f4005800a065a06dc00501b509de0028396841f00141074275800a180a0dcc0050371068e00281a284cf00141a74093800a024a131c005061502a600280a884bf00143494257800a14220ebc00503ad095600284d484a3001429541b7800a06da125c0050d51091e0028922827b001409e40ff800a03fa11bc0050a0508b600284ec845700142724227800a13d2111c00509cd085600284ee84230014274420d800a1442105c0050a7107fe002852c83fb001429b41f9800a14620f7c0050a45077e00284fa839f001427541c7800a13ca0e1c0050a8106c600284f6835f001426b419d800a137a0c9c00509fd060e002853c82eb001427e4159800a14fa0a6c00509e104ee0028520826f00142894133800a145a084c0050a35035600281fe8183001428740bb800a1472056c0050a29028e027811f011502361db81e50aa9022e3c8873d01161e340f2804f005208743c587930726) (ReplayFast.packedGroup 6 0x4f4006810b01f605d4007400d807a192400f8042800b00340bf8003005204f400286ff00ee054c1ba801d006500160018029027a001408581470022056c0a98015003a099a00ac0030f96216c450806f0752228c435827f03890046001813d000a042c0a38011025604b401481270026099c306801901fe00b400a8036800b041c0018007005200fc0ad8153043604841c9804104ce00940ca8004808300940dc403f800601da009c0030052043c00987cb10b6228403782c3029607140f28122807b084c1144033827a01341338032807704840214035837e112c3724033801a09540c18051032e1d5a00dc01b01e21204011c13d006a00cc01d80d7004606cc0c68006807704f400d80f1004a00ec19a81b30052062c01e403b803604f401a803301e20a14060818900ea00ec02480e502e200fc04480d9033623b4103403f807e06b4078809502fa0fd4103403b806a0a140c48033018201d400d802501e2024420583fb040d00d600d80f1007600d400683d102fe06f4221804107fa0cd410380cf0966046a01ac03b031a00d201ec20707f611ec05280550206031201dc01b006603c406b820707f210c41fa84250d1a035c02481a5011500d619b835f07be04f2019c033003603c40c2823501a61ad40e8800708f600341fd8207030e0352019c0f100360b6c15d82350bad00c6098801a80430614046401d843a082200dc13d009e006c0cc8335003a014c03485cf079a0184120854f090a05cc0c583950b42170c03983330b92093c01d84b6803b018400d813d105e008409e801b0332013c01280350a92007404080e5037616740bc80288043013c00d8025006a0b4c076813d0472111412d8241072208841ce8479004200cc01880c9007a10c418680c3105e13342a1817902c2016c25b403581da04f40cc80b9078600d408180af08f211ec242840907f605cc4a88395019204e4047803b8a66019c031401b809e006c070802501da00ec2e6860d0baa0f0403082d3059207d42dc403b80c2006c01d85d5009e0384012824101b2153201dc04f003603840768025027a018411c844504b6090416b80e308ea08842a684690076031c0f981cd125a0ccc2e3404f803604f40e38199042a03c402780610036071c09e8335044e066410a80cb05a6096c010830d01860174115404f8036071c09e83350332085407880cb00c201a41698239073a111412d802108f211ec18684310932030c179822b00e6058a00dc0610036009400d806d078e0aec0c2804f01d2183411382d300ae0bc424f84b500d61d340bd81cf0d1a08aa035c60d044e08cc0e781f502a20844177822c80af0b640fa8210809f03c435a823508f2175c25a81408037006c02b804f00d603c411a808508920842035c215063216d200dc057057601ac0f5879500c21eb416782d10e8607943d482130f3a19ec3aa810100360aac0e482ff016101ae02b82bb009e0d0c05b87a480af013c06580b901ea061403d404f8c1a013c0298227063207d42dd404f827a24440c3809b013e013c09e80fd00ae093416982f3094a11440f381cd0d91013e3068083019602bc04c829d035601cc09c81f502a2056402781f100d5027e09e860d0576032c02980af013206ac03980fd00d609940fa804f03e2056204dc16b0279020e1e383bf00a502062d281a10a9101fe34b811f0232215a036c025019501a6012822680c3015c2d7806b044602142d98025027a072c2cd805d82f206340144057827a06642d9806b04460c640fa85ac80a3180410f4049830a064a00fc00d033e063c1e280450a0210fc218813d06fa00a40248121049a069c1238051013e007c09f810702be00940eb4051804a095a024c0450052003418680ef02aa056c04f80bf049a069c123818101790116038817301b211cc031826f02ea04f4007816f076a01b40e0400f827a01c4031812b0022003c0b3808300b9003e085833b02da0514007809b005e039c14f4041801a05fc0d3824d0dd5008e1188134803b0f04169826103a9003603f80410046003402281330b1a00941838029003a188a022c041001a068c01182bb030a0214069822f03621a3409b4041801a068c0118109004a011409d862d0c660f340848585049e090423a893b044215bc23485a90076031c020861f03b6073449683690c7624642f8403581ea02ca011c00d022a041408e80f5030a0202006c0450c920034028860d097607d401180b5006a18ec31681090092187a01ac05705a60e84252843b08a2018401a81e880c3083422d80ac8047047408b806902ca03cc22d846d07f6008a006c3dd00a2028410c813d03ea0a3c0068060816b045c2b8856703a615a2050c13d0a6203440fa83dd00a20b9405081d909b604bc00480dc814304f4191806185ca09c430382ca80a305440284057817606d431040518142014408b860d00d204740fa816500460fdc20780b5014e03da028c0a104ee183402b80bb0ae2189c012807500a20fd41fd845304ca01840fa862080c302ec02084c5039a0be42f981a9012a064202bc0a104ee015c03081f5041901860d7826105a60f0416c82f5093a122c15f80a7046d015e16983c1004a015c16481f50acd015e01a806100ae07d405385ea80930d9402441db85d6067200cc31d0031074e0e984dc83af077c0d381b081d7))) (q (ReplayFast.packedGroup 4 0x18c05f800b0ad605da005c107007e000c002800900622444242801705b60c4400c818507c2070c00a820a8013001400680e500060024192801b095a244410c805f001605540078169020e109a007c09304a2021a006c003000a2444256801b003e0024192800f001a01da007c01f020e008c03b4009800a006c00184ad122205740048143002606fc1ec839307160e341018035019a03441268079020e00bc0e68077002e0b6c1f08363001e061406d823d041500660c283e103dd005e00c80208027000c0ae8009028612b400984c900ee1c74051807f0702089405480ab002d004e00d80030012004c0ae8145000a000c488805f00560b9c025819d005209cc01c8047004d00a6173821300ca0914124804700f1002e00c8059011a04a404b814f017a02740a64009800a000c0ae801b00120f64092838d06d6002c12c4009800612b40048077004b1c740518149070201fa006c71d02920b4c0ab400980060014488801b02ba0034089800905360abc1aa800b014e01941394023884e03aa00fc04900320434014401b8062001600184ad000900660938022802b049c00d400b824e002a009c12700f900460938676801f049c0db400d824e0442002c00500e2000c0028045027a049c00980bf001a01340bb400d80c602fc022800701b2) (q (ReplayFast.packedGroup 2 0x6004821d00060014005800902a605a4000801d00490006004800300160014488800107b20962000c0df000e019c10d8217050622f445c88bb097e0004453400b800a002400189110036003400580a3002e054c08380110436037c24d842704a1003600e800880170044003821b00750026002800901f2) (ReplayFast.packedGroup 0 0x4038800880030014000818d0959)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13207 : (runProg 6 (evenMask 217) (s13207,get4 s13207 0) p13207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h20 h76 h82 h84 h86 h88 h94 h98 h102 h104 h106 h108
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u113 (R u98 (R u82 Z2577 82) 98) 113)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R u82 (R (R Z914 u66 66) u81 81) 82) u84 84) u114 114)
  have u26 := (R u90 Z1288 90)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u100 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102) u114 114)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u104 (R u100 (R u98 Z1845 98) 100) 104)
  have u116 := (R u104 (R u100 (R u98 Z1856 98) 100) 104)
  have u68 := (R u104 (R u100 (R u98 Z1857 98) 100) 104)
  have good : Claims4 f s13207 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7079 u85 85) u116 116),(R u1 Z9 1),(R u1 Z9 1)⟩,Z2083,Z3412,Z5686⟩,⟨⟨(R u79 Z557 79),Z7611,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u127 (R u79 Z2446 79) 127),Z3764,(R (R Z5995 u68 68) u99 99)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u49 Z2921 49),Z4837,(R (R Z6528 u94 94) u118 118)⟩,⟨(R u20 Z1412 20),Z3195,Z5171,(R (R Z6826 u68 68) u116 116)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R Z7115 u116 116),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,Z2189,Z3522,Z5731⟩,⟨⟨(R u79 Z648 79),(R (R Z7641 u94 94) u118 118),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u49 Z2542 49),Z3829,(R Z6072 u70 70)⟩,⟨(R (R u20 (R Z991 u18 18) 20) u24 24),(R u90 Z3004 90),(R Z4873 u102 102),(R Z6687 u108 108)⟩,⟨Z1510,(R u63 Z3247 63),Z5442,(R Z6873 u68 68)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z7166 u108 108),(R u15 Z309 15),(R u15 Z309 15)⟩,Z2329,Z3617,(R Z5802 u102 102)⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z7686 u116 116),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,(R u49 Z2706 49),Z3875,(R Z6136 u99 99)⟩,⟨(R Z1260 u26 26),(R u127 Z3063 127),Z4903,(R (R Z6727 u68 68) u70 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u63 Z3266 63),Z5497,(R Z6920 u70 70)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R (R (R Z7439 u85 85) u94 94) u108 108),(R u65 Z446 65),(R u65 Z446 65)⟩,Z2368,Z3716,Z5857⟩,⟨⟨(R u79 Z753 79),(R (R Z7848 u108 108) u118 118),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u127 Z2837 127),Z4766,(R (R Z6332 u85 85) u108 108)⟩,⟨Z1364,(R (R Z3123 u108 108) u116 116),Z5136,(R (R (R Z6791 u68 68) u85 85) u118 118)⟩,⟨Z1933,(R u127 Z3300 127),(R Z5623 u102 102),(R (R Z7024 u70 70) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7098 u99 99),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z2108 u42 42),Z3434,Z5705⟩,⟨⟨(R u12 Z580 12),(R Z7623 u108 108),(R u12 Z580 12),(R u12 Z580 12)⟩,(R Z2476 u40 40),Z3773,(R Z6016 u68 68)⟩,⟨(R u20 Z922 20),(R u113 Z2956 113),Z4845,(R Z6588 u99 99)⟩,⟨(R u90 Z1424 90),Z3201,Z5183,(R (R Z6833 u68 68) u94 94)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z7123 u94 94) u108 108),(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z2237 u99 99) u108 108),Z3553,Z5743⟩,⟨⟨Z671,Z7663,Z671,Z671⟩,(R u49 Z2597 49),Z3842,(R Z6088 u70 70)⟩,⟨(R Z1154 u24 24),(R u63 Z3023 63),Z4889,Z6700⟩,⟨(R u63 (R u15 Z1569 15) 63),(R u127 Z3251 127),Z5462,(R (R Z6878 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R Z7171 u116 116),(R u79 Z343 79),(R u79 Z343 79)⟩,Z2345,Z3642,(R Z5807 u102 102)⟩,⟨⟨(R u15 Z735 15),(R (R (R Z7724 u94 94) u108 108) u116 116),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u113 Z2743 113),Z3881,(R Z6152 u108 108)⟩,⟨(R u90 Z1267 90),Z3087,Z5098,(R Z6736 u68 68)⟩,⟨(R Z1788 u36 36),(R u63 Z3270 63),Z5502,(R (R Z6968 u70 70) u116 116)⟩⟩,⟨⟨⟨(R u12 Z460 12),(R (R Z7482 u85 85) u108 108),(R u12 Z460 12),(R u12 Z460 12)⟩,(R u106 Z2380 106),Z3733,Z5864⟩,⟨(R u15 Z760 15),(R u127 Z2850 127),Z4805,Z6428⟩,⟨Z1388,(R u63 Z3140 63),Z5143,(R Z6810 u68 68)⟩,⟨(R (R Z1950 u34 34) u40 40),Z3320,(R Z5654 u102 102),(R (R Z7030 u70 70) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7104 u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z2135 u97 97),Z3456,(R Z5719 u102 102)⟩,⟨⟨(R u12 Z590 12),(R Z7627 u116 116),(R u12 Z590 12),(R u12 Z590 12)⟩,(R Z2503 u108 108),Z3810,(R Z6027 u68 68)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z2986 u42 42),Z4851,(R Z6655 u108 108)⟩,⟨Z1452,(R (R Z3227 u94 94) u118 118),Z5188,(R (R (R Z6837 u68 68) u94 94) u118 118)⟩⟩,⟨⟨⟨Z251,(R Z7144 u99 99),Z251,Z251⟩,(R u12 Z2249 12),Z3575,Z5747⟩,⟨⟨Z691,(R Z7678 u108 108),Z691,Z691⟩,(R (R Z2645 u99 99) u116 116),Z3848,(R Z6100 u70 70)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R u63 Z3037 63),Z4894,(R Z6712 u118 118)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R u127 Z3255 127),(R Z5478 u102 102),(R (R Z6883 u68 68) u118 118)⟩⟩,⟨⟨⟨(R (R Z376 u24 24) u40 40),Z7339,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z2351,Z3677,(R Z5812 u102 102)⟩,⟨⟨(R u79 Z744 79),(R (R (R Z7730 u94 94) u116 116) u118 118),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2765,(R Z4519 u102 102),(R Z6164 u118 118)⟩,⟨(R u90 Z1318 90),Z3095,Z5115,(R Z6747 u68 68)⟩,⟨Z1911,(R u63 Z3274 63),Z5506,(R Z6978 u70 70)⟩⟩,⟨⟨⟨(R u106 (R u90 Z504 90) 106),(R (R Z7583 u94 94) u108 108),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,(R u106 Z2393 106),Z3745,Z5870⟩,⟨(R u15 (R u12 Z765 12) 15),(R Z2881 u24 24),Z4810,(R Z6474 u108 108)⟩,⟨Z1393,(R u127 Z3154 127),Z5147,(R (R Z6815 u68 68) u116 116)⟩,⟨(R u104 Z2007 104),Z3378,Z5661,Z7056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z7109 u99 99),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u106 (R u98 Z2179 98) 106),Z3464,(R Z5723 u102 102)⟩,⟨⟨(R u15 Z634 15),(R Z7637 u94 94),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u113 Z2530 113),Z3823,(R Z6052 u70 70)⟩,⟨(R u20 Z978 20),(R (R Z2991 u26 26) u42 42),Z4856,(R Z6676 u108 108)⟩,⟨(R Z1496 u94 94),(R u63 Z3234 63),Z5192,(R (R Z6858 u68 68) u108 108)⟩⟩,⟨⟨⟨(R Z272 u22 22),Z7162,(R Z272 u22 22),(R Z272 u22 22)⟩,Z2295,Z3602,Z5751⟩,⟨⟨(R Z719 u70 70),(R Z7682 u116 116),(R Z719 u70 70),(R Z719 u70 70)⟩,(R u20 Z2662 20),Z3863,Z6122⟩,⟨(R u88 (R u86 Z1223 86) 88),(R u127 Z3051 127),Z4899,(R (R Z6718 u68 68) u70 70)⟩,⟨Z1629,(R u127 Z3259 127),Z5486,(R (R Z6896 u70 70) u108 108)⟩⟩,⟨⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z7418 u85 85) u108 108),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,Z2358,Z3697,(R Z5816 u102 102)⟩,⟨⟨(R u79 Z748 79),(R (R Z7815 u116 116) u118 118),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u63 Z2814 63),(R Z4759 u102 102),Z6246⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z3119 u116 116),(R Z5129 u102 102),(R Z6778 u68 68)⟩,⟨(R (R Z1919 u97 97) u102 102),(R u127 Z3294 127),Z5597,(R (R (R Z6987 u70 70) u94 94) u108 108)⟩⟩,⟨⟨⟨(R u79 Z550 79),(R (R Z7602 u99 99) u116 116),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u63 (R u15 Z2420 15) 63),Z3760,(R Z5959 u68 68)⟩,⟨(R u79 Z787 79),(R (R Z2885 u24 24) u40 40),Z4833,(R Z6487 u118 118)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R u127 Z3165 127),(R Z5161 u102 102),(R (R Z6820 u68 68) u99 99)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z3394,(R Z5676 u102 102),(R (R Z7073 u85 85) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z7080 u85 85) u118 118),(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z2104 u42 42),Z3418,Z5701⟩,⟨⟨(R Z562 u76 76),(R Z7618 u108 108),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u127 (R u79 Z2447 79) 127),Z3765,(R Z6007 u68 68)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u49 Z2930 49),Z4838,(R Z6579 u99 99)⟩,⟨(R u12 Z1413 12),Z3196,Z5178,(R (R Z6827 u68 68) u118 118)⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z7116 u118 118),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,Z2191,Z3524,Z5739⟩,⟨⟨(R u79 Z656 79),(R Z7642 u94 94),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u49 Z2543 49),Z3830,(R Z6080 u70 70)⟩,⟨(R Z1046 u22 22),(R u106 (R u90 Z3007 90) 106),(R Z4874 u102 102),(R Z6688 u108 108)⟩,⟨Z1516,(R u127 Z3248 127),(R Z5445 u102 102),(R (R Z6874 u68 68) u108 108)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z7168 u118 118),(R u15 Z320 15),(R u15 Z320 15)⟩,Z2330,Z3618,(R Z5803 u102 102)⟩,⟨⟨(R u15 Z728 15),(R Z7687 u118 118),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u49 Z2707 49),Z3878,Z6147⟩,⟨(R u90 Z1262 90),Z3071,Z5089,(R (R (R Z6728 u68 68) u70 70) u116 116)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R u63 Z3267 63),Z5498,(R (R Z6929 u70 70) u116 116)⟩⟩,⟨⟨⟨(R u65 Z449 65),(R (R (R Z7441 u85 85) u94 94) u116 116),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z2369 u42 42),Z3725,Z5859⟩,⟨⟨(R u79 Z755 79),(R (R Z7849 u116 116) u118 118),(R u79 Z755 79),(R u79 Z755 79)⟩,(R u127 Z2846 127),Z4767,(R Z6336 u85 85)⟩,⟨Z1366,Z3124,Z5137,(R (R Z6792 u68 68) u85 85)⟩,⟨Z1934,Z3316,Z5650,(R (R Z7027 u70 70) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7101,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u106 Z2110 106),Z3436,Z5706⟩,⟨⟨(R u12 Z581 12),(R (R Z7624 u108 108) u116 116),(R u12 Z581 12),(R u12 Z581 12)⟩,(R Z2478 u40 40),Z3774,(R (R Z6019 u68 68) u116 116)⟩,⟨Z960,(R u113 Z2958 113),Z4847,(R (R Z6591 u99 99) u116 116)⟩,⟨Z1427,(R Z3224 u118 118),Z5185,(R (R (R Z6834 u68 68) u94 94) u108 108)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7125 u94 94) u116 116),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z2238 u108 108),Z3560,Z5744⟩,⟨⟨Z688,(R Z7665 u118 118),Z688,Z688⟩,(R u49 Z2610 49),Z3843,(R (R Z6091 u70 70) u116 116)⟩,⟨(R u88 Z1161 88),(R u63 Z3024 63),Z4890,(R (R Z6703 u116 116) u118 118)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R u127 Z3252 127),Z5463,(R (R Z6879 u68 68) u118 118)⟩⟩,⟨⟨⟨(R u79 Z344 79),(R Z7172 u118 118),(R u79 Z344 79),(R u79 Z344 79)⟩,Z2347,Z3644,(R Z5808 u102 102)⟩,⟨⟨(R u15 Z741 15),(R (R (R Z7725 u94 94) u108 108) u118 118),(R u15 Z741 15),(R u15 Z741 15)⟩,(R (R Z2750 u85 85) u118 118),Z3885,Z6156⟩,⟨(R u90 Z1268 90),Z3091,Z5099,(R (R Z6737 u68 68) u94 94)⟩,⟨(R Z1789 u36 36),(R u63 Z3271 63),Z5503,(R (R Z6971 u70 70) u94 94)⟩⟩,⟨⟨⟨(R (R Z484 u26 26) u42 42),(R Z7567 u94 94),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,(R u106 Z2381 106),Z3735,Z5865⟩,⟨(R u15 Z762 15),(R u127 Z2852 127),Z4807,(R Z6444 u118 118)⟩,⟨Z1389,(R u127 Z3151 127),Z5144,(R Z6812 u68 68)⟩,⟨Z1977,Z3324,Z5655,(R (R Z7031 u70 70) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7105 u118 118),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u106 (R u98 Z2167 98) 106),Z3458,(R Z5720 u102 102)⟩,⟨⟨(R u12 Z591 12),Z7629,(R u12 Z591 12),(R u12 Z591 12)⟩,(R u49 Z2511 49),Z3813,(R Z6032 u70 70)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z2988 u26 26) u42 42),Z4853,Z6660⟩,⟨Z1471,(R (R Z3228 u94 94) u118 118),Z5189,(R (R Z6838 u68 68) u94 94)⟩⟩,⟨⟨⟨Z260,(R Z7149 u116 116),Z260,Z260⟩,(R u12 Z2252 12),Z3578,Z5748⟩,⟨⟨Z694,(R (R Z7679 u108 108) u116 116),Z694,Z694⟩,(R u20 Z2654 20),Z3854,Z6106⟩,⟨(R u88 (R u86 Z1211 86) 88),(R u127 Z3045 127),Z4895,(R (R Z6713 u68 68) u70 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R u127 Z3256 127),(R Z5479 u102 102),(R (R Z6886 u70 70) u85 85)⟩⟩,⟨⟨⟨(R (R Z377 u24 24) u40 40),Z7342,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,Z2352,Z3680,(R Z5813 u102 102)⟩,⟨⟨(R u79 Z745 79),(R (R Z7731 u94 94) u116 116),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2767,Z4709,Z6168⟩,⟨(R u90 (R u82 Z1322 82) 90),Z3096,(R Z5118 u102 102),(R Z6767 u68 68)⟩,⟨Z1912,(R u127 Z3291 127),Z5507,(R (R Z6979 u70 70) u116 116)⟩⟩,⟨⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z7585 u94 94) u116 116),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,(R Z2398 u102 102),Z3756,Z5871⟩,⟨(R u15 Z766 15),(R (R Z2882 u24 24) u40 40),Z4811,(R Z6475 u108 108)⟩,⟨Z1394,(R u127 Z3162 127),(R Z5157 u102 102),(R (R Z6816 u68 68) u118 118)⟩,⟨(R Z2029 u99 99),Z3380,Z5662,(R Z7069 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z7112,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u106 (R u98 Z2180 98) 106),Z3465,(R Z5724 u102 102)⟩,⟨⟨(R u79 Z645 79),(R (R Z7638 u94 94) u108 108),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u113 Z2531 113),Z3826,(R (R Z6060 u70 70) u94 94)⟩,⟨(R u20 Z979 20),(R u106 Z2994 106),Z4857,(R (R Z6679 u108 108) u116 116)⟩,⟨(R (R Z1497 u85 85) u94 94),(R u63 Z3238 63),(R Z5434 u102 102),(R (R Z6860 u68 68) u116 116)⟩⟩,⟨⟨⟨Z300,(R Z7163 u108 108),Z300,Z300⟩,Z2318,Z3613,Z5752⟩,⟨⟨(R Z720 u94 94),(R Z7683 u118 118),(R Z720 u94 94),(R Z720 u94 94)⟩,(R u20 Z2665 20),Z3864,Z6123⟩,⟨(R u88 (R u86 Z1224 86) 88),(R u127 Z3056 127),Z4900,(R (R Z6719 u68 68) u70 70)⟩,⟨(R Z1630 u24 24),(R u127 Z3260 127),Z5487,(R (R Z6898 u70 70) u116 116)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z7423 u85 85) u94 94),(R u1 Z414 1),(R u1 Z414 1)⟩,Z2362,Z3699,Z5824⟩,⟨⟨(R u79 Z749 79),(R (R Z7844 u108 108) u118 118),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u63 Z2815 63),Z4763,(R Z6250 u94 94)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z3120 u108 108),Z5130,(R (R Z6780 u68 68) u85 85)⟩,⟨(R (R Z1920 u97 97) u102 102),(R u127 Z3295 127),(R Z5599 u102 102),(R (R (R Z6989 u70 70) u94 94) u116 116)⟩⟩,⟨⟨⟨(R u79 Z551 79),(R Z7607 u108 108),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u63 (R u15 Z2421 15) 63),Z3761,(R Z5960 u68 68)⟩,⟨(R u79 Z788 79),(R u104 (R u88 Z2895 88) 104),Z4834,Z6491⟩,⟨(R u20 Z1403 20),(R u127 Z3166 127),(R Z5162 u102 102),(R Z6823 u68 68)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z3395,(R Z5677 u102 102),(R Z7076 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z7081 u85 85),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z2105 u42 42),Z3432,Z5702⟩,⟨⟨(R u12 Z569 12),Z7619,(R u12 Z569 12),(R u12 Z569 12)⟩,Z2454,Z3767,(R (R Z6011 u68 68) u108 108)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u49 Z2932 49),(R Z4840 u102 102),(R (R Z6583 u99 99) u108 108)⟩,⟨(R u20 (R u12 Z1414 12) 20),Z3197,Z5179,(R Z6828 u68 68)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z7117,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,Z2214,Z3536,Z5741⟩,⟨⟨(R u79 Z658 79),(R (R Z7655 u99 99) u108 108),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u49 Z2546 49),Z3831,(R (R Z6083 u70 70) u108 108)⟩,⟨(R Z1048 u22 22),(R u106 (R u90 Z3010 90) 106),(R Z4875 u102 102),(R Z6692 u116 116)⟩,⟨(R (R Z1525 u22 22) u26 26),(R u127 Z3249 127),Z5450,(R (R (R Z6875 u68 68) u108 108) u116 116)⟩⟩,⟨⟨⟨(R u79 Z340 79),Z7169,(R u79 Z340 79),(R u79 Z340 79)⟩,Z2339,Z3619,(R Z5804 u102 102)⟩,⟨⟨(R u15 Z731 15),(R (R (R Z7700 u94 94) u99 99) u108 108),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u49 Z2713 49),Z3879,Z6148⟩,⟨(R u90 Z1264 90),Z3085,(R Z5093 u102 102),(R (R Z6730 u68 68) u70 70)⟩,⟨(R Z1786 u36 36),(R u63 Z3268 63),Z5500,(R (R (R Z6941 u70 70) u85 85) u108 108)⟩⟩,⟨⟨⟨(R u65 Z452 65),(R (R Z7479 u85 85) u108 108),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u106 Z2375 106),Z3727,Z5860⟩,⟨⟨(R u79 Z757 79),(R (R Z7852 u116 116) u118 118),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u127 Z2847 127),Z4800,(R (R Z6344 u85 85) u118 118)⟩,⟨Z1381,(R u63 Z3127 63),(R Z5139 u102 102),(R (R Z6807 u68 68) u94 94)⟩,⟨Z1944,Z3317,Z5651,(R (R (R Z7028 u70 70) u108 108) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7102 u108 108),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u106 Z2112 106),Z3437,Z5707⟩,⟨⟨(R u12 Z585 12),(R (R Z7625 u108 108) u118 118),(R u12 Z585 12),(R u12 Z585 12)⟩,(R Z2479 u40 40),Z3793,(R (R Z6020 u68 68) u116 116)⟩,⟨Z961,Z2965,Z4848,(R (R Z6596 u99 99) u118 118)⟩,⟨(R u90 Z1433 90),(R (R Z3225 u94 94) u118 118),Z5186,(R (R Z6835 u68 68) u94 94)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7126 u94 94) u118 118),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z2240 u99 99) u108 108),Z3561,Z5745⟩,⟨⟨Z689,(R Z7673 u108 108),Z689,Z689⟩,(R u113 Z2633 113),Z3845,(R (R Z6092 u70 70) u116 116)⟩,⟨(R u88 Z1162 88),(R u63 Z3025 63),Z4891,(R (R Z6704 u116 116) u118 118)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R u127 Z3253 127),(R Z5473 u102 102),(R (R (R Z6881 u68 68) u116 116) u118 118)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z7295 u85 85),(R u79 Z346 79),(R u79 Z346 79)⟩,Z2348,Z3647,(R Z5810 u102 102)⟩,⟨⟨(R u79 Z742 79),(R (R Z7726 u94 94) u108 108),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2755,Z4131,(R Z6159 u116 116)⟩,⟨(R Z1287 u81 81),Z3093,Z5100,(R Z6744 u68 68)⟩,⟨Z1871,(R u63 Z3272 63),Z5504,(R Z6974 u70 70)⟩⟩,⟨⟨⟨(R u90 Z491 90),(R Z7573 u108 108),(R u90 Z491 90),(R u90 Z491 90)⟩,(R u106 Z2386 106),Z3738,Z5868⟩,⟨(R u15 (R u12 Z763 12) 15),Z2859,Z4808,(R Z6458 u99 99)⟩,⟨Z1390,(R u127 Z3152 127),Z5145,(R (R Z6813 u68 68) u108 108)⟩,⟨(R Z2001 u40 40),Z3325,Z5659,(R (R (R Z7034 u70 70) u116 116) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z7106,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u106 (R u98 Z2170 98) 106),Z3460,(R Z5721 u102 102)⟩,⟨⟨(R u15 Z621 15),(R Z7631 u116 116),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u49 Z2518 49),Z3814,(R Z6038 u70 70)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z2989 u26 26) u42 42),Z4854,(R Z6663 u116 116)⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z3229 u94 94) u118 118),Z5190,(R (R (R Z6853 u68 68) u99 99) u116 116)⟩⟩,⟨⟨⟨Z262,(R Z7150 u118 118),Z262,Z262⟩,(R u12 Z2261 12),Z3589,Z5749⟩,⟨⟨Z695,(R (R Z7680 u108 108) u118 118),Z695,Z695⟩,(R u20 Z2656 20),Z3860,(R Z6112 u85 85)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R u127 Z3049 127),Z4896,(R (R Z6715 u68 68) u70 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R u127 Z3257 127),Z5484,(R Z6888 u70 70)⟩⟩,⟨⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z7395 u116 116) u118 118),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,Z2356,Z3682,(R Z5814 u102 102)⟩,⟨⟨(R u79 Z746 79),(R (R Z7809 u108 108) u116 116),(R u79 Z746 79),(R u79 Z746 79)⟩,(R Z2778 u22 22),Z4756,(R Z6234 u85 85)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z3097,Z5126,(R (R Z6776 u68 68) u116 116)⟩,⟨Z1917,(R u127 Z3292 127),Z5508,(R (R Z6980 u70 70) u118 118)⟩⟩,⟨⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z7600 u99 99) u108 108),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,(R u63 (R u15 Z2411 15) 63),Z3758,Z5872⟩,⟨(R u15 Z767 15),(R (R Z2883 u24 24) u40 40),Z4812,(R Z6476 u108 108)⟩,⟨(R u20 Z1399 20),(R u127 Z3163 127),(R Z5159 u102 102),(R Z6817 u68 68)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z3392,(R Z5672 u102 102),(R Z7070 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z7113 u108 108),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u106 (R u98 Z2182 98) 106),Z3508,Z5729⟩,⟨⟨(R u79 Z646 79),(R Z7639 u94 94),(R u79 Z646 79),(R u79 Z646 79)⟩,(R u113 Z2534 113),Z3827,(R (R Z6067 u70 70) u99 99)⟩,⟨(R u20 Z980 20),(R u90 Z2998 90),Z4858,(R (R Z6680 u108 108) u116 116)⟩,⟨Z1503,(R u63 Z3241 63),Z5439,(R (R Z6871 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u15 Z305 15),(R (R Z7164 u108 108) u116 116),(R u15 Z305 15),(R u15 Z305 15)⟩,Z2319,Z3614,(R Z5793 u102 102)⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z7684,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,(R Z2668 u36 36),Z3866,Z6124⟩,⟨(R u88 (R Z1233 u84 84) 88),(R u127 Z3057 127),Z4901,(R (R (R Z6720 u68 68) u70 70) u94 94)⟩,⟨(R Z1631 u24 24),(R u127 Z3263 127),Z5495,(R (R Z6899 u70 70) u118 118)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z7429 u85 85) u108 108),(R u1 Z415 1),(R u1 Z415 1)⟩,Z2363,Z3703,Z5826⟩,⟨⟨(R u79 Z750 79),(R Z7845 u108 108),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u63 Z2826 63),Z4764,(R Z6286 u118 118)⟩,⟨(R (R u90 Z1337 90) u94 94),(R (R Z3121 u108 108) u116 116),Z5134,(R (R Z6781 u68 68) u85 85)⟩,⟨(R (R Z1922 u97 97) u102 102),(R u127 Z3296 127),Z5606,(R (R (R Z7006 u70 70) u99 99) u116 116)⟩⟩,⟨⟨⟨(R u79 Z555 79),Z7608,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u127 (R u79 Z2437 79) 127),Z3762,(R Z5982 u68 68)⟩,⟨(R u79 Z794 79),(R u104 (R u88 Z2905 88) 104),Z4835,Z6492⟩,⟨(R u12 Z1404 12),Z3177,(R Z5163 u102 102),(R (R Z6824 u68 68) u108 108)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z3397,(R Z5678 u102 102),(R (R Z7077 u85 85) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7096 u94 94),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z2107 u42 42),Z3433,Z5704⟩,⟨⟨(R u12 Z579 12),(R Z7620 u116 116),(R u12 Z579 12),(R u12 Z579 12)⟩,(R Z2475 u40 40),Z3771,(R (R Z6012 u68 68) u108 108)⟩,⟨Z917,(R u113 Z2953 113),Z4844,(R Z6587 u99 99)⟩,⟨(R u90 Z1421 90),Z3198,Z5181,(R (R (R Z6830 u68 68) u94 94) u99 99)⟩⟩,⟨⟨⟨Z194,(R (R Z7119 u94 94) u99 99),Z194,Z194⟩,(R (R Z2236 u99 99) u108 108),Z3542,Z5742⟩,⟨⟨(R u79 Z660 79),(R Z7656 u99 99),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2594,Z3832,(R (R Z6084 u70 70) u108 108)⟩,⟨Z1129,(R u63 Z3019 63),Z4878,(R Z6696 u118 118)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R u127 Z3250 127),(R Z5455 u102 102),(R (R (R Z6876 u68 68) u108 108) u118 118)⟩⟩,⟨⟨⟨(R u79 Z341 79),(R (R Z7170 u116 116) u118 118),(R u79 Z341 79),(R u79 Z341 79)⟩,Z2344,Z3620,(R Z5805 u102 102)⟩,⟨⟨(R u15 Z732 15),(R (R Z7723 u94 94) u108 108),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u113 Z2738 113),Z3880,(R Z6151 u108 108)⟩,⟨(R u90 Z1265 90),Z3086,Z5094,(R (R Z6733 u68 68) u85 85)⟩,⟨(R Z1787 u36 36),(R u63 Z3269 63),Z5501,(R (R Z6966 u70 70) u108 108)⟩⟩,⟨⟨⟨Z459,(R (R (R Z7481 u85 85) u108 108) u118 118),Z459,Z459⟩,Z2378,Z3729,Z5862⟩,⟨(R u15 (R u12 Z759 12) 15),(R u127 Z2849 127),(R Z4804 u102 102),Z6402⟩,⟨Z1382,(R u63 Z3128 63),Z5140,(R (R Z6809 u68 68) u99 99)⟩,⟨(R (R Z1945 u34 34) u40 40),Z3318,Z5652,(R (R (R Z7029 u70 70) u108 108) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z7103,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u106 Z2113 106),Z3452,(R Z5717 u102 102)⟩,⟨⟨(R u12 Z586 12),(R Z7626 u108 108),(R u12 Z586 12),(R u12 Z586 12)⟩,(R u104 Z2495 104),Z3794,(R (R Z6023 u68 68) u118 118)⟩,⟨Z963,Z2966,(R Z4850 u102 102),(R Z6624 u118 118)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z3226 u94 94),Z5187,(R (R (R Z6836 u68 68) u94 94) u116 116)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z7127 u94 94),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,Z2248,Z3572,Z5746⟩,⟨⟨Z690,Z7674,Z690,Z690⟩,(R u113 Z2635 113),Z3847,(R (R Z6096 u70 70) u118 118)⟩,⟨(R Z1181 u85 85),(R u63 Z3031 63),Z4892,(R Z6711 u118 118)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R u127 Z3254 127),(R Z5477 u102 102),(R (R Z6882 u68 68) u116 116)⟩⟩,⟨⟨⟨Z353,(R Z7332 u94 94),Z353,Z353⟩,Z2350,Z3649,(R Z5811 u102 102)⟩,⟨⟨(R u79 Z743 79),(R (R Z7727 u94 94) u116 116),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2756,(R Z4517 u102 102),(R Z6160 u116 116)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z3094,Z5101,(R (R Z6746 u68 68) u118 118)⟩,⟨Z1873,(R u63 Z3273 63),Z5505,(R (R Z6977 u70 70) u108 108)⟩⟩,⟨⟨⟨(R u106 (R u90 Z495 90) 106),Z7577,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,(R u106 Z2387 106),Z3739,Z5869⟩,⟨(R u15 (R u12 Z764 12) 15),(R Z2880 u40 40),Z4809,Z6470⟩,⟨Z1392,(R u127 Z3153 127),Z5146,(R Z6814 u68 68)⟩,⟨(R u104 Z2006 104),Z3372,Z5660,(R (R Z7035 u70 70) u116 116)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z7107 u94 94),Z88,Z88⟩,(R u106 (R u98 Z2171 98) 106),Z3462,(R Z5722 u102 102)⟩,⟨⟨(R u15 Z622 15),(R (R Z7634 u94 94) u99 99),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u49 Z2524 49),Z3817,(R (R Z6044 u70 70) u85 85)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z2990 u26 26) u42 42),Z4855,(R Z6668 u118 118)⟩,⟨(R (R Z1495 u85 85) u94 94),(R u63 Z3233 63),Z5191,(R (R (R Z6854 u68 68) u99 99) u118 118)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z7161 u118 118),(R Z270 u22 22),(R Z270 u22 22)⟩,(R (R Z2263 u36 36) u42 42),Z3598,Z5750⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z7681 u108 108),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,(R u20 Z2660 20),Z3861,Z6119⟩,⟨(R u88 (R u86 Z1222 86) 88),(R u127 Z3050 127),Z4898,(R (R (R Z6716 u68 68) u70 70) u85 85)⟩,⟨Z1606,(R u127 Z3258 127),Z5485,(R Z6889 u70 70)⟩⟩,⟨⟨⟨(R (R Z379 u24 24) u40 40),(R Z7396 u116 116),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,Z2357,Z3686,(R Z5815 u102 102)⟩,⟨⟨(R u79 Z747 79),(R Z7812 u116 116),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2806,Z4757,Z6242⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z3118 u108 108) u116 116),Z5127,(R (R Z6777 u68 68) u118 118)⟩,⟨(R (R Z1918 u97 97) u102 102),(R u127 Z3293 127),(R Z5589 u102 102),(R Z6981 u70 70)⟩⟩,⟨⟨⟨(R u15 Z531 15),(R Z7601 u99 99),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u63 (R u15 Z2417 15) 63),Z3759,(R (R Z5956 u68 68) u70 70)⟩,⟨(R u15 Z768 15),(R (R Z2884 u24 24) u40 40),Z4827,(R Z6482 u116 116)⟩,⟨(R u12 Z1400 12),(R u127 Z3164 127),(R Z5160 u102 102),(R (R Z6818 u68 68) u94 94)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z3393,(R Z5674 u102 102),(R (R Z7071 u85 85) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z7114,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R u106 Z2185 106) u108 108),Z3517,Z5730⟩,⟨⟨(R u79 Z647 79),(R (R Z7640 u94 94) u116 116),(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z3828,(R (R Z6068 u70 70) u99 99)⟩,⟨(R u20 Z990 20),(R u106 Z3003 106),(R Z4872 u102 102),(R (R Z6684 u108 108) u118 118)⟩,⟨Z1504,(R u63 Z3245 63),Z5440,(R (R Z6872 u68 68) u118 118)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z7165 u108 108) u118 118),(R u15 Z308 15),(R u15 Z308 15)⟩,Z2326,Z3616,(R Z5794 u102 102)⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z7685 u116 116) u118 118),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,Z2700,Z3874,(R Z6135 u99 99)⟩,⟨Z1235,(R u127 Z3061 127),Z4902,(R (R (R Z6726 u68 68) u70 70) u108 108)⟩,⟨(R Z1655 u94 94),(R u63 Z3265 63),Z5496,(R Z6900 u70 70)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R (R Z7431 u85 85) u116 116),(R u1 Z426 1),(R u1 Z426 1)⟩,Z2364,Z3704,Z5833⟩,⟨⟨(R u79 Z751 79),(R (R (R Z7846 u108 108) u116 116) u118 118),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u127 Z2834 127),Z4765,Z6290⟩,⟨Z1363,(R (R Z3122 u108 108) u116 116),Z5135,(R (R (R Z6788 u68 68) u85 85) u108 108)⟩,⟨Z1932,(R u127 Z3297 127),(R Z5622 u102 102),(R (R Z7013 u70 70) u116 116)⟩⟩,⟨⟨⟨(R u79 Z556 79),(R Z7609 u116 116),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u127 (R u79 Z2443 79) 127),Z3763,(R Z5984 u68 68)⟩,⟨(R Z810 u76 76),(R u49 Z2920 49),Z4836,(R Z6512 u94 94)⟩,⟨(R u20 (R u12 Z1411 12) 20),Z3194,(R Z5164 u102 102),(R Z6825 u68 68)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z3399,(R Z5679 u102 102),(R Z7078 u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13207 ok13207)
