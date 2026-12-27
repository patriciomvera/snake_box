import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s31101 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342673) (lf 882798990822244394) (lf 90117)) (node (lf 8412490009117514285188) (lf 1135043456478969976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6510223439) (lf 6863008546213539004462) (lf 6510223439) (lf 6510223439)) (node (lf 17181843688) (lf 945863686705791044) (lf 17181843688) (lf 17181843688))) (node (node (lf 2885902347) (lf 3383707) (lf 8560181066288524214332) (lf 2885902347)) (node (lf 846771849111306380) (lf 8855364976076177129488) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 135804116164807) (lf 9150666037728258162766) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130793) (lf 1099005865245966440) (lf 16712130793) (lf 16712130793))) (node (node (lf 12013707411) (lf 963859940924637212) (lf 1099005866923688040) (lf 12013707411)) (node (lf 65424633258007) (lf 7600815248872875294748) (lf 65424633258007) (lf 65424633258007)) (node (lf 876645) (lf 860280997248581652) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 846758099175309332) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386186381) (lf 1080963977066709046) (lf 103914386186381) (lf 103914386186381)) (node (lf 680003) (lf 8855256902879259574312) (lf 680003) (lf 680003)) (node (lf 132506789404841) (lf 105014769352746) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260711) (lf 882795694166409252) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3490139) (lf 1044938474622779440) (lf 1204363)) (node (lf 6715398561535624495238) (lf 6715317483540607893520) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102157552558725185994768402) (lf 9298086850338686091310) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867123) (lf 1004418178912763974) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1206980094371930122) (lf 107213927612432) (lf 891820485607211076) (lf 1206980094371930122)) (node (lf 1071961176664260774) (lf 9150666003643397701648) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1794139) (lf 8855446079352376918102) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 6936723446222775697420) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537312403) (lf 1008898686447255592) (lf 10537312403) (lf 10537312403)) (node (lf 16644489384) (lf 6715398554930970476572) (lf 16644489384) (lf 16644489384)) (node (lf 1925283) (lf 118760074805268) (lf 1925283) (lf 1925283)) (node (lf 1157563659344281824) (lf 81371108868116) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 10551960966120767406094) (lf 954876383787122766) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 98531217821735768159698950) (lf 9150593959243499175976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181262891) (lf 107764957872176) (lf 7181262891) (lf 7181262891)) (node (lf 3162419) (lf 1044925280752042020) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1613957) (lf 3195245) (lf 14496170032) (lf 1613957)) (node (lf 15637749927) (lf 837764098355052560) (lf 15637749927) (lf 15637749927)) (node (lf 1744981) (lf 9298239972726016966702) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 111063493083210) (lf 16712114405) (lf 16712114405))) (node (node (lf 3154255887) (lf 1116982327450206224) (lf 9003056050843736145988) (lf 3154255887)) (node (lf 11289920815357227327522) (lf 113261241024536) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 2072795) (lf 105015306608690) (lf 2072795) (lf 2072795)) (node (lf 14020102025499227619436) (lf 909804095912099852) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 153933305790484) (lf 123156845822019) (lf 153933305790484) (lf 153933305790484)) (node (lf 9224227824150620029098) (lf 8855364982673246896156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638241477) (lf 891817740586237988) (lf 15638241477) (lf 15638241477)) (node (lf 3440913) (lf 765702099828031524) (lf 3440913) (lf 3440913))) (node (node (lf 2214830105) (lf 1008922875703066708) (lf 2214830105) (lf 2214830105)) (node (lf 12175256455500754599946) (lf 1008906383632629814) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211023) (lf 134148203995184) (lf 7584211023) (lf 7584211023)) (node (lf 3408193) (lf 9002812839971183280166) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 9002893911361545863218) (lf 11208417415)) (node (lf 129204227498123) (lf 9297942718657935556624) (lf 129204227498123) (lf 129204227498123)) (node (lf 16443449557) (lf 8855446063959214129210) (lf 16443449557) (lf 16443449557)) (node (lf 16712130775) (lf 118761350226002) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035389081661512728588) (lf 136352529055768) (lf 1044946171204337738) (lf 10035389081661512728588)) (node (lf 16443138213) (lf 1135009369000722456) (lf 16443138213) (lf 16443138213)) (node (lf 778327) (lf 891789698409218060) (lf 778327) (lf 778327)) (node (lf 974943) (lf 7231871355800711905300) (lf 974943) (lf 974943))) (node (node (lf 14698111115) (lf 1008913530592428078) (lf 14698111115) (lf 14698111115)) (node (lf 16980091053) (lf 819749701456150568) (lf 16980091053) (lf 16980091053)) (node (lf 15638257831) (lf 1098968476817285156) (lf 15638257831) (lf 15638257831)) (node (lf 3473693) (lf 801730898994544676) (lf 3473693) (lf 3473693))) (node (node (lf 319523) (lf 1080983768276009050) (lf 319523) (lf 319523)) (node (lf 44535523139655) (lf 1080980470345105492) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 103360469008444) (lf 1974385) (lf 1974385)) (node (lf 3457353) (lf 118758396526630) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 155659) (lf 3277139) (lf 93465736773674) (lf 155659)) (node (lf 56628540203047) (lf 94567663861776) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412305) (lf 9150404811357684154414) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986896947) (lf 1044942878508122180) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403029131) (lf 3539327) (lf 118759872921660) (lf 10403029131)) (node (lf 61026184060971) (lf 8265096187314162008080) (lf 61026184060971) (lf 61026184060971)) (node (lf 9076798002144061571222) (lf 8265123246295321624660) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641238745) (lf 134148204101727) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013756563) (lf 1008913529384468508) (lf 12013756563) (lf 12013756563)) (node (lf 1396180759362289686) (lf 9297915703657241051164) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 106994141370981130044981282) (lf 882810540257738772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 7305793440084505690132) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537312397) (lf 927848738104918074) (lf 10537312397) (lf 10537312397)) (node (lf 1728707) (lf 7896134297435675148328) (lf 1728707) (lf 1728707)) (node (lf 136905372803241) (lf 909832139498405930) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457321) (lf 8560181053094384680996) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597587) (lf 3408225) (lf 945863679390810160) (lf 1597587)) (node (lf 8486322024707295297670) (lf 8264843985735028801552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410953392339) (lf 8855392014166615818286) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 1044943972181205062) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 95117487743115) (lf 878301992559493136) (lf 9002920942854914785348) (lf 95117487743115)) (node (lf 3288719401) (lf 783712100156669976) (lf 3288719401) (lf 3288719401)) (node (lf 12765696389844702937114) (lf 9150593986731289870426) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980598971) (lf 909804095509233676) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910023) (lf 107214062059566) (lf 1677910023) (lf 1677910023)) (node (lf 67624059232283) (lf 8264925057125391384604) (lf 67624059232283) (lf 67624059232283)) (node (lf 1876069) (lf 1044957719029415956) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 945837292856688660) (lf 3260675) (lf 3260675))) (node (node (lf 1564833) (lf 981897981551394894) (lf 1564833) (lf 1564833)) (node (lf 963883583311200390) (lf 837765199745728558) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846250187) (lf 111063492804656) (lf 16846250187) (lf 16846250187)) (node (lf 3326259) (lf 6936741474914936373286) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 118761349333040) (lf 13221666949)) (node (lf 1908905) (lf 1008900884195442704) (lf 1908905) (lf 1908905)) (node (lf 64327135043605) (lf 8265096208204882935862) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549845) (lf 115455096930384) (lf 16980549845) (lf 16980549845))) (node (node (lf 9731956875) (lf 107212852920344) (lf 118760544010310) (lf 9731956875)) (node (lf 16308953267) (lf 123156845821976) (lf 16308953267) (lf 16308953267)) (node (lf 15101239453) (lf 127556167467103) (lf 15101239453) (lf 15101239453)) (node (lf 16980599029) (lf 1098955282677628940) (lf 16980599029) (lf 16980599029))) (node (node (lf 1946378259) (lf 131952938975299) (lf 1946378259) (lf 1946378259)) (node (lf 1548349) (lf 9298113862040845713436) (lf 1548349) (lf 1548349)) (node (lf 15369543845) (lf 105014366961700) (lf 15369543845) (lf 15369543845)) (node (lf 3277077) (lf 801730896981262372) (lf 3277077) (lf 3277077))) (node (node (lf 2214797329) (lf 1117009268907638868) (lf 2214797329) (lf 2214797329)) (node (lf 14698537163) (lf 927843789363068986) (lf 14698537163) (lf 14698537163)) (node (lf 7449927727) (lf 945860937054306354) (lf 7449927727) (lf 7449927727)) (node (lf 3522881) (lf 972880884745601062) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11342585989) (lf 3449251) (lf 945853783786258482) (lf 11342585989)) (node (lf 8633913991695816810658) (lf 7896026197850478526480) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16443416773) (lf 8043735292514105196622) (lf 16443416773) (lf 16443416773)) (node (lf 16577781975) (lf 115455969452114) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035389090458612408332) (lf 94568469258268) (lf 115455969345616) (lf 10035389090458612408332)) (node (lf 2007229) (lf 981901273039798296) (lf 2007229) (lf 2007229)) (node (lf 1827031) (lf 945832893937762316) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 9002758786880050085908) (lf 2105583) (lf 2105583))) (node (node (lf 15944730714125) (lf 1116988373153112110) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564859) (lf 963864889532268584) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 860290894061338662) (lf 16577781927) (lf 16577781927)) (node (lf 3408159) (lf 7231970443788607258660) (lf 3408159) (lf 3408159))) (node (node (lf 1368227) (lf 1117012562409111619) (lf 1368227) (lf 1368227)) (node (lf 100948774286038799349235726) (lf 1008923975818674262) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 70926084186161) (lf 1044940129527726140) (lf 70926084186161) (lf 70926084186161)) (node (lf 3244363) (lf 9002956955159259398182) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 945853783786012720) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 927820693310210064) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7583965201) (lf 8264979110216524578862) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 107759388057668) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624270987) (lf 117658683621443) (lf 945859283089244220) (lf 13624270987)) (node (lf 61026049810471) (lf 8265105194513416765456) (lf 61026049810471) (lf 61026049810471)) (node (lf 136903762043093) (lf 9150593983432754987092) (lf 136903762043093) (lf 136903762043093)) (node (lf 17249018089) (lf 7231790286609372577804) (lf 17249018089) (lf 17249018089))) (node (node (lf 1220629) (lf 1135014318951071772) (lf 1220629) (lf 1220629)) (node (lf 12282290327) (lf 927836091707932700) (lf 12282290327) (lf 12282290327)) (node (lf 1876163) (lf 1004411578487455764) (lf 1876163) (lf 1876163)) (node (lf 1056881) (lf 8560172037099036901396) (lf 1056881) (lf 1056881))) (node (node (lf 270359) (lf 981886984287633466) (lf 270359) (lf 270359)) (node (lf 14295801989) (lf 9298086847040151207976) (lf 14295801989) (lf 14295801989)) (node (lf 1117024664621465768) (lf 118760074985514) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3309867) (lf 118758262308900) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 1098986069003108400) (lf 2483134469)) (node (lf 57727649128487) (lf 774711504548462608) (lf 57727649128487) (lf 57727649128487)) (node (lf 133604958691475) (lf 8855401021365870575662) (lf 133604958691475) (lf 133604958691475)) (node (lf 13724936101522781798484) (lf 1099000917913403462) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9731940485) (lf 954852740864573456) (lf 1098986069003206724) (lf 9731940485)) (node (lf 3288670225) (lf 94569274605592) (lf 3288670225) (lf 3288670225)) (node (lf 16846119115) (lf 9298276025712291807322) (lf 16846119115) (lf 16846119115)) (node (lf 16846119099) (lf 846753701128798220) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159251) (lf 107214867365946) (lf 12282159251) (lf 12282159251)) (node (lf 11585104750433446281242) (lf 8855256896282189807644) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7047258149) (lf 860278799299035172) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 747687701318516772) (lf 3326211) (lf 3326211))) (node (node (lf 1564827) (lf 1080977173353726030) (lf 1564827) (lf 1564827)) (node (lf 7047012421) (lf 1008901985586118702) (lf 7047012421) (lf 7047012421)) (node (lf 68727060930661) (lf 115461539381296) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522871) (lf 846767993437683750) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617434119) (lf 3457393) (lf 134154915053616) (lf 2617434119)) (node (lf 10994520702000933650442) (lf 6715398548333900709904) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 134704738771155) (lf 8855446061760190873654) (lf 134704738771155) (lf 134704738771155)) (node (lf 8121147507) (lf 14967046224) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745222795) (lf 13087637528) (lf 972892981521170502) (lf 11745222795)) (node (lf 133603213631667) (lf 819750793317302296) (lf 133603213631667) (lf 133603213631667)) (node (lf 2072789) (lf 738667311078342668) (lf 2072789) (lf 2072789)) (node (lf 16980549821) (lf 6936714443421567451156) (lf 16980549821) (lf 16980549821))) (node (node (lf 85232590957988797898440714) (lf 138550009159804) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8389107741) (lf 8855419025868775440412) (lf 8389107741) (lf 8389107741)) (node (lf 7047274535) (lf 118760074936356) (lf 7047274535) (lf 7047274535)) (node (lf 3408153) (lf 909817289648767012) (lf 3408153) (lf 3408153))) (node (node (lf 6509830161) (lf 1008923977362178134) (lf 6509830161) (lf 6509830161)) (node (lf 129207314800843) (lf 1116994973712973882) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 1044932977064927282) (lf 16175194319) (lf 16175194319)) (node (lf 3227973) (lf 7748515307749944885286) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11275387012) (lf 3187075) (lf 9003056040948131495986) (lf 11275387012)) (node (lf 103915460059301) (lf 9297978747454954586128) (lf 103915460059301) (lf 103915460059301)) (node (lf 1761367) (lf 8265105228598277226574) (lf 1761367) (lf 1761367)) (node (lf 66528440393833) (lf 127557845188703) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1204243) (lf 783715955829489692) (lf 134154915053648) (lf 1204243)) (node (lf 12684927125) (lf 1008926169741606936) (lf 12684927125) (lf 12684927125)) (node (lf 1585320401457250336) (lf 1044912086343999500) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 2056431) (lf 81369229557780) (lf 2056431) (lf 2056431))) (node (node (lf 33537050976269) (lf 837769597188259894) (lf 33537050976269) (lf 33537050976269)) (node (lf 175930450870320) (lf 1116987276863143976) (lf 175930450870320) (lf 175930450870320)) (node (lf 8121032807) (lf 909832139229970470) (lf 8121032807) (lf 8121032807)) (node (lf 3522847) (lf 8560136017098110894116) (lf 3522847) (lf 3522847))) (node (node (lf 1315073083908046852) (lf 1080987066810892384) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 113813078204559) (lf 1080983768879988826) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991999184944) (lf 891820484734795844) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3359055) (lf 846770192460939306) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 882808885621522480) (lf 1138823)) (node (lf 96218610196615) (lf 1116971880478343184) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033618231379) (lf 7822347324439237607470) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 909835989198389318) (lf 16846315731) (lf 16846315731))) (node (node (lf 1155085) (lf 107212047581200) (lf 9003056046445689634876) (lf 1155085)) (node (lf 131403384971431) (lf 9298140877041540218896) (lf 131403384971431) (lf 131403384971431)) (node (lf 1117015867454570708) (lf 8265123247394833252438) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2056315) (lf 6936714439023520940044) (lf 2056315) (lf 2056315))) (node (node (lf 46730922074117) (lf 819747502097350696) (lf 46730922074117) (lf 46730922074117)) (node (lf 1499305) (lf 1008900885000749084) (lf 1499305) (lf 1499305)) (node (lf 1892547) (lf 81370236452884) (lf 1892547) (lf 1892547)) (node (lf 17249050849) (lf 7748542319452104507412) (lf 17249050849) (lf 17249050849))) (node (node (lf 221199) (lf 1080971125435793466) (lf 221199) (lf 221199)) (node (lf 5839118407) (lf 8265105207707556298792) (lf 5839118407) (lf 5839118407)) (node (lf 8255283307) (lf 1098983323848310826) (lf 8255283307) (lf 8255283307)) (node (lf 3178801) (lf 945846088949710884) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 108858899480624) (lf 4630814725)) (node (lf 11342766245) (lf 8264898028930557345808) (lf 11342766245) (lf 11342766245)) (node (lf 8043744303020015894674) (lf 8855446057362144362542) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549875) (lf 118760813355082) (lf 16980549875) (lf 16980549875))) (node (node (lf 11610988677) (lf 981874338628845584) (lf 1044953873959944260) (lf 11610988677)) (node (lf 1466419) (lf 1080956277062172696) (lf 1466419) (lf 1466419)) (node (lf 16980386011) (lf 105012756471820) (lf 16980386011) (lf 16980386011)) (node (lf 68727732019261) (lf 8560172032700990390284) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14429905047) (lf 117659288232022) (lf 14429905047) (lf 14429905047)) (node (lf 102816351084699) (lf 8855274910680699322396) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 860290893927120932) (lf 7852564549) (lf 7852564549)) (node (lf 3260685) (lf 747687703466000420) (lf 3260685) (lf 3260685))) (node (node (lf 1564815) (lf 963886879429279828) (lf 1564815) (lf 1564815)) (node (lf 180326886932550) (lf 837769597792239670) (lf 180326886932550) (lf 180326886932550)) (node (lf 1639378441600868458) (lf 127556167467056) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3522875) (lf 1098969576328527910) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1368199) (lf 3178869) (lf 846774591849726002) (lf 1368199)) (node (lf 102816082665643) (lf 7895990169053459496976) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295916693) (lf 9298113878533520130106) (lf 14295916693) (lf 14295916693)) (node (lf 7986798647) (lf 7248535632) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892968591) (lf 113262784528408) (lf 1098997069622706246) (lf 13892968591)) (node (lf 1466517) (lf 1008901980485435416) (lf 1466517) (lf 1466517)) (node (lf 1135030266031145116) (lf 860285394758287372) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 1056863) (lf 972867689397911572) (lf 1056863) (lf 1056863))) (node (node (lf 14698127515) (lf 954870335063883822) (lf 14698127515) (lf 14698127515)) (node (lf 16980091067) (lf 9298167905236374257692) (lf 16980091067) (lf 16980091067)) (node (lf 6912794663) (lf 1044957720103157796) (lf 6912794663) (lf 6912794663)) (node (lf 3522841) (lf 1044925280483147812) (lf 3522841) (lf 3522841))) (node (node (lf 15100813457) (lf 1135024766928781398) (lf 15100813457) (lf 15100813457)) (node (lf 1663117) (lf 1080977171810222158) (lf 1663117) (lf 1663117)) (node (lf 16040911055) (lf 882810542942093372) (lf 16040911055) (lf 16040911055)) (node (lf 3162439) (lf 972886382303821862) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1006739467) (lf 3416479) (lf 8560172059089269456956) (lf 1006739467)) (node (lf 846771849111306380) (lf 9150422809263519252496) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311441748167) (lf 9298140911126400680014) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693423836756623476) (lf 134154915668084) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 5570256915) (lf 927831143905607708) (lf 1044953874899468370) (lf 5570256915)) (node (lf 1098981675118133396) (lf 1080987063388209176) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 17248821465) (lf 1098955282677751820) (lf 17248821465) (lf 17248821465)) (node (lf 1958111) (lf 81371108605972) (lf 1958111) (lf 1958111))) (node (node (lf 10478020865789331144716) (lf 954870335600754742) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1597507) (lf 7822203205952626606120) (lf 1597507) (lf 1597507)) (node (lf 66528037642281) (lf 118760074952742) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260709) (lf 882795692287361060) (lf 3260709) (lf 3260709))) (node (node (lf 1315106069256880132) (lf 1135030264486920288) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 999912930287337614) (lf 1135030262943416416) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663541480) (lf 1004413780731969604) (lf 140753663541480) (lf 140753663541480)) (node (lf 3211601) (lf 6936777505910978658346) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 155653) (lf 3162451) (lf 891806190077001770) (lf 155653)) (node (lf 1368103) (lf 1135043458626453624) (lf 1368103) (lf 1368103)) (node (lf 7583965263) (lf 7822239238048180518958) (lf 7583965263) (lf 7583965263)) (node (lf 1990771) (lf 945863680263340100) (lf 1990771) (lf 1990771))) (node (node (lf 5033385995) (lf 3408255) (lf 909830484191166524) (lf 5033385995)) (node (lf 103365704188044) (lf 9150512881256066826256) (lf 103365704188044) (lf 103365704188044)) (node (lf 118211661586583) (lf 9298239990318203011150) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130777) (lf 1099005860212703327) (lf 16712130777) (lf 16712130777))) (node (node (lf 14161191059) (lf 963877533110681628) (lf 1099005860212736104) (lf 14161191059)) (node (lf 65424633159703) (lf 7822176177757792567324) (lf 65424633159703) (lf 65424633159703)) (node (lf 942181) (lf 105013292957716) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 972880883537641492) (lf 8658067569) (lf 8658067569))) (node (node (lf 88521223348365) (lf 1135007172595253302) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 9297978760649094119464) (lf 1614019) (lf 1614019)) (node (lf 136905372803301) (lf 860290894329774122) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309863) (lf 9002893903664964468772) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3539291) (lf 103361341259824) (lf 1335435)) (node (lf 8486322024707362447522) (lf 6862891436130552741904) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438002440724053245970) (lf 7896161322331974303790) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306159701) (lf 118760544919622) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1206980094170578948) (lf 783715955024183312) (lf 9002902928456405270596) (lf 1206980094170578948)) (node (lf 1071961176664260750) (lf 9298239956233342550032) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 67626072694859) (lf 9150593984532266614870) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599027) (lf 747674509326467084) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537312389) (lf 1080956280485314600) (lf 10537312389) (lf 10537312389)) (node (lf 1531963) (lf 6862972507520915324956) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 118757188689940) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 1098959680724140052) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 963883580894396494) (lf 1319067) (lf 1319067)) (node (lf 127008023109831) (lf 9298167911833444024360) (lf 127008023109831) (lf 127008023109831)) (node (lf 109412288176133265261412394) (lf 107758515421232) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3227955) (lf 9003056033251550101540) (lf 3227955) (lf 3227955)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 127550328799280) (lf 10000375941)) (node (lf 1384613) (lf 927836090902626320) (lf 1384613) (lf 1384613)) (node (lf 64327135158341) (lf 9298276001523035996206) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114389) (lf 111057922941002) (lf 16712114389) (lf 16712114389))) (node (node (lf 5301739535) (lf 1116999919636250640) (lf 1098986069003436100) (lf 5301739535)) (node (lf 11289920813158002606098) (lf 116559775957016) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1794205) (lf 107764958093380) (lf 1794205) (lf 1794205)) (node (lf 114852675792889672658419772) (lf 118756651696140) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 153933775577110) (lf 123158389948512) (lf 153933775577110) (lf 153933775577110)) (node (lf 9224227824150620029082) (lf 8265096193911231774748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638241445) (lf 891802892548751396) (lf 15638241445) (lf 15638241445)) (node (lf 3457297) (lf 6936741473815424745508) (lf 3457297) (lf 3457297))) (node (node (lf 2214830097) (lf 1008922877850550356) (lf 2214830097) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 1080963977670688822) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584210991) (lf 882810542271004722) (lf 7584210991) (lf 7584210991)) (node (lf 3440961) (lf 7231970444888118886438) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355901063) (lf 3375481) (lf 9002902918560800620594) (lf 13355901063)) (node (lf 102816082649227) (lf 6863008529720864587792) (lf 102816082649227) (lf 102816082649227)) (node (lf 14564368533) (lf 9298167921729048674362) (lf 14564368533) (lf 14564368533)) (node (lf 16712130743) (lf 118761349439570) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035389090457605750796) (lf 138549404860440) (lf 111057922818122) (lf 10035389090457605750796)) (node (lf 16443138197) (lf 981897974504865816) (lf 16443138197) (lf 16443138197)) (node (lf 778319) (lf 909832137485139980) (lf 778319) (lf 778319)) (node (lf 14093889000144529899614) (lf 7748380189865518874644) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 14698373275) (lf 1080959579020197934) (lf 14698373275) (lf 14698373275)) (node (lf 16980091037) (lf 837764099965665320) (lf 16980091037) (lf 16980091037)) (node (lf 16040911047) (lf 860280998456541222) (lf 16040911047) (lf 16040911047)) (node (lf 3490077) (lf 972875387053162532) (lf 3490077) (lf 3490077))) (node (node (lf 352291) (lf 1080983764853276739) (lf 352291) (lf 352291)) (node (lf 61028331806795) (lf 1117009267364134996) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129722695761) (lf 945860937725395004) (lf 62129722695761) (lf 62129722695761)) (node (lf 3490121) (lf 1044926379995037734) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 286739) (lf 3293523) (lf 846774590507466800) (lf 286739)) (node (lf 56628003266567) (lf 783705503086870544) (lf 56628003266567) (lf 56628003266567)) (node (lf 62127843434513) (lf 9297978763947629002798) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255332403) (lf 1044942872669577284) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476770955) (lf 89619861889040) (lf 1044938474622943292) (lf 11476770955)) (node (lf 26941189316623) (lf 8855391997673941401616) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798002144061472918) (lf 8855419056655101018196) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712114409) (lf 6051198665889813790732) (lf 16712114409) (lf 16712114409))) (node (node (lf 14161240211) (lf 1080953531236483100) (lf 14161240211) (lf 14161240211)) (node (lf 1396180759362191382) (lf 783720903631814684) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1892581) (lf 882786897200971796) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 7453367392674450538516) (lf 8658034785) (lf 8658034785))) (node (node (lf 12684861589) (lf 954865386523361338) (lf 12684861589) (lf 12684861589)) (node (lf 1613893) (lf 8265069178910537269288) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465828) (lf 105014769614890) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162411) (lf 891802893421166628) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 118760409694256) (lf 7158066364012550996100)) (node (lf 1384489) (lf 8855139796094808195088) (lf 1384489) (lf 1384489)) (node (lf 133605092925651) (lf 9150539919346505515054) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528306045013) (lf 108864469827654) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 9731940491) (lf 837759150552727568) (lf 118760409792580) (lf 9731940491)) (node (lf 3288719377) (lf 837755296490422296) (lf 3288719377) (lf 3288719377)) (node (lf 14698569931) (lf 9298167939321234718810) (lf 14698569931) (lf 14698569931)) (node (lf 16846315739) (lf 76971183046668) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691192343) (lf 100067102187574) (lf 3691192343) (lf 3691192343)) (node (lf 32439015923739) (lf 8855220867485170778140) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315726437) (lf 105013293449236) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 1098997066267262996) (lf 3285391) (lf 3285391))) (node (node (lf 1826977) (lf 1008919577168183374) (lf 1826977) (lf 1826977)) (node (lf 1035941177349128326) (lf 927837192293302318) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250155) (lf 111057050353712) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 7453250308979743342630) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 3375473) (lf 1098993765584617520) (lf 13221798021)) (node (lf 1400875) (lf 1080958478233501712) (lf 1400875) (lf 1400875)) (node (lf 1531270608053633044) (lf 8265123229802647207990) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16443547861) (lf 122609640030288) (lf 16443547861) (lf 16443547861))) (node (node (lf 9731956871) (lf 92369915805720) (lf 1044943972181082182) (lf 9731956871)) (node (lf 12550824083) (lf 131952938975256) (lf 12550824083) (lf 12550824083)) (node (lf 2072801) (lf 860268902083624972) (lf 2072801) (lf 2072801)) (node (lf 16980598973) (lf 945832894810177548) (lf 16980598973) (lf 16980598973))) (node (node (lf 3959660571) (lf 131954482970736) (lf 3959660571) (lf 3959660571)) (node (lf 4094124061) (lf 8043744272225569259548) (lf 4094124061) (lf 4094124061)) (node (lf 1099005867796758692) (lf 90166329475108) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3293461) (lf 846766893926055972) (lf 3293461) (lf 3293461))) (node (node (lf 270361) (lf 1135023667417153620) (lf 270361) (lf 270361)) (node (lf 15772278987) (lf 954865387127341114) (lf 15772278987) (lf 15772278987)) (node (lf 7449731119) (lf 118760075051058) (lf 7449731119) (lf 7449731119)) (node (lf 3547567) (lf 8560136018197622521894) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92368641507460) (lf 3473785) (lf 1044932977064804402) (lf 92368641507460)) (node (lf 8633859947400709554314) (lf 8264961079325340647440) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295802005) (lf 8265096221399022469198) (lf 14295802005) (lf 14295802005)) (node (lf 16577781943) (lf 1098993770618060882) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956877) (lf 94568940011548) (lf 1098993765584617552) (lf 9731956877)) (node (lf 1351829) (lf 1008922871206674456) (lf 1351829) (lf 1351829)) (node (lf 1827023) (lf 118760074739724) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 972870987932844052) (lf 2105567) (lf 2105567))) (node (node (lf 33537051025429) (lf 1116999921649516590) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564855) (lf 981879288041783336) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 882810541465698342) (lf 15503777959) (lf 15503777959)) (node (lf 3440927) (lf 7453331372673524531236) (lf 3440927) (lf 3440927))) (node (node (lf 1400995) (lf 1117012567442522202) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929465358) (lf 1080981569856733270) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722499121) (lf 105015977803836) (lf 62129722499121) (lf 62129722499121)) (node (lf 3260747) (lf 1044953871946678310) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 118759201587248) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 981863889643962384) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62128917192721) (lf 8855274920576303972398) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662547) (lf 122608700719172) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476885643) (lf 119857706909763) (lf 1044953873423073340) (lf 11476885643)) (node (lf 11142328842871013457934) (lf 8855401004873196158992) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 136904298930391) (lf 9298167936022699835476) (lf 136904298930391) (lf 136904298930391)) (node (lf 17249018073) (lf 666609716033650700) (lf 17249018073) (lf 17249018073))) (node (node (lf 46730922074131) (lf 94569275613224) (lf 46730922074131) (lf 46730922074131)) (node (lf 16577388711) (lf 954857689472204828) (lf 16577388711) (lf 16577388711)) (node (lf 1876131) (lf 909832138022010900) (lf 1876131) (lf 1876131)) (node (lf 1056865) (lf 7748524305053594992660) (lf 1056865) (lf 1056865))) (node (node (lf 270351) (lf 1008908582051905594) (lf 270351) (lf 270351)) (node (lf 15369543813) (lf 8265096200508301541416) (lf 15369543813) (lf 15369543813)) (node (lf 1117024664621449384) (lf 118758665084970) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3326251) (lf 1044925280483409956) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 108857020432432) (lf 4630618117)) (node (lf 57727649128485) (lf 6420223621556246741008) (lf 57727649128485) (lf 57727649128485)) (node (lf 133605361377491) (lf 8265123225404600696878) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028083) (lf 111063492853834) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 95118293082253) (lf 954870333050617872) (lf 972892981386952772) (lf 95118293082253)) (node (lf 7583703081) (lf 783718697226534936) (lf 7583703081) (lf 7583703081)) (node (lf 9224371956382669815962) (lf 9150666047623862812768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 8560136003903971360780) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642899) (lf 113261241720910) (lf 14429642899) (lf 14429642899)) (node (lf 11585104750433446215706) (lf 9297978754052024352796) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 7852630117) (lf 860280998322323492) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 6936723459416915230756) (lf 3350935) (lf 3350935))) (node (node (lf 1237135) (lf 1117005970372755534) (lf 1237135) (lf 1237135)) (node (lf 7047094343) (lf 1080959579624177710) (lf 7047094343) (lf 7047094343)) (node (lf 13429788193594314408036) (lf 115455096930352) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359035) (lf 882796790993518630) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 127550597431344) (lf 4765048839)) (node (lf 10994736881380318601250) (lf 6862972500923845558288) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 119311307530389) (lf 9298239977124063477814) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147495) (lf 127556167467088) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892706443) (lf 95660598911000) (lf 9002956972751445442630) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 837765192095219736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1745053) (lf 860278797688422412) (lf 1745053) (lf 1745053)) (node (lf 1153060609606975676) (lf 7231862348601457147924) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10537361555) (lf 819750800632234030) (lf 10537361555) (lf 10537361555)) (node (lf 1423205656064114716) (lf 9150566931048665137180) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7449927719) (lf 118758262431780) (lf 7449927719) (lf 7449927719)) (node (lf 3424537) (lf 90165322580004) (lf 3424537) (lf 3424537))) (node (node (lf 794657) (lf 1080981569252753494) (lf 794657) (lf 794657)) (node (lf 8634058124478159274122) (lf 1135009372222488634) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 1044957721042681906) (lf 16175194287) (lf 16175194287)) (node (lf 3260741) (lf 882796793678037030) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11275468934) (lf 3219847) (lf 1098976173398786098) (lf 11275468934)) (node (lf 95119232770189) (lf 7600896307069098344464) (lf 95119232770189) (lf 95119232770189)) (node (lf 12617996332616565440534) (lf 8855401038958056620110) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 70926621122665) (lf 127558315868264) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3422724115) (lf 819744752848519196) (lf 127550597431376) (lf 3422724115)) (node (lf 16443220133) (lf 1080983764853276696) (lf 16443220133) (lf 16443220133)) (node (lf 1585337444088922144) (lf 105012756578316) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056383) (lf 945837291111579668) (lf 2056383) (lf 2056383))) (node (node (lf 85835946946058649289785356) (lf 927841589735833654) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 175930450870304) (lf 1135001675372658728) (lf 175930450870304) (lf 175930450870304)) (node (lf 7047274537) (lf 105014501179430) (lf 7047274537) (lf 7047274537)) (node (lf 3178789) (lf 846766897147379748) (lf 3178789) (lf 3178789))) (node (node (lf 1315106069458231330) (lf 1080987068958376032) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 131405532717199) (lf 1117012565899018330) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991998988336) (lf 1004411581708681284) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3440975) (lf 882798990016774186) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 891816085010481200) (lf 1204359)) (node (lf 127005338443943) (lf 1134986279256260624) (lf 127005338443943) (lf 127005338443943)) (node (lf 63228026200147) (lf 8265069182209072152622) (lf 63228026200147) (lf 63228026200147)) (node (lf 16309182643) (lf 909835982755938374) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944059559941) (lf 734172510832263184) (lf 891820483728162884) (lf 15944059559941)) (node (lf 131403384971407) (lf 8855446040869469945872) (lf 131403384971407) (lf 131403384971407)) (node (lf 136354006221012) (lf 8855419057754612645974) (lf 136354006221012) (lf 136354006221012)) (node (lf 8389615723) (lf 7231862344203410636812) (lf 8389615723) (lf 8389615723))) (node (node (lf 10182728842672787832836) (lf 837761900606865448) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 2039991) (lf 1080958479038808092) (lf 2039991) (lf 2039991)) (node (lf 1892515) (lf 122605479264276) (lf 1892515) (lf 1892515)) (node (lf 17249018097) (lf 945837291111841812) (lf 17249018097) (lf 17249018097))) (node (node (lf 778267) (lf 1135009371618508858) (lf 778267) (lf 778267)) (node (lf 6912860231) (lf 8265123222106065813544) (lf 6912860231) (lf 6912860231)) (node (lf 7315742795) (lf 105015306240048) (lf 7315742795) (lf 7315742795)) (node (lf 3211569) (lf 1044953871812460580) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1155205) (lf 3211625) (lf 111056043720752) (lf 1155205)) (node (lf 11342766245) (lf 8855193839290336739344) (lf 11342766245) (lf 11342766245)) (node (lf 8929188018558074372242) (lf 9150593962542034059310) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662549) (lf 118760812568650) (lf 16443662549) (lf 16443662549))) (node (node (lf 11611119757) (lf 981891930814890000) (lf 118760410021956) (lf 11611119757)) (node (lf 32439284424723) (lf 95669054717976) (lf 32439284424723) (lf 32439284424723)) (node (lf 15101288605) (lf 105013293342740) (lf 15101288605) (lf 15101288605)) (node (lf 70926889558125) (lf 882782500026875916) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1261025489527685140) (lf 119858311487578) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 138001260109995) (lf 9150422815860589019164) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564517) (lf 846766896274964516) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 972868789983297572) (lf 3293453) (lf 3293453))) (node (node (lf 1826959) (lf 963886881576763476) (lf 1826959) (lf 1826959)) (node (lf 180326886932548) (lf 927841590339813430) (lf 180326886932548) (lf 180326886932548)) (node (lf 1639378441399517284) (lf 12818677808) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3277117) (lf 6936777503711955402790) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1630343) (lf 3228021) (lf 972885283597484082) (lf 1630343)) (node (lf 96218878664843) (lf 8264925050528321617936) (lf 96218878664843) (lf 96218878664843)) (node (lf 117112149942421) (lf 8265105217603160948794) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 134153237332048) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 116561319460888) (lf 1044943972449714246) (lf 1187857)) (node (lf 2007219) (lf 1080959575597105176) (lf 2007219) (lf 2007219)) (node (lf 1826911) (lf 860290892316508172) (lf 1826911) (lf 1826911)) (node (lf 1007735) (lf 738671709997269012) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 963865988708352046) (lf 12550627475) (lf 12550627475)) (node (lf 103916399599773) (lf 9150666010240467468316) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040927463) (lf 105014367191076) (lf 16040927463) (lf 16040927463)) (node (lf 3277083) (lf 90167201628196) (lf 3277083) (lf 3277083))) (node (node (lf 123156108116112) (lf 1008926174237950042) (lf 123156108116112) (lf 123156108116112)) (node (lf 1613965) (lf 1117005968829251662) (lf 1613965) (lf 1613965)) (node (lf 16040911023) (lf 882808887433527356) (lf 16040911023) (lf 16040911023)) (node (lf 3342663) (lf 7748542329347709157414) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2885787659) (lf 3441021) (lf 882808888305942588) (lf 2885787659)) (node (lf 103365704237220) (lf 9297996761853464100880) (lf 103365704237220) (lf 103365704237220)) (node (lf 119311441748119) (lf 8855446074954330406990) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693419988264583272) (lf 134154915053663) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5570453523) (lf 927848736091652124) (lf 1098997070428012626) (lf 5570453523)) (node (lf 1499191) (lf 774711505353768988) (lf 1499191) (lf 1499191)) (node (lf 15101272225) (lf 860277698713649172) (lf 15101272225) (lf 15101272225)) (node (lf 1958079) (lf 1098959680723877908) (lf 1958079) (lf 1958079))) (node (node (lf 10478020867438799912972) (lf 981884785264377910) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 565315) (lf 8264925063722461151272) (lf 565315) (lf 565315)) (node (lf 7584161833) (lf 1044940128051331110) (lf 7584161833) (lf 7584161833)) (node (lf 3309861) (lf 7748515306650433257508) (lf 3309861) (lf 3309861))) (node (node (lf 11611218085) (lf 1117024662070427760) (lf 11611218085) (lf 11611218085)) (node (lf 1071978770998050958) (lf 1117024660526923888) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175186152) (lf 107764957970500) (lf 16175186152) (lf 16175186152)) (node (lf 3244369) (lf 9002812842170206535722) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 286725) (lf 3195219) (lf 118758664962090) (lf 286725)) (node (lf 30239724216359) (lf 702640708586242064) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465169) (lf 8264961095818015064110) (lf 5436465169) (lf 5436465169)) (node (lf 7852679251) (lf 118760410701892) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033517067) (lf 3441023) (lf 972888582803505212) (lf 5033517067)) (node (lf 1433647) (lf 9298086833846011674640) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571270) (lf 8043744303011894837332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283609) (lf 1099005867393450088) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12013723795) (lf 981874339434151964) (lf 12013723795) (lf 12013723795)) (node (lf 1396146124410372118) (lf 8264898035527627112476) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 876647) (lf 860285395295158292) (lf 876647) (lf 876647)) (node (lf 8658067553) (lf 8560136008302017871892) (lf 8658067553) (lf 8658067553))) (node (node (lf 10805813397) (lf 1135014320695902262) (lf 10805813397) (lf 10805813397)) (node (lf 1630403) (lf 7822257249148155150376) (lf 1630403) (lf 1630403)) (node (lf 132506789388457) (lf 882810541734133802) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326247) (lf 891802891542118436) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3318163) (lf 891820483057057840) (lf 1597579)) (node (lf 8486285992611741450374) (lf 7822122127965194256400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102158438020455122562727954) (lf 8043735274921919152174) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329415253) (lf 118760544133190) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1206980094371930116) (lf 878297594512916496) (lf 909834882237677636) (lf 1206980094371930116)) (node (lf 1071961176664227982) (lf 9298275985030361579536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12765696389844703002698) (lf 9298167937122211463254) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16980599019) (lf 846753699786522636) (lf 16980599019) (lf 16980599019))) (node (node (lf 954848892909928580) (lf 1134999476013858856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33539064487979) (lf 7600842270470639566876) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990819) (lf 1044940126843371540) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 972892978165727252) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 963883583041880142) (lf 1319063) (lf 1319063)) (node (lf 118211393151111) (lf 9298239969427482083368) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943819) (lf 122608700391472) (lf 16040943819) (lf 16040943819)) (node (lf 3277107) (lf 1098968476817391652) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11074117765) (lf 3309933) (lf 7248412720) (lf 11074117765)) (node (lf 15637749925) (lf 954857688666898448) (lf 15637749925) (lf 15637749925)) (node (lf 46734814781461) (lf 8265069186607118663734) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461525) (lf 1098989367538212938) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3154239499) (lf 1134996725959720976) (lf 7748542346939895201862) (lf 3154239499)) (node (lf 11289920815357025861650) (lf 117659287601176) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1843413) (lf 115461539487826) (lf 1843413) (lf 1843413)) (node (lf 14020102025499227619388) (lf 1044912086343876620) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 153933775577108) (lf 131952938975267) (lf 153933775577108) (lf 153933775577108)) (node (lf 9224227824150619963546) (lf 8855392004271011168284) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443547845) (lf 909832139095752740) (lf 16443547845) (lf 16443547845)) (node (lf 3490065) (lf 765702101975515172) (lf 3490065) (lf 3490065))) (node (node (lf 270365) (lf 1080980469741125716) (lf 270365) (lf 270365)) (node (lf 12175328519691862294538) (lf 1116992774689718326) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449960527) (lf 105015306485810) (lf 7449960527) (lf 7449960527)) (node (lf 3473729) (lf 7453331373773036159014) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13356032135) (lf 3408249) (lf 909824986633027634) (lf 13356032135)) (node (lf 129205167055019) (lf 7600878292670588829712) (lf 129205167055019) (lf 129205167055019)) (node (lf 134704738771141) (lf 9150666026733141884986) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880279) (lf 1044950569250971730) (lf 16577880279) (lf 16577880279))) (node (node (lf 82209907429036952849072140) (lf 138551552344088) (lf 1098989367538090058) (lf 82209907429036952849072140)) (node (lf 1548453) (lf 1008919572671741976) (lf 1548453) (lf 1548453)) (node (lf 1843423) (lf 909804096918732812) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 972868788909555732) (lf 2105595) (lf 2105595))) (node (node (lf 8043618171440365453450) (lf 1116988373152940067) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905906333) (lf 927836092513239080) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040911015) (lf 105014500917286) (lf 16040911015) (lf 16040911015)) (node (lf 3522845) (lf 801730900873592868) (lf 3522845) (lf 3522845))) (node (node (lf 417827) (lf 1080983770423492698) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 1135023665873649748) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722695729) (lf 945859282216828988) (lf 62129722695729) (lf 62129722695729)) (node (lf 3162443) (lf 91266713518118) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 882803388063301680) (lf 77978150488493595035746308)) (node (lf 56628540137479) (lf 819734300642705424) (lf 56628540137479) (lf 56628540137479)) (node (lf 7584096337) (lf 7822257252446690033710) (lf 7584096337) (lf 7584096337)) (node (lf 7718199347) (lf 1044957722250641476) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624254603) (lf 95668450910254) (lf 103361341423676) (lf 13624254603)) (node (lf 61026184060967) (lf 9298113855443775946768) (lf 61026184060967) (lf 61026184060967)) (node (lf 9076798001593970114710) (lf 9150566961834990714964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114393) (lf 666609713886167052) (lf 16712114393) (lf 16712114393))) (node (node (lf 14161436819) (lf 1116999920441557020) (lf 14161436819) (lf 14161436819)) (node (lf 12282388647) (lf 819749700650844188) (lf 12282388647) (lf 12282388647)) (node (lf 1925349) (lf 891817739512496148) (lf 1925349) (lf 1925349)) (node (lf 1056889) (lf 882786896194338836) (lf 1056889) (lf 1056889))) (node (node (lf 6936696433977169445004) (lf 954870335869190202) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11953940565910645915652) (lf 8855364989270316662824) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1080992019110461608) (lf 93464864358442) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3244331) (lf 9002902910864219226148) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3473761) (lf 1044942872669356080) (lf 1089541)) (node (lf 26940786663461) (lf 9150287701274697891856) (lf 26940786663461) (lf 26940786663461)) (node (lf 118211795902611) (lf 9298113871936450363438) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936103172250681444) (lf 108858899685446) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11610988683) (lf 878304191582781456) (lf 1044942872669454404) (lf 11610988683)) (node (lf 7583703087) (lf 981870486713761816) (lf 7583703087) (lf 7583703087)) (node (lf 16846119123) (lf 9150666044325327929434) (lf 16846119123) (lf 16846119123)) (node (lf 16846315707) (lf 118756651433996) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838675991) (lf 107214598930486) (lf 5838675991) (lf 5838675991)) (node (lf 67623924949035) (lf 9150368772665060474908) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852597349) (lf 1098983322371915796) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 1044916484659019796) (lf 3293443) (lf 3293443))) (node (node (lf 1269911) (lf 1008919579315667022) (lf 1269911) (lf 1269911)) (node (lf 1035945575395639430) (lf 954858790057574446) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 12818448432) (lf 15772246187) (lf 15772246187)) (node (lf 3424567) (lf 765703201487142950) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3408241) (lf 127557845188656) (lf 1105927)) (node (lf 32438747488267) (lf 1116987275252531216) (lf 32438747488267) (lf 32438747488267)) (node (lf 14564368595) (lf 8855419040162426601526) (lf 14564368595) (lf 14564368595)) (node (lf 9298276040563618513108) (lf 14497079376) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11745239183) (lf 11544059928) (lf 108858899562566) (lf 11745239183)) (node (lf 16308986035) (lf 136350985551896) (lf 16308986035) (lf 16308986035)) (node (lf 1843357) (lf 666609717040283660) (lf 1843357) (lf 1843357)) (node (lf 17249050869) (lf 1044953870201847820) (lf 17249050869) (lf 17249050869))) (node (node (lf 6107144219) (lf 136350985904248) (lf 6107144219) (lf 6107144219)) (node (lf 8389107771) (lf 8265105201110486532124) (lf 8389107771) (lf 8389107771)) (node (lf 1892455) (lf 945860936114782244) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 882795691481890852) (lf 3326229) (lf 3326229))) (node (node (lf 6509830169) (lf 981902379597906006) (lf 6509830169) (lf 6509830169)) (node (lf 13893197963) (lf 1008908582655885370) (lf 13893197963) (lf 13893197963)) (node (lf 16175194347) (lf 118759201955890) (lf 16175194347) (lf 16175194347)) (node (lf 3178821) (lf 9002857875967457067046) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9664774276) (lf 3506553) (lf 97863783284786) (lf 9664774276)) (node (lf 8633913990596238000266) (lf 8855256889685120040976) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134704470204565) (lf 8855392031758801862734) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 1098993765584724050) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715085) (lf 94568469520412) (lf 127557845188688) (lf 10805715085)) (node (lf 2007205) (lf 981902372551442456) (lf 2007205) (lf 2007205)) (node (lf 1843297) (lf 118756651819020) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 846758097833033748) (lf 2105535) (lf 2105535))) (node (node (lf 18143888187405) (lf 1135002774548742190) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564847) (lf 1008900885806055464) (lf 1564847) (lf 1564847)) (node (lf 9076870068535266164902) (lf 882796792805621798) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473695) (lf 846766895268331556) (lf 3473695) (lf 3473695))) (node (node (lf 1466531) (lf 1135026963804553306) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929432590) (lf 1135024765385277526) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129454063665) (lf 1098983325056270396) (lf 62129454063665) (lf 62129454063665)) (node (lf 3293515) (lf 1044926380263669798) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 1044932977064558640) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 1008885487810838544) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12396716473473078771728) (lf 9150422825756193669166) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16443662515) (lf 1098986074036666436) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624369291) (lf 138551552344099) (lf 118759873151036) (lf 13624369291)) (node (lf 11142328842871013425166) (lf 8265123208911926280208) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 136904298930389) (lf 9298239993616737894484) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712016089) (lf 972858892767887372) (lf 16712016089) (lf 16712016089))) (node (node (lf 15944596496389) (lf 107213927809064) (lf 15944596496389) (lf 15944596496389)) (node (lf 100617327796375) (lf 963864888726962204) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925351) (lf 909808494965243924) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 9002902902068126203924) (lf 17249050873) (lf 17249050873))) (node (node (lf 778273) (lf 1008913531397734458) (lf 778273) (lf 778273)) (node (lf 1026937276495052932) (lf 8855392010868080934952) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 1044940128319766570) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 90167201890340) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483200005) (lf 3162467) (lf 118760543928368) (lf 2483200005)) (node (lf 1333122667058085924) (lf 7600815242275805528080) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 133605092909203) (lf 9150566940944269787182) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641320661) (lf 111057050402890) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10537279629) (lf 963859940119330832) (lf 8560235113882099269700) (lf 10537279629)) (node (lf 7583703057) (lf 927833887449874456) (lf 7583703057) (lf 7583703057)) (node (lf 15101288661) (lf 9298240000213807661152) (lf 15101288661) (lf 15101288661)) (node (lf 2072701) (lf 882782498147827724) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 116559776604244) (lf 12282159239) (lf 12282159239)) (node (lf 103916399583387) (lf 7822257242551085383708) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315693637) (lf 105014366699556) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 7231871364596804927524) (lf 3178765) (lf 3178765))) (node (node (lf 1564823) (lf 1135020366734786638) (lf 1564823) (lf 1564823)) (node (lf 7047094341) (lf 1116988376643207214) (lf 7047094341) (lf 7047094341)) (node (lf 13429788193594314408036) (lf 14497079344) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391803) (lf 91264834207782) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1171591) (lf 3506545) (lf 1099005860212703280) (lf 1171591)) (node (lf 10994736874783047434250) (lf 7600842263873569800208) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14295916741) (lf 8265069188806141919290) (lf 14295916741) (lf 14295916741)) (node (lf 8121147479) (lf 127550328922192) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222791) (lf 95668450738200) (lf 1044953874094161990) (lf 11745222791)) (node (lf 1548467) (lf 927837185984806936) (lf 1548467) (lf 1548467)) (node (lf 16980287645) (lf 860280996711710732) (lf 16980287645) (lf 16980287645)) (node (lf 1056887) (lf 738671708118220820) (lf 1056887) (lf 1056887))) (node (node (lf 10537361547) (lf 837765199141748782) (lf 10537361547) (lf 10537361547)) (node (lf 12685107373) (lf 9298140883638609985564) (lf 12685107373) (lf 12685107373)) (node (lf 7986798663) (lf 1044940127917113380) (lf 7986798663) (lf 7986798663)) (node (lf 3473689) (lf 945846087204601892) (lf 3473689) (lf 3473689))) (node (node (lf 10805813393) (lf 1080981571400237142) (lf 10805813393) (lf 10805813393)) (node (lf 1663173) (lf 954876382243618894) (lf 1663173) (lf 1663173)) (node (lf 16040943823) (lf 105015306715186) (lf 16040943823) (lf 16040943823)) (node (lf 3293509) (lf 9002893904764476096550) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11275468932) (lf 3375485) (lf 7305793462074738245692) (lf 11275468932)) (node (lf 103915460059277) (lf 8264979093723850162192) (lf 103915460059277) (lf 103915460059277)) (node (lf 12618104422856248672278) (lf 8265123242996786741326) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515496) (lf 14497079404) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5570207763) (lf 878301993364799516) (lf 1099005860212703312) (lf 5570207763)) (node (lf 16443220117) (lf 1117012562409111576) (lf 16443220117) (lf 16443220117)) (node (lf 12987084341976450596896) (lf 76973062479884) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2023663) (lf 118757188304916) (lf 2023663) (lf 2023663))) (node (node (lf 10478020867438799962132) (lf 927848737836482614) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1441222253529661472) (lf 6715398561528040243240) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 8121032805) (lf 91265841102886) (lf 8121032805) (lf 8121032805)) (node (lf 3195173) (lf 9002857874867945439268) (lf 3195173) (lf 3195173))) (node (node (lf 10773348921001831055364) (lf 1117015865977405536) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532684431) (lf 1080987067414872160) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991730552880) (lf 909834889686761540) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3457359) (lf 93463857463338) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 103359462211632) (lf 1335431)) (node (lf 100617059360903) (lf 774704907478597648) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033618214931) (lf 8855364992568851546158) (lf 50033618214931) (lf 50033618214931)) (node (lf 9224480056519836713138) (lf 108858027147334) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887580933094851559428) (lf 756694357259911184) (lf 7748524331441874059332) (lf 9887580933094851559428)) (node (lf 131403384938639) (lf 9150593946049359642640) (lf 131403384938639) (lf 131403384938639)) (node (lf 136354476007638) (lf 9150566962934502342742) (lf 136354476007638) (lf 136354476007638)) (node (lf 8389615707) (lf 738667310071709708) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182981044251920580612) (lf 963862690173468712) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711606441) (lf 1116987276057837596) (lf 16711606441) (lf 16711606441)) (node (lf 1990891) (lf 945860935041040404) (lf 1990891) (lf 1990891)) (node (lf 17249018081) (lf 118757188567060) (lf 17249018081) (lf 17249018081))) (node (node (lf 188431) (lf 1135014320964337722) (lf 188431) (lf 188431)) (node (lf 5302181895) (lf 9150566937645734903848) (lf 5302181895) (lf 5302181895)) (node (lf 7315742763) (lf 105015977410608) (lf 7315742763) (lf 7315742763)) (node (lf 3244337) (lf 118758262538276) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1220741) (lf 3391851) (lf 118760812396592) (lf 1220741)) (node (lf 1384615) (lf 783720902826508304) (lf 1384615) (lf 1384615)) (node (lf 8929206032956583854226) (lf 9298167915131978907694) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028069) (lf 1044946177043005514) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6346382602072256233604) (lf 1008895936393117712) (lf 1098997069488488516) (lf 6346382602072256233604)) (node (lf 63225878470707) (lf 100067101294616) (lf 63225878470707) (lf 63225878470707)) (node (lf 1794261) (lf 105014367084580) (lf 1794261) (lf 1794261)) (node (lf 70926889492541) (lf 891789697402585100) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1261025489527685140) (lf 123156845821987) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 138001260044443) (lf 8043708243428550230044) (lf 138001260044443) (lf 138001260044443)) (node (lf 6778560549) (lf 882810541331480612) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 747687705345048612) (lf 3326221) (lf 3326221))) (node (node (lf 8191210140627507527822) (lf 981901277938794580) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 954863188104085558) (lf 1663051) (lf 1663051)) (node (lf 1639378441600868452) (lf 7248535600) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3350935) (lf 7453286337776762372134) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3277173) (lf 8560172053591711318066) (lf 11208351879)) (node (lf 129204361732267) (lf 8855220860888101011472) (lf 129204361732267) (lf 129204361732267)) (node (lf 134704470319253) (lf 8265123232001670463546) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130803) (lf 134148203995216) (lf 16712130803) (lf 16712130803))) (node (node (lf 44533509398541) (lf 123156241842200) (lf 9003056051943247773766) (lf 44533509398541)) (node (lf 12685041813) (lf 1116988373152940056) (lf 12685041813) (lf 12685041813)) (node (lf 794719) (lf 882810539720867852) (lf 794719) (lf 794719)) (node (lf 1007711) (lf 747678905225494548) (lf 1007711) (lf 1007711))) (node (node (lf 14698111123) (lf 981880387217866798) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021037) (lf 9298239962830412316700) (lf 139100906021037) (lf 139100906021037)) (node (lf 16577798375) (lf 90167202013220) (lf 16577798375) (lf 16577798375)) (node (lf 3375389) (lf 1098968476816900132) (lf 3375389) (lf 3375389))) (node (node (lf 1335331) (lf 1008926176385433690) (lf 1335331) (lf 1335331)) (node (lf 13557596300) (lf 1135020367338766414) (lf 13557596300) (lf 13557596300)) (node (lf 16040714415) (lf 909832140706365500) (lf 16040714415) (lf 16040714415)) (node (lf 3375433) (lf 909818391442309158) (lf 3375433) (lf 3375433)))) (node (node (node (lf 5033271307) (lf 3539325) (lf 891816085681651772) (lf 5033271307)) (node (lf 95119165653132) (lf 7822347307946563190800) (lf 95119165653132) (lf 95119165653132)) (node (lf 135804250415303) (lf 9150593980134220103758) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693423836756623464) (lf 127556167499880) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 10134659219) (lf 954852741669879836) (lf 9003056058540317540434) (lf 10134659219)) (node (lf 30239992635415) (lf 6420223628153316507676) (lf 30239992635415) (lf 30239992635415)) (node (lf 17248821409) (lf 738671709124853780) (lf 17248821409) (lf 17248821409)) (node (lf 9445859000902036996286) (lf 7231970434992514236436) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86322065875085) (lf 1008906383028650038) (lf 86322065875085) (lf 86322065875085)) (node (lf 581699) (lf 8855220874082240544808) (lf 581699) (lf 581699)) (node (lf 8121032745) (lf 105014501408806) (lf 8121032745) (lf 8121032745)) (node (lf 3326245) (lf 972885282657959972) (lf 3326245) (lf 3326245))) (node (node (lf 15369314469) (lf 1135039058432458864) (lf 15369314469) (lf 15369314469)) (node (lf 1071978770998018190) (lf 1135039059036438640) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17181843694) (lf 107758515519556) (lf 17181843694) (lf 17181843694)) (node (lf 3260753) (lf 846770193803214890) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 90119) (lf 3227987) (lf 1044928579018293290) (lf 90119)) (node (lf 30239724199943) (lf 756683904919994384) (lf 30239724199943) (lf 30239724199943)) (node (lf 62128917192783) (lf 8855256906177794457646) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852679219) (lf 118760409915460) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 3506559) (lf 8560199080687033729084) (lf 9597722763)) (node (lf 26941189349415) (lf 8043735258429244735504) (lf 26941189349415) (lf 26941189349415)) (node (lf 8191327264458147414166) (lf 8265105231896812109908) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249018101) (lf 134153237332076) (lf 17249018101) (lf 17249018101))) (node (node (lf 14161207443) (lf 1008895937198424092) (lf 14161207443) (lf 14161207443)) (node (lf 1396180759362289702) (lf 8855193845887406506012) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 942187) (lf 860290892853379092) (lf 942187) (lf 942187)) (node (lf 1056893) (lf 846758101054357524) (lf 1056893) (lf 1056893))) (node (node (lf 103914654638221) (lf 927843788759089210) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663171) (lf 9297996775047603634216) (lf 1663171) (lf 1663171)) (node (lf 136904835899561) (lf 891817740988891178) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424553) (lf 972886382169604132) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1335443) (lf 3375457) (lf 107757508788272) (lf 1335443)) (node (lf 8486322021408760414342) (lf 8043483056850111528976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438020456222074355730) (lf 8265096203806836424750) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867109) (lf 122610043633734) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 86321394720907) (lf 819744752043212816) (lf 7748542345840383574084) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 94568469200920) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12765696389844703002650) (lf 8855446081551400173658) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980599003) (lf 882782497342357516) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 95669055676462) (lf 1237015) (lf 1237015)) (node (lf 67624059232307) (lf 7822203199355556839452) (lf 67624059232307) (lf 67624059232307)) (node (lf 8929278100447367282850) (lf 1044916484390510612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 8560235087493820203028) (lf 3219847) (lf 3219847))) (node (node (lf 1319055) (lf 981897979403911246) (lf 1319055) (lf 1319055)) (node (lf 1035945575865442498) (lf 819750801236213806) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943787) (lf 108864469516336) (lf 16040943787) (lf 16040943787)) (node (lf 3309875) (lf 765703199339659302) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221601413) (lf 3342701) (lf 134148203872304) (lf 13221601413)) (node (lf 15637749925) (lf 963864887921655824) (lf 15637749925) (lf 15637749925)) (node (lf 64327135158293) (lf 8855364996966898057270) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549861) (lf 115461539381328) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301985295) (lf 1135014318145765392) (lf 9002920943954426413126) (lf 5301985295)) (node (lf 12550856883) (lf 119858310889496) (lf 12550856883) (lf 12550856883)) (node (lf 16980386005) (lf 14497079391) (lf 16980386005) (lf 16980386005)) (node (lf 14020102025499227553852) (lf 76973062357004) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1269787) (lf 131952939393136) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 9150539909450900865052) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547813) (lf 909817291058266148) (lf 16443547813) (lf 16443547813)) (node (lf 3178773) (lf 765702103854563364) (lf 3178773) (lf 3178773))) (node (node (lf 6509830173) (lf 1080980471888609364) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 1135007173199233078) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449927759) (lf 97862910869554) (lf 7449927759) (lf 7449927759)) (node (lf 3506497) (lf 846767994779959334) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11342585991) (lf 3424633) (lf 9002920932959310135346) (lf 11342585991)) (node (lf 6862972516324592599178) (lf 7822239221555506102288) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311307415701) (lf 9298239979323086733370) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880247) (lf 1044957723190165586) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035389090458612408334) (lf 756694358065217564) (lf 1044953874362597450) (lf 10035389090458612408334)) (node (lf 1548437) (lf 1080977167783411736) (lf 1548437) (lf 1548437)) (node (lf 1827035) (lf 76972189941772) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 747678909252026388) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 1116988376039227438) (lf 1286173) (lf 1286173)) (node (lf 1135011022429847708) (lf 954857690277511208) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16577781959) (lf 860285396503117862) (lf 16577781959) (lf 16577781959)) (node (lf 3359007) (lf 9002812838871671652388) (lf 3359007) (lf 3359007))) (node (node (lf 1351843) (lf 1117012562409111587) (lf 1351843) (lf 1351843)) (node (lf 61028197556239) (lf 981902378054402134) (lf 61028197556239) (lf 61028197556239)) (node (lf 70926084186193) (lf 118760075132988) (lf 70926084186193) (lf 70926084186193)) (node (lf 3195211) (lf 1098969576328790054) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 97861903990832) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 837748699420622864) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6510223377) (lf 7896044228741662457902) (lf 6510223377) (lf 6510223377)) (node (lf 16577896691) (lf 107764958199876) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476787339) (lf 116561319460899) (lf 1098981670956695612) (lf 11476787339)) (node (lf 25841409253391) (lf 8043744265628499492880) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709622509781) (lf 8855446078252865290324) (lf 123709622509781) (lf 123709622509781)) (node (lf 141303956185305) (lf 6936642381429482881036) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 7748434236364146507923) (lf 1134996726765027356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388631) (lf 837764099160358940) (lf 12282388631) (lf 12282388631)) (node (lf 1990885) (lf 891794096455729172) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 972885281584218132) (lf 8657969249) (lf 8657969249))) (node (node (lf 270363) (lf 963872585778118714) (lf 270363) (lf 270363)) (node (lf 15369674949) (lf 9150512894450206359592) (lf 15369674949) (lf 15369674949)) (node (lf 1117020816129425576) (lf 945860936517435434) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260715) (lf 909817290051633188) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 107759387836464) (lf 1409392645)) (node (lf 57727112241189) (lf 9297861653864642740240) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361361107) (lf 8043744282121173909550) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724918087124272316500) (lf 1098987168514957382) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 86321394720901) (lf 927831143100301328) (lf 107759387934788) (lf 86321394720901)) (node (lf 62125695688721) (lf 1008892084880637976) (lf 62125695688721) (lf 62125695688721)) (node (lf 14698569883) (lf 9298239996915272777818) (lf 14698569883) (lf 14698569883)) (node (lf 16846250203) (lf 76973062094860) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 102266125443130) (lf 5838921751) (lf 5838921751)) (node (lf 67623924949019) (lf 9297942725255005323292) (lf 67623924949019) (lf 67623924949019)) (node (lf 7047258181) (lf 1098959680724262932) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 9003056024455457079316) (lf 3318163) (lf 3318163))) (node (node (lf 1269903) (lf 1080977171206242382) (lf 1269903) (lf 1269903)) (node (lf 5436399685) (lf 963865989312331822) (lf 5436399685) (lf 5436399685)) (node (lf 68727060930667) (lf 6375997488) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506487) (lf 801731996492890150) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617368583) (lf 3441009) (lf 14496399408) (lf 2617368583)) (node (lf 58827831894059) (lf 1135001673762045968) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311307530437) (lf 9150566945342316298294) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 14496292944) (lf 2023543) (lf 2023543))) (node (node (lf 13892722831) (lf 11543273496) (lf 1098987168514834502) (lf 13892722831)) (node (lf 102816619585683) (lf 138550008840216) (lf 102816619585683) (lf 102816619585683)) (node (lf 16980385949) (lf 860277698176778252) (lf 16980385949) (lf 16980385949)) (node (lf 17249050813) (lf 738671705970737172) (lf 17249050813) (lf 17249050813))) (node (node (lf 6107389979) (lf 136352529481848) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 8265123215508996046876) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 945846088077295652) (lf 7047274567) (lf 7047274567)) (node (lf 3375385) (lf 891802890870849572) (lf 3375385) (lf 3375385))) (node (node (lf 270353) (lf 1008923975214694486) (lf 270353) (lf 270353)) (node (lf 15772377291) (lf 1080966176693944378) (lf 15772377291) (lf 15772377291)) (node (lf 16175194343) (lf 1044940128856637490) (lf 16175194343) (lf 16175194343)) (node (lf 3195205) (lf 882796791798988838) (lf 3195205) (lf 3195205)))) (node (node (node (lf 92368641507460) (lf 3539321) (lf 1098976173398556722) (lf 92368641507460)) (node (lf 8633913991695749628042) (lf 9150404794865009737744) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9002984002601856041108) (lf 8043744299713359953998) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2039929) (lf 127557845901416) (lf 2039929) (lf 2039929))) (node (node (lf 87970662170764) (lf 107213927710748) (lf 14496399440) (lf 87970662170764)) (node (lf 2007189) (lf 1008923970718318616) (lf 2007189) (lf 2007189)) (node (lf 1585337444088922192) (lf 1044940126306500620) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 2056439) (lf 882786895388868628) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477269) (lf 1135014320159031342) (lf 33537319477269) (lf 33537319477269)) (node (lf 175925887369248) (lf 1080958479844114472) (lf 175925887369248) (lf 175925887369248)) (node (lf 1908841) (lf 891817740720455718) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 972880884611383332) (lf 3490079) (lf 3490079))) (node (node (lf 1351717) (lf 1135026965952036954) (lf 1351717) (lf 1351717)) (node (lf 131405532717255) (lf 1008926174841929818) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991999184976) (lf 891820491177246788) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3342667) (lf 1098969576329019430) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1098976173398310960) (lf 1597573)) (node (lf 100617059377319) (lf 1080943082922508304) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728595) (lf 9297996778346138517550) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 1098986069003329604) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624500363) (lf 89619861536784) (lf 1044938474891575356) (lf 13624500363)) (node (lf 96218744414351) (lf 9150566924451595370512) (lf 96218744414351) (lf 96218744414351)) (node (lf 123159866687700) (lf 9298276022413756923988) (lf 123159866687700) (lf 123159866687700)) (node (lf 9445854497302812360920) (lf 738667307924226060) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 46731190542357) (lf 783718705078321192) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 981879287236476956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990887) (lf 105013293219860) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 909808493958610964) (lf 17249050865) (lf 17249050865))) (node (node (lf 221207) (lf 1080966176089964602) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 9298113868637915480104) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 105014769844266) (lf 7449976939) (lf 7449976939)) (node (lf 3506479) (lf 1098968476817162276) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 1044943972181000240) (lf 4630683653)) (node (lf 1333122667527872550) (lf 7822176171160722800656) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 8929206034056162730178) (lf 9298140893534214635566) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114419) (lf 945866978798223434) (lf 16712114419) (lf 16712114419))) (node (node (lf 11611021453) (lf 963877532305375248) (lf 9002956971651933814852) (lf 11611021453)) (node (lf 11216124826914795094032) (lf 1008898681950502936) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1843419) (lf 9298276037806919712880) (lf 1843419) (lf 1843419)) (node (lf 68727732084845) (lf 972885281047347212) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429642887) (lf 116561320181844) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393259) (lf 8264979100320919928860) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315693605) (lf 860285396368900132) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 7453232293481722200100) (lf 3244301) (lf 3244301))) (node (node (lf 1826967) (lf 1135020368882270286) (lf 1826967) (lf 1826967)) (node (lf 180326886850628) (lf 1135002775152721966) (lf 180326886850628) (lf 180326886850628)) (node (lf 1639371844329750628) (lf 14496292912) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3506491) (lf 118758396264486) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1237127) (lf 3539313) (lf 134148204101680) (lf 1237127)) (node (lf 10994736881380117200906) (lf 7822203192758487072784) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16443416787) (lf 8265096210403906191418) (lf 16443416787) (lf 16443416787)) (node (lf 8121147447) (lf 12818677840) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706439) (lf 95662008287256) (lf 118760544239686) (lf 13892706439)) (node (lf 1466533) (lf 954858784151683096) (lf 1466533) (lf 1466533)) (node (lf 2072733) (lf 105012756086796) (lf 2072733) (lf 2072733)) (node (lf 1056879) (lf 7748371182666264117268) (lf 1056879) (lf 1056879))) (node (node (lf 12550643867) (lf 927837191689322542) (lf 12550643867) (lf 12550643867)) (node (lf 12685107357) (lf 8855446047466539712540) (lf 12685107357) (lf 12685107357)) (node (lf 7986798631) (lf 1044925280483532836) (lf 7986798631) (lf 7986798631)) (node (lf 3490073) (lf 118758262046756) (lf 3490073) (lf 3490073))) (node (node (lf 15100813469) (lf 1135024764781297750) (lf 15100813469) (lf 15100813469)) (node (lf 13624713357) (lf 1008919577772163150) (lf 13624713357) (lf 13624713357)) (node (lf 16040943791) (lf 1098983324385181746) (lf 16040943791) (lf 16040943791)) (node (lf 3342661) (lf 891803991053746214) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1138699) (lf 3391869) (lf 882808886426894396) (lf 1138699)) (node (lf 103915460010125) (lf 8855274904083629555728) (lf 103915460010125) (lf 103915460010125)) (node (lf 12618104422856248573974) (lf 9150566958536455831630) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515496) (lf 14496399455) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3422773267) (lf 837759151358033948) (lf 134148204101712) (lf 3422773267)) (node (lf 16443023509) (lf 1135026961187029016) (lf 16443023509) (lf 16443023509)) (node (lf 12987084341976450596896) (lf 1098983321835044876) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2023615) (lf 1044916484390125588) (lf 2023615) (lf 2023615))) (node (node (lf 10478020867438799962124) (lf 954863187500105782) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 175930450772000) (lf 6862972514117985091624) (lf 175930450772000) (lf 175930450772000)) (node (lf 8121098345) (lf 945860936248999974) (lf 8121098345) (lf 8121098345)) (node (lf 3227941) (lf 7305793448880598712356) (lf 3227941) (lf 3227941))) (node (node (lf 10773348921001831055364) (lf 1135030262339436640) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1071978770998051014) (lf 1117015864433901664) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753663541480) (lf 909834883244310596) (lf 140753663541480) (lf 140753663541480)) (node (lf 3490127) (lf 118758664699946) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 118759872757808) (lf 1597575)) (node (lf 127005875364007) (lf 6420169578360718196752) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020456222141603906) (lf 9150512897748741242926) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2007157) (lf 945864779774967878) (lf 2007157) (lf 2007157))) (node (node (lf 1206973497100812292) (lf 94568939913232) (lf 972886384317087812) (lf 1206973497100812292)) (node (lf 855780147877691534) (lf 9298167898639304491024) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 136354476007636) (lf 9298140915524447191126) (lf 136354476007636) (lf 136354476007636)) (node (lf 8389615675) (lf 972867688861040652) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981046450943836164) (lf 981877088682983464) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 2039977) (lf 1135001674567352348) (lf 2039977) (lf 2039977)) (node (lf 1925315) (lf 945837291984273428) (lf 1925315) (lf 1925315)) (node (lf 17248952545) (lf 1044916484390387732) (lf 17248952545) (lf 17248952545))) (node (node (lf 778263) (lf 954876381639639118) (lf 778263) (lf 778263)) (node (lf 47834057990151) (lf 8855446054063609479208) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449960523) (lf 103360468844592) (lf 7449960523) (lf 7449960523)) (node (lf 3309873) (lf 1098997067341004836) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1351813) (lf 3178861) (lf 115454224498736) (lf 1351813)) (node (lf 15637749927) (lf 819749699845537808) (lf 15637749927) (lf 15637749927)) (node (lf 8929206034056095482002) (lf 9150666020136072118318) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980582645) (lf 1044946171204460618) (lf 16980582645) (lf 16980582645))) (node (node (lf 1171471) (lf 1080953530431176720) (lf 1044942872938086468) (lf 1171471)) (node (lf 11289668611578869858322) (lf 102266124582936) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14698586269) (lf 105014769737770) (lf 14698586269) (lf 14698586269)) (node (lf 68727329366077) (lf 972886380558991372) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1261025489527685140) (lf 123156846370912) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 7010609527555859234970) (lf 8265069172313467502620) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443580645) (lf 882795693293994020) (lf 16443580645) (lf 16443580645)) (node (lf 3375377) (lf 9002758795676143108132) (lf 3375377) (lf 3375377))) (node (node (lf 1318945) (lf 981901280086278228) (lf 1318945) (lf 1318945)) (node (lf 12175328519692063694914) (lf 963870387358842934) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1957999) (lf 134153237332016) (lf 1957999) (lf 1957999)) (node (lf 3375425) (lf 801732000385220646) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 3309941) (lf 882803390747803698) (lf 13355835527)) (node (lf 129205167038635) (lf 9150368766067990708240) (lf 129205167038635) (lf 129205167038635)) (node (lf 14564368581) (lf 9150566947541339553850) (lf 14564368581) (lf 14564368581)) (node (lf 16712130791) (lf 134155384815696) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035244966473436872716) (lf 123158389325848) (lf 945866977925791818) (lf 10035244966473436872716)) (node (lf 12013838485) (lf 1135002771930857496) (lf 12013838485) (lf 12013838485)) (node (lf 778331) (lf 882782499154460684) (lf 778331) (lf 778331)) (node (lf 974959) (lf 6936723450620822208532) (lf 974959) (lf 974959))) (node (node (lf 12550627467) (lf 1008901984982138926) (lf 12550627467) (lf 12550627467)) (node (lf 12684992669) (lf 783720904437121064) (lf 12684992669) (lf 12684992669)) (node (lf 15638257863) (lf 1098983323445657636) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 7231925407792333471780) (lf 3391773) (lf 3391773))) (node (node (lf 303139) (lf 1080983764853276707) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 1008922876307046484) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 105015977574460) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3424585) (lf 9002920926362240368678) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2885804043) (lf 3359103) (lf 972886383780216892) (lf 2885804043)) (node (lf 103365704237196) (lf 8265069165716397735952) (lf 103365704237196) (lf 103365704237196)) (node (lf 119311441649815) (lf 9298167932724164952142) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693423836756607080) (lf 127550597431391) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 10403094675) (lf 954870333855924252) (lf 127557845221480) (lf 10403094675)) (node (lf 65424633258023) (lf 6862945485923151052828) (lf 65424633258023) (lf 65424633258023)) (node (lf 1153045214564909216) (lf 860278798225293332) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2105473) (lf 7453331363877431509012) (lf 2105473) (lf 2105473))) (node (node (lf 10537361557) (lf 1008913531129298998) (lf 10537361557) (lf 10537361557)) (node (lf 614467) (lf 9297942731852075089960) (lf 614467) (lf 614467)) (node (lf 108807751488355205487820840) (lf 1098983323579875366) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162407) (lf 8560172045895129923620) (lf 3162407) (lf 3162407))) (node (node (lf 15369347237) (lf 1135039060579942512) (lf 15369347237) (lf 15369347237)) (node (lf 8781650092016033906830) (lf 1135043457082949752) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541480) (lf 122608700489796) (lf 140753663541480) (lf 140753663541480)) (node (lf 3293521) (lf 972880885014036522) (lf 3293521) (lf 3293521)))))))
set_option maxRecDepth 524288 in
private def p31101 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6823b5c76d03411d9e3b881a08eb71dac0d047318ece06820a8c75b02a10036398800c8e5b1cb400647298e520032391c723001907e60ef853303f1129e26f84a688eb138423a447389c211ca23bc4e108ed0fa627183e887db138c1f643c186fe0f021e2c37f07890efe1bf83be884b0e0421251e389ba13ca277c4dd09dd13c626e84f09fa3074c7e8423b8476478a8ecc36923b10e561c18394a39308ec8e451bb83d246ea8e6c1eb239946de1b491b6a3870e248e151818ad6460227ac1d109e945be389916ea33b16848ce51858c3646128a0c37b228147ce29b91548b7b0db42de51f18a82446a150c36d05410a9e1b682a687ff13ac1ff426783d6099a135c1eb04d509a60f5826887a70e1c1e943f989d60fe21fbc4eb07ed0ff627583fc862f0dac18b4437871210da1a3c369068d0d061b48340867f0da419f422783d2089a111c1e9044508a60f4822884db07ac136443f871210fa21cc389087108860f48220875b0e141d6448d89d21232245c4e909151226274848885a707b4169426f83d609ba1d5c38507550e9e1c283a687530e141d4443d871210f2242c4e90909121e2748486a3df174488644b389ce12ca8d5c1eb235544ee274913a8b7307a42dc51ed80ba08928f5c13f23d320ac3a9c8690ea5479e066806a8ed31da40d0478790d21e1a40bc831102d1eb643487ac9dd33ba431751e18ba617e2774c7d510bd3b8e7718ee8a2f31bf414e81bc8d4707b435486a305a542ce06a80d100553f4626e871309e53c96389811723a245e48f04f0f9e4a111c2218f0e9e4b3c9422490b288770e2421d4ee3a3ce3b8c2248fd0a3cf111c2218ee0a3cb0db406685bca3c7079c01f91bb0a1608028f0c1c50696477e0a58174a16b112422390b48ecb1f2c3b251cf83a6473a8eeca31056a2dba8edc14f0d42106425351d98d520d0227bc4dd09ed0e560208394a3af15842c751d58b9e173429351d39056219e4348866a3a313740e384f2a33315248cc443b8c3610ea8e5c389070611ba825d1cb16393fa638b86d29dd33ba47f484451fa93bee8188efb088a412a21dc10d0875473e26e871309e645c41ba51cd870e16b429351cb86962f421a1c3690685472601f91c780b201aa8e2c59d00f6142412a88390f271ef43c951c3820610f28dcd1b92375470601e8125237f006c03551bd85a600ac131815f068946ee02c8226a37315a42b286fc8587079416151b78d520d0a8b4c71722d146d61c4843aa36700f40384135826a01c28d8c3850abe0eaa8d7d0a321520f84858473383d21584111455781820a5210ac5570c120bfc28482150e6620e21a2c369068946b61b486a9068946ae2d6809704d946a60ea80b301dd0a961b682a4a34f0a848d2c5db0bae149a8d1c1e300f6095a8d0c7030d89448e1bf85a1224646728cfc033233546760f1808504ad466e29a838c8fab20943ea474b904a1d2a3a6c7bd0e9946660258200a32f145428b86b2a21f15ac88743fb89ca033c1fd51958b860abc0608292909b21dc43c884ca327033407751918e0e0dca27ac4dd0e1e104c27a48098a6620228c7c5370b3a078c03d915504aa46368948772a31745dc38a86fca313021412a47a190e21e828c3d1870a7614dc86151879f0214cc7c15185821a10fa8c1c54304014606186910ea2ff09cc0228200a2fb13a4889802b02a606f28bdc7bf0f2b22043ca517990521d7e43c875ea2ef1a9435185268403079c100422583d20892887c1e9221d45d60a684a88fdb13ac06c87eca2e713740e9916f09ea45c63e3882f906220ba8b7c1d306ed45b607e802aa2d71a840a78330a2d3173437e516789ce0da435886fca2b714248ad85baa2cb1124079811e83ef14c40fb51638ba617f28b0c8430eed457e40788810e9d457611981f4a2b720fc4388834a2b317942db515781b601b28aac1df006207e28a9c5e322a3166c2db514f83be07e28a6c59d0b6d452e05e817d030606f28a4c7d1108721844214187830e03b405e51478d7e18c28a2c16702491f963f288710f99450e00c801100d9450629c803708920e3289fc44701ea047a89ec53b03f144ee3368139091144e60e381a109e61d9c4408826a26f047c3bc874990921d2289ac7e510e21cd2899c12d0caa44c60a1912f8cfa44b63ab883110d918062e885fc8b7b174c15240758256195c185867d0f562204431407380ea003c03944ff89ca13fa2dcc561047e0c4403082268a0316f428085b88bf717ec3748600a257166c2dd40fd81fe03f40de47ed8bba0fea151c36d05451e1627583fa8e671ccc3c2478b8fda1e2a425c6e30bea21fc440884a8fb321c43f247258e4a1f62893c0050006449a894c8710f1520ee00280010b3a0952404c6bf0b751cae39588088e4f1c9c41d5127864a181c16247a58e561e92892c7e910c2201a891c3c30e5e1e42890c5bb223f1f943f6c871107d0a7e1b6829e8e5f1cbc3f6511d9da60b9c7b4511b88ce44623bfc8710efd44661c18394a22f1e8c3c6c8610f194456416874390a61d0a889c133026e00aa098c135026200aa888c0c10556039a887c065044d443627383c907f521d63d9888110e9442e0338069005507d60ef81f4a2131bb437281570685294e15682b514a5408e81185eb0bc64082811d0230bda425a883c2ad056a297a882c1d306e5) (ReplayFast.packedGroup 6 0x4c8632d812f06154c7e1a78bcea63b04b432a8474a6371df43b753198572187c17c5241869e49023d8c4f726221ec4419531785960d0a98ac45109191d864288760a5eb103497a5313881a10045a053118256195c185530f82721232986c1cd02854c2e32a8678a60304ac98053098216041c0de5307808201c2982c03d02494c0e008801900e14c063859261839a49822c2c5850bf54bfe0ab835703194bf61b4815703794bee0ab834499034bec202841119014bee550840315054be637285fca56309ac2ea92b0a5ef100c63e52f588023202979c5dd01b20ff2966c12f25994bc619987b50f814bbe135808f011603ba908c1d324214bb63d98332a5d71a8491d476b881e1004541459383f60a0a2c8c5910a16164a072c76b01c949760e8925d01cd4ba601d80bca59f177496752e7853e06cc18b52e58b5609b23d7c1430eae1eba3dbc7b702e94b8e01e806ca5c30a7c1318130a5bf466c03642cf859e42ca96ec7f510594b6e09681a0a5b307348e252d78272122a8e2d1e3238a1b1296ac7b10dc54b4e06180c1183d4b4685982a4a59f036415252cd8cb60c22965c7ed235647ea932d2650fe54b26097865b23114b1e3b18174a58b48fc0bb47b78ec61eda920c14b0d3e49040bb52c3a47e1b12960c25b05454afe0a684a6a57b15ac03283aca3f703648fd52bb8e7a1f5a95cc38d1e994ade04b826aa56b00f48cd802aa5671d4c3e18376a56316b43c25293838e045c94991d0a55f11b488c520d83a64832956c16306854aae286826aa553106425252a786ea05dc952c7630f8d4a8e38f9162a5431c5c8b1529f901e4a7641384f6a537054c0aa910aa4e3052c938529982a605540155271869e49c294bc12b02851dae3a1876aa52b13dc949d1e902894a462dd928f8e7a211a946c707069a492a945c6650df94a262e583eaa50f172c14952858ee6181c28452838e5e1db2940c033014549fe02d806ca48f1c8c3b9914ea35b096492381af235949f60a5834b02ed49ee1a8870706e949e63ef83b88b930d3c2e452778e0a13da93ac6f1068949ce0a592718d3e0cca937c545223149b6383926b86ea1b1c934c8490f81499e3f0882ca4cb204c23b526383a2498627b91e90285497e14f82a50bae09b292ed11509ed496e1b99259a406050a92bc0c707d9495635884b2a4a704440bd52518732196c09784768b931a7c0a58705038e137441388290f661d7c4248333066205d40bb86c70d8a222403d859d0c0e03cc2db883f22521e842848255058619642e48770a49f104c15a920ca49b0aac060924b86ea48540725249819a491e12c82a2a48b1d4c09f524387a60f72920c6c7247f1d9443e523d829e1a84199523b829e12a291cc26f04f948de125827ca46b03348d4523380b20892918c561044948be0968142a40b481409e522d8b820faa915c69d095148a629b9227a3e648968b085baa44702d40ea9216a4430f243f6521f816a03ba90ec11702e9486e0e292198e220dd290bc0cf01dd48563a287c6a427033415152118e260dd2907c14d02ed47f606691fca41b1c4c1ba920ba2e213da904c8510be944163899104a40f17041cc83ec90af1f2442b52058ebe1d42901c7570f8d48061cc83b8a3ff053434e8419094d21564178854a3fb174c15151fb8bba0a8a8fcc561237547de2a0855f0b1d47d639587d2a3b71a7425351c5909220a28dec7d50ed946e63c9876ea34f1dc4413519b80aa015c0de5189834220da8bcc5d107f901ae00c806aa2eb17442fb51698d3a214a8b2c0c301cd45767a685391eb9452e38291e2a27b110c7775139905e478a891c5d3054144463dc883291131b1429986c6910f07b48de488586da45e2441c043229522060f191c490ff137489c421583c2085243cc36d234d21de0f491b889e71c2c27948738a76451a438c4df23b51a96352916890d30214891486186f6466a42ec5a12311214e26f9174906300d489e48258a76453a0fbc1df03ed061e01d8186904300dc8b242bf8a6245720f2c1e5057d07c60ef81f084a7078c129425783c6095a12ac1e304a90f1e1bf83c68f97073c888421183c20842109c1e10425083e0f0820e87870dfc1e141f383be07ca128c1e304a10b160f282c485830794160438d86f60e32211c38108450e861be83a0883f0e0420f44278702109a210c381084112a626f84a887d7138c1f544a589be12923b3c7cb0ecd1f263e587c88f731f2c3dc47b18f961ec23acc7cb0eb1068641881a08ec720c43b147f790621fda3f1c83110411d1641887448f7b20c43f1475790621d5a006c7bd00191df63de877c8e7b1ef439e47a98f7a1ea2396c8250e591ffe41287fe8e77209439d480b904a202a428c85310a11fd642987f48fc3214c3f0478990a61e22406c8691019204e43488128fbf21a43ef45a390f2168a424c87910ed207643c881c8f6b21e43da477191021dc2398c8810e61206e440881a901f220440747f191021fc23d9c8810f651eae44087aa82a321240a8483d909221723ddc8490f751fee43087fa8fd321843f4479d90c21e7239bc8610e6d1fe643987f88f3721cc3cd450990e21422391c8710e45200e43888028dc72224371483991061b8a41bc8870dc520d644286e28ee321fc37145a3907a168a284c8350a111dbe41c85088edb20dc28441a18ede)) (q (ReplayFast.packedGroup 6 0x4db601b838d0fae1f443a6884326da047a6c3c87305ae34f46c38ccf27064de467d93711a9a4e646ad8e2b27394e0e6ad851d1afa34cc2ce93711a9a110c302938319f60b7469c939f8d7e18c442d884310114e0e9b88d4d088618149c1885f0c621afc9cec2d51a714e6e1438d9ca7334e0c42f539784e64d729c3c77f042538ce3e991409b0f21cc6c3853905ae34f26c3c87305b60b5c6af487390e614f429d8d8690e738cc16c8873270d4e4e1168cd6a70f01149c9939727324e1c1168db8a70f00e49c3539985b63a029cbd3970cde00e49b88045273211248a087d70fa61df441e81f50c5e08b43028db0a73300e49b8804527320e343eb877d05b607d41168dbea733111473086891cd54e5e9b89397088a112416d8e6a9a2f00e468b5149871a45242db539786d60c8401c822b1a2d4e4e9b88d1d05b634b42218d03007201141168d16a71f1bec37685fd0b154e360dc81a901dd4e1e0fa877b27071f548a0514784920dac34a83209c670b644399371008a380468480351b0e38cc0fa822d1b4138ce302844701ea1dcc3bd877910061d2c41e8423227e0474317863103821c048994dfb8bd637ea715c4470c0a451a6bec36906da35f268bce1903e921ce16c88731c560ed468b4e2b90e600e4022822f03ee4dc471583b51c8d38ae3bd87d5088a0e3270cd37f0ef521ce022822f03e621cc7074da79b0a0a1c6d048738ef220f44398d8785b63852439d3711c02181416a82d91bb234242238872847307cc114d1610b6d01169c18239270e14c402282291c564e340fa8e330eee369c42193650b3a166c6c38d731c314e36022822b044138ce9c38e2b270608e429881f50eee210c1d98dad26ca16742cd8d8b1ae638ca9c1c045270e08e42988229044208ac0f993831b4e0ecc6d65383847200c401c93870eee210c9c183db271a33ca9c1c239270e14c470791590b3a166c9c14e2b808a4e1c1148e2b0766395a9c3c239270e0114110822b1b7239f429b938f03e61ddc42193930b6d4e569b381f4a71f16742cd8d951ae638f29c6d3650b3a166c6715117864a445a11cd38d04724e3a9c9c5eb1ca5338e66a8d7319c54e462f2857e847308e4022538fa70e355402282291a820ecc6a4538d844201129c5c2e504fd4e261f08868a70f01141b5836d047e1cca9c2c6890b154e0e6c28d731be94e069c085310a5e34f29c0ce090a7a35529bec2ab16bd4dee0c58124a6f30da41b5810105a54dde896813ea6e70624092533d8fa6181c41e862e9aff12ac21b4d7d811609ba6bdc07b013d35ce1b4836d1ae316b404b826e902f205c41b4d6f8ee607ca6b5c5a10785358e07a8605084534c627180c7034133fe405877a84530dac1b6856b00ca08a2669c0390a7a0e343eb877d229d01166b980451a6233fc6b583d507b635f46b88cd30a6e358c01891f300fa35963b9877b0eee1f6439d88430786027c20585b699ff35cc6b28cff0df606e40d483b5075e35ec6b7855f007a016c1d5806d0f0a0f640774d6780fa4dea6b2cd731ace35946bf84491ad635f46b1937726e635ec3bb8843008a34c429d8d798bc616da6bbc4791ad3016c1d64d659af21a341b58321008a34c4115933d0eee210c1248d7b1aca14c49be8d7c9acf35dc9bb87730f421de441e80451a6200d43bd874b023e04749bc8d671afe35f46b1877710860ba46b4936d86a216ea6b3c1c526da18c431783510e0e35a41b987c305aa1eb46b3931105854dde0228d31006a4ddc8a7537f8faa0e329becd6322b14dee3bd873b014518b63bc883d0c594de60228d3126ef14dc6be53758c2619329b6c60726da359a9b9c441269935de07a80f31aee359c9b8c36906d64dbe086861b05a54db61b4836b0c061814169810d1aed4d8604c9236a3e301248f84d638b3a4d846b1536b83e24d9e39b809ea22f00040018257222e0b129aec36906da4d72025c04b22ff152488c4045a2fe0b9417682d705d635a46bf8d6719fe011466993671ad64da61219198a6cf05c41bd844910421d243e9919f1af901166b282e505da45fc02282451af635fc6b486f30df61bb49b34045808a0bb46bf82e51ad245fc37986fb0dda460c6bd93678bf235f436985e50d7e2ff28bfc6f306d21bb41b681fb03fe4d9c8bf82771aca358c6be8d6905da0b5c6bf86d31ace1afc1928b870552305a9b3cd6505d633fc66981a903620b941768d69031a05c40fd8d7f1ad21bcc376836d1afa1b4c35f8b2f05522c229b2c52b22b14d8e03d80a2a6c30da41b685950b3609bc04b8d70a6bf0c948d1c59d23451cde39b8776a55f0124957535d8116099a9adc7750e4e1ddc42185310bca16dc9acc5050afd4d5e2a2846507294abe2a292aea6ab453c317883d0ef14d4e0249118a6a315141ca534f8c0e18ba9a6c54107294d2e30991c284430dac1b6805904414d2634f8770a68f1eac3df524b8e22073c15a924aa68b145c1d59340a68707ac0f482a0a68310d4246533f8d3e1b1a960c02b21664b0299ec03503e14cee0e18176a6730a8c152825d0436149a99bc5c308220abc2fa533583b24cce38f84fea663474c33f532f835a12ca944c0c725111b5e0618815101e1fd441383ed0dae4c8a8e2c70523894cb606480cb00554cae90a8376a653052c34f8330a64f19ac18b53258e264c8e0e8840f09ed) (ReplayFast.packedGroup 6 0x3816383869d24d537762cd85352291375e305869f0589375626e862909e6474c33c4dcf86b246da6e2c0530425369e2b08d129b2f47cc6b2c07d0b3635926c5c11f1b131d2439c474790061d1a6c1c7e3106d1e9e40587a69afb1df48f94d5f82e244dc8a74d4d850a352613e828306aa09ba6a0c07d013d34b624f8d2d0e361bf269bc5010b6e18a49ac415982b212ca696c49f0cc2125a695c07d0b360f0a68ece2b02e2217c3a5913e9a270c341134d0d8e9a0472683c60501ea077c41887730ef2200c41e84230c5e11c4337849a9a0b1bbc3738d018c8e1b4a67dc095012e0d12665c66d261d32e603e859b22420f0a3b7c0fb058a332c8a74503806a0c9407982570f1e44a43d28773058a140c8a745b5845a07d2282c4ab238509461438db48103013c12880810882334a128c0810882013c4398d090a0a32e43b7803510e6370c0798cdd0b6a36148a7877b0e96047c08e81c10ef220f43b987a10692181c1288630997314ec3b7450585f2118470240818102141465c8d0899ef14ec30381f519ab0b0c665c7a10ee532e60278cdd19721dbc02285b51b0a07844188773225221741ec8df49973011466e85b51b4d1dbe1748e148a0b020402788730a0a332c3b7853d0072011470c939303e92b8693d87938e621efa3b7c44905d233da282ccd30a0a341422482e91bad182691281f48a0b334c304876f0a0a11241748e81228e39e2282c04505d234b4282822d1a05141669084431a3a14f401c804503ea2b843b985050a9a15643ec8d0d08f20e9c1d683df003610e425084ab1a2602141e3476f808a08bc2a8876f0f262b8629e803906f601140f0860703ea1dcc28485a107b2344a3c9c2e91a591dbe2248045045e14f401c81f50ee61dfc894877d06f61dba3c6c1c5254d1dbe022855103c20ba47438dbf0b3a0a1c3b78253057a0842304c5b51a0211241748d988b6b09d49ae4251858a0cac0bb92a52321046e07d811a83cb14f401c914e823718342124081809e02046ec8cdb007214f408d877b0faa37ac4308deb007214f4683811b0eee210c22284491bc637b430981e51b0635f42ca850d1a6d079601c853d02361dcc894804503c20f646ee939b10b905be6988836823701140fa822d1b39020602788730236337466c8ccb007214f48a787730ef61de43bb874b10860be40b78cf30f4203cc16286030a0e0794894837b197201140f0836906da020466a8ce3225616dc35a8ceb0d1a1934286853f04de33bc03b85770e46081c60a416f864a338c679834d2255054603b826e8237013c43982511a1200d46e18cc3008a0be42da8e0f0a6e453c3b9877b0ef21ddc3ba91290f421d2c4218727010236146be850d0a3a3684326822d0cde1a2c7048551272102063dd80f3008a0c942ce816f058a079412982570d7a1ae430482fd050e0a441478081106e046c0d081c102a116d668486b51c1e00d46618537229e1dcc3bc877722521e843dd884302de36149bc8d7c82df03cc02283250b3a094c12b82c506a607942da8291051e0204304860b0e2205bc17e918884a300e429e82f9229e1ddc42182511a0a1e343c984451b92372c309868d15c233ec3264ae18a7e373c1da8dc48f27092c022836d1b3609ec1438bac8f1b00e429e914f0ef61f543c6838c84a300e429e914f0eee210c3b987a12252334c3c982511a0235f469585950a1a147468185bb22b21ad4692868b0c9909461928ae104a609442838d3380120b12570cd330089054619281cb0e0e0ddc3e387bf03421dc407b80810d3a05423c9c0390a7a453c3bb88430ef21eec3bd874b0ee61e84894804506d203cc3c6832503ca467416282fd0a0e094c1438d410f262b8435e811b039649641bb411b86a2046a570c353022e2b826a0c3d91c811e3601c853d229e1ddc421878d1afa1654286851d1a6e39d43468d7d0a1a14546a0938f1cf935061da8e569a6f16ec35a864d0d1a1a2c6da91591cdd1e36222853d1b1e3644309868d1a6e193435a8d970b76166c3c64d378a7e36541da8d8a9a670a1c6814cfb8d6a375465ec59d0b751e361ec8d8880ff1f24437404f90e634f4667807f1a7234dc3c68cfb05de357c29c86071a82013c6998d7d1ab616549cf404f85de357c6a086070a7234e41928cbd000603ec6a6804f06d2062422c8351166932f61928607058a1e8442c8cbc9a83010c2209372997b18c435f8d5a8f1b34dc088878d05f11ea616287a90edd1e363c68441088a35346a8868d093611e46a08d4897a70d445e9478d81e634e4022836906da32f469983250f1a18346a68d35050e115c606478d9a7203cc65e8d33064a0b143d1878d233a0f646a24cbd9afa356c2ca853526d901fe4398d3d00fe34da3c9c6b50b7501fe9cc836905ce0ba467d8d5f01e600dc3038793197a217c3a5811f02ce01fc1b34cbd8a7200dc1b486310d6a0d9c0b3811f0e921f4c1c647938c0e14e401b834906f6333c65e804504ea356c6998d350b3a0a1c3c987d707191e4e07980450e9a1e4c3d4800d023e047412982c30296070409587310eba05da03fcd5f0c0e14e401b86b5009f18c49bf885e801b078403f804f00194e6617382e919f611246af5383820604929b9c4431a9a040c9b953798b2a16ea946c1cf251935061d78d409b0f4dfc3d3487390e60b5c6c382db1abd))) (q (q (ReplayFast.packedGroup 6 0x464458d87c70ec649f2689c5ed1dce3dcc37886e916de08c479e8e991a2618f43694ee78bda3b9c83d4fbfa3560f72773c6f10dd2151c36982eb0a922dbc8368231064621047f78fd31dce450416b87cd1f7e1e8430380f3058921062868840a0f715241da907aa7c317749db531f8c8e471e378906d17fa0b6c804c34306a2055c58d4f65a0da0b6c9f44f458a1a142c7a24f6185ae0d0a689c50d0a1601649198d1305324fa47b28f47064a2f3c2bc8bd09d33143428580591a264fa4159906c90830b5c9f4478b9ee63a64919828505323d0c2ce93cb0f164d9235ec0f3058515fe5b9835115f50b4e1698d010afe40242f28f610a1a2ff483686bf04863e5c2a283dd05b633ea2bfcf61045614a42df8d01047a40242f28949128a2ff435c86bf0d7a090c6a58f390aa20f647c7859b26ca20fc42085090e4e15fc328877110c619e2804c2431f293d861218f6c85a7471c16986f10dd23d841188fe51e723f1c2f285470da64f827b0c50d0de21ba45b785e51f2a15242a383dd0da64f9c16b8cfb8de233ec1a0834304d6058c2ee85a49e8b0a64112801904d50b4e28686f10dd240249f2931f27d20b4c36985450a8e0f747ca8f61235617949f18f44a63f1bc437c86e9263d4fa6378834106860a64049826aa0132dbc2f28ec7211a3e542a4854705d642bc87b8f21089205c45b384d315f50b4e28682d327ce4f94804829904d1402680485e520db2ff41a68bcea01341b4804832505662f3a9f3cb6f16e62d8c2f2834d2119471e68091c71a024f9c8ee8b6f16e62bec2f2835121194f9e1188fe51e723f1c2f2854727c32ff435f8fe69a031bc43748d00a38f142c91986f10df21ba414c91c706824c7e1868220a38f00ec9f091c727ca0acc58d931f17f94f9637886f90dd242342f28221063615f45fd51c7816a471a169c50f0a160c34689801b05a54f8e1928bcea7c3477457d8b6f16e62d8c2f2834f2119477605a91dca75310449d442398a6e08e23b7c60d0edd4b069a192c0a673469499c5295839a4a5297cc6f125f1454e29b91529abf00c46af4dd58e02375268ec5331a3935e62958d78a6b708cc9ad46d7880a1b5a96cc70525b1498e0e49296a49b073c9264877881e498a110c22110ed4f7e01881f4a7bb00d40fa53db80660e32895c53522554f662959152a40f100c903524f83a2493a279c4dd09e54d2e3858074a68319949a05329869e4ca293dc1c524f549de0e39276a33f0dec8cf485d83c62172418c1df1061460e01f918288bb11749a55179819e45e29ebc1a3035e03ba9eac54f0aa23f5a9e9c3b3076a3dda9e8c3b31f0d4f3e1548912a79b005400b91d4a79701ec2ce8254a793497c13353c7879a034c1fc52d78cda4b5a9e2c55b0aba1bf29e1c65706114f0612c8e18a307091c8c141b7836a06dc0d281ad23364efe020806ca77b1bd4378861d23a94eee28c85110b154d1600d813326892a0654093bb080a104463d53bb950229fc2018a9a8b4b16941e94a81881e10342008a80a773092403953b78ac60eaa9dac05f03794ece0ea80cb03793e161d883b51f09437686e83b1075e43d286ed0dd076a433a9d8c55104254ebe27580cf03794eb60e5813ea75707140e781cb1409328e26e84e119454ea606187c70e8a039a9d3c5d50a4d4e963788784a7471c4c8b953a18186102c2e083eca73f022c136539d8e2a1a5a9cdc1d901dd4e660e38176a4fb071493e53938e164c2a9c8c8330f9245ba161c60705854a7e38581cd253e4c729c7c24300e14dfe01f8070a54f111c31752a5973e10045c64e0d80823832939c08b04d549ae02c9306857f00c415f520988c64a1a8e9c0fb0589461641f91558fb234aa742c1670d6a1362739c6570ee1399e0e9871306ee45c47e84d118236346c1d993731a2110763a78142873f10741cf87229c571024061925c9c1b08f472b4dd380b646ca6acc4e509d21272321c53122a9046e08d92a51ce613942748643093934a633a88671069139e27284e908be125a08dc11b1c1a39cc27392868e531cac39444e788be39ca08dce8502361104935411b823600dc01c8d2905d6356208dce850a720e343e9883d02361814273862e8f73474c33e44e789ca13a43379208884b3ba41c6411b82363a1429c838d0fa620f43e687a10fae4a9c27484db09ce399c1c491851ba610946948e2b1ce51096303874d0a720dec41080f30c6218bc0e0814d1bae0b1416184a7069e04ac40f88230f5a1ee43b39311001a49ca08dce850a720e3408d84251ccd38ae2298e2a884b3a143e9883d0fae1d3429c84250d6a4dfc2268e72a6ff13a42738389230a374c2728e2b09b234a40b38820884b3a1427484e7071246146e986070c61046e7428539071a1f344018605084a03d4694811b05b2374a9bcc59b100e1cac3f487d3078a0004430526b8892110c9358d28a6e713a427583a8a6db113c1ca535985ee1b4a987c0970b5a0f4a953ce73254a1104231845f089a11846948e0d1cce3a1407a8d0d806e34348a052a59ce64a1e27284e9092d49ae7158e66a4b30b9c3695209893a39ca686cd0d0fad45660639286a26f44dc1bb48558e1e104c27a88550be945266388403194131ce2008c72a26f48243e25121a4d21b1272bc05900e138ae27484e7020610e21d4c05b0751386635881630689) (ReplayFast.packedGroup 6 0x50b4a15861f0cfd50be0ec86e9285e408c34a84fea85f076437484ff0d2a422a25dc5e50bda42320a9c1d9213217745b284e3019a1c4437886f90b7e02bc97e815702a6444c1a192d516d20ae432d92cd09761eb45b592538d3a20d28eecb6f1a02211404c829d03de477457d857f24a63e8c2bb942d285614fc845542d8b22408aa15c4c5211e18a45b35253838a1c441b987c70ec61f0c3d6864106364b5497d812b060a0ae492982f882a71bec37c813125fa06f492f8153043a00aa7e9cb6f1a0242642ee8b65080e477457d88450afe06467e99276828b19fc4368757028305140c88140a853065c0ba542789a22d9a442c6f10df21ba437a8311110950962248cd29d673acc5b782b11495508e1d580d5053d4f86a07806527c1508625984d89fdf143428591931fdd507e24f849d089a1232a0ec3dd097a025c1e9541b8e1a496a7f7cfef01dd506618f849ea82f014c9d853d19f224f447cd53f585d20f6c2a552df871e152a0c3d14300764fd48a186fb0df200ec0c392dea82b015c2465413885a00aaa08c61f0a95503e032822486230184188540d80fe0dca897c657225e498a8e4c0d123914d1e38681cb268d502e0e5940986e601fc33e54079faa2be29f2c1af27ca0a7a970c06308fe0eb2167c2cf03664b82167c6fb0df21bd40de82cf062d43d687a85e521ed3cb62f290ae9e3f3cb478f5405a1da17948774f7189a2127a796c5ed0bd63cb278fcf210bca3c7a7a1c497087a123214ecf43053a3dc41a4831f17f62b2c38681cb06e61f0c3a9814302564fc618c8bc29ee30a747b88f4327e1500e981826aa8031c0432b812b23113cee7cd82311e754ffe346854aa7e32dbc1a482b10552292c5d993f10b2217745ec869527fa2fd49fd8acaa7fb1ba49f353fb839610047e653f1a7e21bd419082e905aa152c020807127f3016402b8316a7e32b2c0e580cd06921bc437c86e905d20c6c2a58bc30442010409593f1028607643a98bf50f8644129fbc70b1f17073427b4f3f9f423cfc7c553f5830202f29f9c12b24c14fc603886fb0df200648cd93f11f890c461888226a7e30cd492f53ef83b606f293cd2790fe54fb61568abaa4030e6490084770fbb203c3ee5347a6224d1c1b953eb855a2ed29f1d3e316c9499e93384f69e873dc405082491e85213e384884e9e873dc405085910d2a3d0c7ce525b8396496a9f3c1d909fd3d0e2f58f9081433d0c0508fa0a7cb0cd4049925ea7c70e645b44f438bca3d0a98fc1cb1f994bee1598ab0a5ab0acc5b051c981160a7a8ded1eb09ed46c61cc8476a2730ad45045099855a0acc5af508783a63f3283dc2b5148940262be8b6e9fdf033c2ef4fd59fa23f4e8b891049f9b1c4c90591049f470acc5b84f8d856a29327b8c2e505393d9615682b514790c3e15a8a4e853b0a741878f6490831ee427b430f861e21042a3853f263e3dc27bac73b1a812106420830e910f1a34230849e9083151c29f80a08d6f110426c430f8de21ba436988410d6e0c3c4438bfd0d7e09247d148878de21ba436988410d6e0c3c12480a0814b195c33e40a18bd63e4a000c0a500020282187cf7517fa41b45b785110a1e1bec37886f906a20ac41548b1b14962ecc0ab81d5019a06f41a1830f020a0b640c680af2336221a7bac5eb108a1afc7cb46b790821bc437486d31ee21adc7ba4f6ba37a45027b4c05b23611ade12486b717fa21161598b728d6f150435d86b71f1a21145b7485388122f62422c2b10552292c5d980cd1ed221141ee80ef077a06fc0ea81d906e62b2c58d8bf50f8e4a4c3f18be110a612f45f848458a5202641ec80b51ed62c6c2cd81c50b6e0dcc42287c70faa1d8c8a0817a9f1b17ac7b64eb3856a0acc51848418de21ba436981fd05d6150c2a4850d0de2210484c90791e0a00dc2248f8d16de37745f082b10552421c5d985dd07b23acc8cf87d7097a1cf41e98077013d3e362f5908a9ecb0a747b2853f0a8e3e827b2c29d1eca07f41248fa0909f195c2f7867d10ce213a7b9cf8d25f63dcc5858351176d3e367c68fc5176e0d345d44fc5819a0a7a7c6ca4f069a29027b9c345035e0a7a7b2c29d1eca3dcc7c68fa09f8720b442885ee9f1b164434a8f9c9ee71bc437486d3108321045fe906d05ae4022420c2b310813d9684b85431ee53d861558bb29e8717b47ca4f3f87623e02773cb73069a2d8a76fc2ad16153a660ea818c90831bc45b9834d16c63d84169cb73069a2d8c0ab857e853b0b4c14e81fd0bda142c37886e9108215141c9838f0da62f845fe83b30f163e347cf805b276e01b41d683d507b6033c9eb847901de12cc0ec81d509b121062f6856f0a964c7c4204d1380b60eaa3c5c629063e2fea14ec2d30bda1bc43748d13053a1e2c5b782311d3215143698bfd0d7e383479f4e998bda15bc286854b0c8e3d941da8f348f1717b42858b6f04623ccc3c58f4524663d0c142859d26ca20fc894885d1ed60f5c420c3b51ed10a762f686f10dd215242a386d3053a2dbc8368bfd0462210435f83b51fa933ee34f92d4853b0bac2a385490bda14345b78231053a3b7c7e18fcd006e11248a08ddd0fa23f1442182d726ca33ec2ce91ab1f510a7637886e90a8e1b4c5fe850b1d3248cc14e8acb2392072c38380ef232207643e3913917e93a664208bcf01322b2c8e481cb016a)) (q (ReplayFast.packedGroup 6 0x83c09481d90dd213fc7f783db02f5083e2898187053a054c75181d9047a09240f7850d0a161bc42f585ed1fde4fd484b820f0bba344c86d83db075e42fa107c2ad01b649cc2658f728253144c14e81530e220ab40948acd110a14a42df84e30aee233c11581df063207cc55e87730cae1dfc33e886d10c621ac3de87ab0ee221441dc85ef1b8a0e6c2cc860b060d04a62898187053a054c75181d9055a08f4124822b03de14a475d831903e61dcc3bf8fc5019a1c4403480670456144c28886f102522f14095925b069234045ff8351069a2c745e8826302ae4c5c885412983961c4428985110df61be42bb913302520d24680820f0286049c09581bd178e024c1a88bbf22fa2c32107c7550eae1f8443683bb0cfe0e2ca0841298df61be4a0d8127025604a40de820f27ca3f2a75dc513030e0a740a98ea303b20ab411e824901b607bc28686f127d615dc7f793f524e6422c6808f729d470c7c28586f51d7617746898ea31fcb100c2068bd69d471c441568ea3159a2b242bb81d31082195c7ebc31915793a8e388823d0492072c7518bf70aee0c645e08fcf8cae04ac8984ebda25a050a751c1cb0e2208ac0f78529252a3a8c27b8035024e04ac094882b03ea1f7c3b9877f041e3af42bb831917893af61dd8feb0716127c24e93150a953aee15693ed27d62ec4206930106322e9a751c70f081a498269bc089011a4ebc97083f8910b4fb42ee8ac0908b0ab45d847f38ab20e823a0c49f087a1222393c70b0427050c108d12d0cf106de01c80311d75061e14e8153030e06dc1098a4b0bba3d820dbc15304920a740a981870fe6084c5258bd9080a030c286850b0bbe0a1411585291a2608f43a093df0ee61ddc3ba91290efe210c39388450a52292c20293d50b7e1bd4565821107620e64a0b8fcf17d63f842a281b71fce12342278d3717c1084620280c31fae08441f6474184563af47628ea30762505c0e78eb50efe03842a287730e822b2c76488310ea605023f9c21314962f64202850d0a16177c142822b1109084610887f31f5b1d4c93148858a1643cc76382bf1a261dcc866877f0762505c8578e0d1fc9220e2068a48908b143428585df1a260a1486593cb200e0a646e28fe2873b1c2403a42139eca17749cf8285045614a42858d13108a483c29f85410b0e09047c6839d00624f7c3b9877b22521dfc3ea93cb110a084c7b285dd26623d942ee83dd1fce3f3c4418fac910b3d942ee93311eca17741ee909b2006433c441c0970b4a21842608882873b3d942ee9331273e0a149c3839d0736221475153879eca17749988ebca41f21142858f650bba344c1158529270e4f7c3b9877f0bca3d942ee9331273e0a14115920f21954e1e2f28f650bba4cc4762520f8426483a422c2490a163d942ee8d130a5221127f6d3870ee521167b285dd273e08ac4228feca7ff006c0364fed847a3d94142822b1fda15dc18f8f8c9fdb436c7f68213873a0e6c109460b8c1614229f4c6290cfd4e7e15a8a42a38f0d248e352e98b3a16dc41f884722521df441d81f4910718a4187418782a6061c52582ab176608f42ee8bd91496030c20281cf013203843a1882d0df2220c9928bf4830f054c0c3829ca22b074427b911501c137162ac8dc4910700ec036914300aa015c974925f03ae4bf20c3c23d04923d942ee9331050a00ec11581ef0a521bec37886f9030e01b48a1804d00aa015c974925f1106055c1a18f1f006a07d43b9877f273e0bec18e820f1f1a15dc7f1539f863e0b6c7c691390aee1c248ee8657025619f4436886310de1d5c3d587c906120ae40e593ad06e604441a482f8a66310442018a42a41f0c7c7c685770e120c6489c807523bb0ad451f4d6f8e9e1b543d5830a897707140c7c3512321054e14e84bb0466054c75982b305522ecc2ee80cd27362fd45ec8acb08021c4c0e9850d0dea49849fd812702560d245e1818f20da0b1c9f483168977054c7598f450bba03345b78b6509764e6c5b6834927f64bea25dceb302a63d140668b6f0bba2d949cd8b6d080e1c3c6b791dd09764e6c5b6870f25f61bec37c9261024e06f426b82d2a3bb07545588afb0afe4a4ca134d6f9d66054c6b78f449fa718942844f45a1322dba6b7c0cd01de17745b281d915624fec5b64885842621163bf8d6e897734042bf4305806206046bd42cf806200040c0c73703e905ee34a93fe82f3132c5fe415382f6132c0a9817b01322ff40c08b1b038a0d448c887c70ec613140bc8be1022e2b2a0c0c0b51d65054e159815282f70a740a9823301323acc0bd82b317ea0aa40e987131766063c1a4818106e62c6c3e3876324fa0d645e7418f8de21ba4369861f0c7a2fec99884f282f70a740a9822d1d660acc5fa8bfd0552074c3898bb30bba2f640bd834906e61f1c41781811636100493b41818a1606020bdc2a917661c4c0e98bfd0132144437880b516360d441b987c30f8e1eb43b1927d27322f3c0cb814706860d1405882b91e8a0c145e180ed059d05e60bc818f02f5054e5b790990bba2d9438880991d66142c0a9834903022bec0e283730f8e20bc3b184bb16da12dc9078b6a8977101c27b4181819a0754053818106ae221492f415396de1c4484c8eb30a22143468088451fa62db48ee82031f8a4e7c045815315f615fc0e283730f86219c25d942f1f46) (ReplayFast.packedGroup 6 0x510c998821d0b7e0c648ee945f0256195c42780a510da218c43787570f561dc43e492632786291c15c81cb28aa0dcc83d83270d725174520830f143a055c6e7545fa8be425aa2ec6570256072c38886f10dd2045c9d687530eae1f0c43683730cf20d241a8861f0da60c3aa2cc867259a187c98550cd842e04e489d861b062d054e10e8153063e2b245fb831903961c445e0812b1d7a514a7ebc2ed0da5233e37886e906920d443698ace90d712449f1415382a60c7c10e40a7814e464a0a9c70f050a433410e81d3119e20ac43381531fae514c5664153850a433438785dd10d64fcc0a954558de21bd4215863b0c39514e2bb80a490d70c6410e415383a6233c41588670de21ba42df8bc510d615dc0a983490cf6187c35f86d3178d510e15a9454a7c710ac09bc489090a04dc1d552fb87120e1424252d583da0e2430d8526a41f02641ee5009919a23442934885927e250c29347f5926a24dc293421d8ba604a42ed858d1d663cec2ee86e90dea1fd44a58acb17b246940e58885043a4f8c5f5812d0732050c3a7880f08e64024a2c8be0a01310647e2c4b717e108762e98acb039617745ec8bfb20121c348af8beb043a3f3c5e1421d8ba62b2c79d894b234a221437a813905920c5c10e80cd28b93e8e01d8070910b174c2ee8bd917ea10043899261024e04ac5e18fc5241d1fd6159888525f6174c09485db0b1a514c7d193e316d217745b2831b0fea4b529f1c6e90dea124c31b86969f471c440949453110a4bec2e985dd1f4640249f19443091e10ac89d8320a7c7174c2ee81290bb616341909463074e126c9f154638ba604a4a298eb3110a033437a81391f8a123430d8317043a5176a2e8070910b0acc2e992fb050a43345b6888516e2518c18d92d49f8b175c2ed85dd0dea4f841d58fc5062e0064168826c910b072c467882b10ce1bc437485bf2012221498f867b0d7e519a966c65b025e1bc437a88130f5a4b32a33c3490c3e1b4c5b95465839a045c8f591d0a8c7174c5b785dd16ca101c38893f2a8c304b494f930b088e46f29f1cb7127c6402486a544396d2510ca2fc655101e218c33e545d80764e6aa2dcccb071210ac8d250098aee4022a2cc4950c6a1a5a79dc1eb03d23f1233fc67f1e75515e889848a8cff08cc33f52cd88ea4b3420b82b90c3919fe1168fea8cf719fc36a867aa8ab228444f8526a8a7244c48a91a4a8a30aa45d6544fa87e2db2a26ca4d05562ed2a13d4271491512e1a6869f0c521b12a1dc4ed055250ea521c40116210b4e2008a4282530b4c09485d30b0a3f2a169c1290b0a0b4a40ac48b102a1212a17c08f04d50b4e16984cb285e0b4c37886e9289614fc369834905523f545b6542f825250bc169544b8bf604a2a17c5d10ba6132c5d58bb1285e4fea169c2d30252174c2c29449976e0aa45b9544797f210045ee5445a1da42ac1d890c8a8872d945b8909716d1510625981ad091950ee5d584011761481e0979206a47f1b1491f81748f6b04b492d47698f6a1da2903c3990cb6481a2c1c49d2876127a169c1290b0a04a416985d32872160c2fd543996e20aa45da543182561c1493052c786a2506a86ec44f0919428e1a88b1885a750c41694b6ba1ba43041d990a285a704a42e985fb0ade0b4c5b584cd098a1c047e582a916162eb408b862902892dae35a84cd096e13142bf8b6a85a704a42e885d31f964b1c1548bab05a62ec2963c5d10ba62d945b682d388020b4a5b5c70115622bec5b38b6b0382045c9f4814d258e21b279ccf39287150fe1548bb09f972ac41548aba85a7074c35a86f126fa4c7c4158349069a1eb4a1982a916c60b4c7e58342a87b10045b2543b8852332aa1ccf93045a3f8a79cc23304623ce2a1bcb6d25b22d9aa1ac75306921f0c1b952d9839a375431486db25b150ce98f8349069a0d445d48b0b02ae0d0c15c82c71f862e9aa18c585025150be1a48d00a85b0aac5d5542b85562aeaa13c2ab1761505e9bb8678a6fb1c2c27b4a31a6fa28c41548a3c946328c49bec2b126f9504609c8316a7eb04bc23a53e5a392497a9c3cbc3262a4c045fd52df88264b7a98ac85314954b7e2038a42909f15dc427529580b60fe2932c3af1efd22162068884a43f075490f520f97ea10041838127025604b45e18beb25ae0c6c37a941ea40f49941f651c782560c1a8becf851f25457e0969097225b457c0a150db97fa2c6c40cc3511fa92056099843c8feb04ac1cc865b08ee205440c87f50eb2481c0c98142a19b10345d885dd08062f5a865d0dd21613e167c28f78a12f04b47515003858e373a7f7c2c71b9e3f9e0d683169f970ae41638b611f8704ac9e14f73822e4eb27b2c2b927853d1657d834b16c5054e2bb81d302a53aee38587b09d470e6469bc65508ed2efe3df91049777212443247b1839a1ec2467c70f09ed22162bb815290d72f045dd8407210d0e762bb839c8f7b3d947b08a4a8f173d1484c82a91765182e55d82ad159517be2009086877700e41c6439b816204c219cc3390379054e3878fc309ed04a62898153063e04a2183c71324c10a7632592de825304a4289815315962fec38681cb04920a740f783071786195c095925b02860d243ab8d0110da2ff48e386790f16152c1c78be0860f144c18c8152841f04240de4187819e34da094c51302a6061c14e81ef1d46)))) (q (q (q (ReplayFast.packedGroup 6 0x2f5c271814906ae2f341a683730f7e4d2432b831917810526271860303961c345fc8bb1127a25042df8b1906a20dcc3e187c70f7e1eb44338319178204ac32b9347278634c49a487710412052434d87a90c4e19e20b5c4f109a615fc278821d010604a486d85d1085e2f1c58f8bb717ba04ac063944702d510be38584dd0b7e206458688ef11d604ac32b91d5085e0ae416693c319f62c3a217c8eb11de475431d85bf28aa4ef458a842f259a494c58b457f89e2134c2bf467b924e0c649e7457f89e2087404190db0afe0c64a24457f8ba204a437886f5103223bc47591d5059218eca2a861d162a105c521929e89e31c2c10e8083025216fc52085cd0ba215fc33d835704d213c45e38bb717ba127c2009005050e1ec2278c1cd09e23f146ea8657069a2ee2278c70b09ba13c496c865717964d245df435782ae0d5c5d5467b8e1607344968f651baa195c40c8b0c8aff020c378857f0f020c6433d4fc5869a2f2a33dc1cd28923f1477394510c5219ea7e2d43725b251422bfc08306320734a248f6525b218a42bf867b89e620ac433857d0cf53d9640c8b129d7b173437882c7148f2eac1a0815f04d529060e686f117fa2f8440c92d91baa2c6c83686570f022f0a496ca41163d2286496892b23a90d8e0d980ee85a7020ca2682d3064f50ac50442d38106509c518821d02523af452588a1113e17448ea8319147e04ac32b8363148a0b4c09581cd26fa0c9c4158a470f5a3d94a2a416b8e16073426e937d210e46f4413816b0e610d8e38581cd0de21ba4a328dd5143a293c1b18f618c721b4a75ec083284e08747b085d1285a102475e82ab039a4df4415875324c62e9a75ec083063228c26ebc2ab16152fae2158488975717343788343068a07b4166826b004a47524a5cbe112962f0a520cbc717ca252e0959464929316941ee421d810608749f64945863e1e2a28fc51f0bbd087604185e10f160c7c10e47bba3d2478a3dbc1cd1ba913c65e08bbd25b22f1a10ec083043a4fac3db87bb108a133404193eb043a1edc3dd88451dbe251426584f0928b020c3dd88450cae04ac26281c10e12044c3148117282d1eee04187bb09e2251426b8ede928b020c384812b28ca044c3dd84d109e11eee0e680830de210349be882b0f5a0ab4a1947b7855a2e9a3c1c2ad17551e060ab8357058e0d0a36bd429027d1ae637886e906c61b4a31ac4e123fe1a746c144f1855a2eda1f5c3190f150d4e994834f02961eda18ec55b0b150c3e2bb867a843b020c18c909882270ab45d640a58bb24e9a041c21d014a020c18f85d3022604de2628bf48227174c56585d317f6177409b4083843a029404185d30bba2f64089835317d62b2c09681cb063a2f0c32d912d061d0d4e2e985dd063a2b2c5e1812b06a6124c9fe435395962f645fa871308024982193c1d3064d044e2e980a51596174c0528bfb043a17741a98bf506322f0c1f581130382133458d43eb8e1a2fea089c5d3014a08740418be104560a1406d82b70f321e842ee8bd909c616fc0bc812b0cae0c2443688630eae1eac3b8813f2786044c6eb435397f604de5ec831908024c045e140838ba60294094821d010604dc56543278e2613dca2c882a826f174c5258947129646942ee8bd90bb61ba437a813717ea0d4c5fd84950c6a0c9c34b8beb063a15bc0968bc30cb6101490043538ba604dc5fa8a4b0bba2f644a3894b234a0d4c5f581c922bd0d4e2ee85db0dea0ca624793e2826f174c52581c9128e252c8d285dd17b2176c2df9315026e0c9c5f5812d01860e6436b83ed08ee1fc436a929c864f1bd443541378ba6177498a8a4b0392251c4a591a517f61c2c9be882b026e2fac18c9459178504de2ee85d317b24c5452580c30b7e07245fd937d104e1fc41f68397128e516c9c340838ba602945258be1064e087418f85d3014a020c565409b859a0d0a041c5d3014a2fec2ee8bd90186138c09489471296469410e81c901062fac096809b06322ff45e184cf16361c34a2c875b029a3f12041c5d3014a020c2ee8129128e252c8d2821d0bb61bd409b421196360d445fe4137a19a2f0c09581c917b2030c271821124c604dc5fe874f0866133c3988bf1029a2c6a184c7010c5219e2041c5dd0ba602945ec80c3043a16fc565808309262fac202920727e1020e2e980a501062fea04dc12d03921c043148ebd2615020e0e485dd0ba602945ec80c309c625244a2821d04560a142df840504220c645e186570256498c3a787550f561fc4398874306160c241f683eb010603846e2805301ee1e0c3c0872d0f76026c386941b0ee20ca41a942118e0218a418c8bc30cae084493143278ba6029456580a50ba62fd45f08129043a0c9c52585dd262a0c745e180a50ba6074409584f1163650c426b8bfc89e3045c8f584f0864f174c5fa8be1128e252c8d2849f159617742e9931514962fec0e8870b09ee20ac43386f5064e51845f54327a19a4e1a0a9c6fb0df203f409240a5843a0c7c0a984c5025208740a980a50d72076479d80cd0dd24e6c27f80ab11a20c9c24d484fa86a1b4a35cc5d30bb604a410e8153014a162c0ec8f3b019a1ba49cd84cd09fe02ac058849b064e00a44778937024a045c78f43278bba1bd48d29345221502960529138861f04bc8d840a59f1a1c242bb85dd273e138c09485db0bae) (ReplayFast.packedGroup 6 0xaac621476ba5a607343b580e10e8620b49924a3581122a8404188c3118228d405d8a92946b1bc451a906d23a92a4e5168819154929b61568a1e821b043421e44bf839612fc1568a6d152628aa568c56f0556073c5548ad115262b7a53cc14d029629e283dc2b505561c348978c06a0db0d8468047f380a61fca802c03b00d93b9e7738a6c90830744385840f108125ae155896a9fb3131424d4fcd9faa2a727e5c2ad117d24561a482b5055624525adcdd716b53f161558c069dcf0ab45284dd798620ab440c8a2a986329841568aa2978f075c27f4a7994f22f1c54b44bf943e29445ad84bf098e045c52b4b5b94ba287c5288a6116b62a4e32b835116c129666188a9314b12a6e6eb8a9a98630aac6184dd7856a3b9a618c2b518612a6e6eb8a9a95270ab45494ad985562b627b2cadd14313d861558c3a95bb0aac56e4ee7855630e2550caa1220e0aac61f4aa1a20e2a8275ecebd056a0ab45054ebd942e0aac56d4e73897a10fc2374dd7855a296a6eac65716c135be2ce823899f717b49a54c538c0e474a5edc35f024206325e8c6f10dea51025e3c3550afd2f1676c80311d29022634d8088977f10342018ae496631c342ef812b16622d5c9638cb4966304ac0e687bb2619083e37d86f9020a083a044c083166202245dcc1fb176b0d7c1414baf83b2485a044c0891662020c0fd827d05060d5455d80c927352eae38883729487024c55d408994860224598808303f60a0c1b08349280e2afc18c85de957f04aca0d408981062cc40fd828306c20222521c08303f62cc413e828306aa35c41ee8a43158a117c24f43b9a4ce0ee2044c089157d2e9e38683728a330e1428c4b31816e020a55ed08d0bca422a2efcc5316622064628408981122af42ef4519870e14645b5c0cf07f12d86386940896b70ab40e581c515512c3e378827506862aea567c70d28152b1e2168488958b50142f685eb21fd2afe04485df103232da55ec2ad1032310a55dc5a704dd291e29f831c9487150418e43a78ac60e9a28fc50b0a3d290622b843c946b0d8431c8fe892974beca2b49458aa23f624a1c1eb03ce09f24a0c27f068609ba2efcb2d055a2d6a28fc50d0bbd146628c851e811332cc1568c3a810f022404381bc927b28e42008a3480bf017c1d549318b4e09aa496c021024924a60d78346922b0dcc3e1875306324a5c6034363834a0d8a43ac875267d23be093831691a3169c95b40d58032035492f48cfa6ee19f2435c7010382045c31482d28feb1bc437486d28f5307ac0f481ed25cd12e637a81390292332c1c291a503d207b418b41498bae176c37a838925aa46940f483168107020c18f8148810712e446787f50292020ca278793a66a135634a85fa8973020c26a8fcb0dea04a40a487f50b9a17442e780830f5212e44358793025a0c1a26ac0831f961fd42e785d10b9a020c09488ef122a1ea425c84d50552471c5d344d5839a2d847e6812b0692234426a84d71dcd24565b38bad17aa2ef41028401025649846b7930c91df0c6c0a448d195f61c4ca3248cf810628c2450c1d9092a13fa3fac083128a052227bc40107321fd427b484f8ab616323fad2dd24ad1ec600e83aa8f5350eca1e479396d20aa45d746d796d6432a25cc4b90a4e4f3c49344b992520aa448a4179881213da0a4c149098a05e40a480831f9612e42668aa689732b345618319157a195c10e84cb159d08760e28351232201fc1844179829213140418179176a08745fd85d117b6031c0a494390972133458e44b983962f8c271811706322f141f5812b17fe04fc25c874f17e605343984179829213340a484c502f113c609692c682f305e4265814882f31bc4041814902f217342e885bf09e2375c5858b11163e2c4c50e870d03960aa406384e30c52076457d92ef06322c3409586570cf221b443181a10f564d240a393c3161e0ae41a344f1829205e427883210d3709242fd467b8256052c3c944f181060c64a2483eb28a22d9a26ac5cd0de20b345234179843a2c6c5f083eb02f112fe0e5870d0de21ba409582d3275a187c42743eb822e072c1a891910f861f1c3a987630dad0d5e9db848c85a704ac32b94168293087404181290b7e05245658abb119a23445668ac90ba247540e98ac105a60d5c55384d50e161374567840109ee209c3f89257072e0e64562842b097e332c5638abd0d3a39ca1abc81909a22b3a169cac9159a2b0c169835709ae2b3a1abc1d30e1613cc414884928960d5c55f42d39592233446891d5154e20645678fd50c72233c553414985a60874041812902922fec1f58b1d17ee135c5ff835717a210be1a68fd487d70fac5ff84d1129a253c8ea85cd17ee2f8c7928bd106b20b345d591d924e64f5a1f5c81917ed05ae0d2848882930874041814902d62fd4a278bb107d6135c58c43eb8ba22f5c06381cb09a217445eb84e317be045c18c8bc1025604fc3a787ab0e624f0c0a3814b0572373c5e6416b8292135c0a4812907d610bc268870b0de21ba4278863902d63f522bfc2cd255913c62e785cd0fea2284095946511de23ac8ea442f8e16087458d84d112950fae04181290cf60fac26886f10dd23f541a48ebd1ec2173c2e687f523aa23bc792893087d7020c1f5416b86921b4a0a4c21d010604a42df816b17ea24fc4a1944f17f2174438681cb23aa)) (q (ReplayFast.packedGroup 6 0x4e0a591cefb088e11248144b218c0a18c256ecf7b1da6111c7c14ad98832045c78d4ad58ab61bc41b0906d1fd218fc2c74ad3973e0ab45bd4ad18642332c24e4aafa05a334c7ac4a6f869629ba52ad1cf173d28b619082d52821234631f939c83fb2a9452a808309a22abc11580db208223440fe9183072a28b482648d19d5a413c7ab8537006247cc5498d651fee40f40f591ab070e23441ac85ce955f2a9452a831f0106134411580b5016203ac07681531dea020c82790410d6a0f6c1ec902b207a166c5578f5723060ed48264aaf806e14d4541877b0eee1f5442191410b660ed482885e1148e4132554c1ed16592a9605b8178953b166c913461b85b61b4a086c61b02192a4e03d936a950714dc0fa4a7f8b3a01ec948809e94f314d48c34a73a09e3fdc828904d1d5a40d47ab8ef5202614ac0f1859d005e0df42a79285229d173e37886e90da634042e74a718c8e152a506ca71141a40b41d7903694e3409c81983b1208529be0a5878c94d3127c86e849c92cb259458d4a67a09a40d41d8902a94cb4134531d041076640d252ac31f09963dc2521cead209a3d5c7fb8531060928d68269041145b0ed48154a238e220dda510c0f319ed17ce38885f2942344f47794a0d87660ed4812496ba41645ba4b4c1010249245648a8b1892cb0d2c5e7491586962f321cdc0ab0735235e231849e91a7074c0e581c5155d22a6454834d06a22cda454cc6306962d62452c0b707b90b361b08259059a476244cc69d257d1dae05b939a8b9f18e48d245c9a4ee44449384585a5ea4bdc659457f816e0a0a25fc6fb0df2169c1378a43011e06f2194c2b5166102b631491c4804b020c7b080ad010600940bcc1fb01130d841414025953a00940448add06322b442fd4089811200945028a1b06a24eac18c8089153a174450884e314321c0444b8899010616fc5068657174e1efc3b893490d3a283c50985cf0b9a1bc42c283550afd009604181fb015a0a0c18c8349004a05e451a82ab157e2c820bcc025010602240568a2d03f60a0c1a48319157e2882012c083015a2a740bc84bf0b9222940e082ab07d60d448c887c30f7e00944a18328804b07ec012828304fa0d5455d43298f661c042c281fb05060d54194923724e10ca62e785cd0a4e219c40985d10dea30341948c0f0ed651641648c00914b07ec0e085d10556308427180c311a62e9c3e3828306aa305c0a58965034119ee0f585df83ce09e22e4c08301122a7425f8585114a0d440e085cf0b9a02b48c887bf1152138c53f83550bbe17242938319038246443df87b307d61c0404485bf157e19ec53148a9838246443df81fb0ba22954141835514e62d6c18c8a64914b020c0fd84bf015a02244698319157e29c233dd3492652299c32a82b928aa29a22efc8a311562d6c18c88a68b9322944568b5b063222a225fc0890bbe12fc04181fb153a174496980890b92138c05688d7122a0d5418c87070556070460a8c090cf60dca48ac2830105235e04188d386920a0a2efc089153a17442e48a5f018e12fc1a887071182138c4b581c101060dcc3e3858523aa07043788a79034204ac18c8a6e8b932a0c1558c1e897f2a4c5524179922a05e456c891502f225a454e85d1010602b460581c90bbe0aac5948c1118360d440a584e323221f1c0d0812b063230120bcc083015a2a7425f8915181617442f0870b03a62c8c51182ab1552234c46b8ad315aa17240bc4b23810602b454e891518161744591496582560c644b24b2385563f3440c8b23164a0d3461e4fcd965e305c610834b187b102498f4c0b83f63d924b4c2ab187915fe2bf852692cb0aac6054915897e2a742e880890b7e41ec4b28a15063224524b2d07b153a17440448965140a206450d496592ca03847ea496594f628bc542834b27f512fe54e85e1011212fc0e98fcd146a2a4c382907b23c60aac4b489650b92305283dc08303f602b47b24fcd81122a9451683511f993d961aa8282828b15dc0a24f61815a2ee254ec31915393b9e088813e96b71eac3d99311050e49c243ac87524e12a760448a7f06923af45508abf14b129fe0568593010529ae01e80ff024929665ad8ee694470aac56f49158e1a29fc54f8a6b14ea072c2718657069a4d243df8ba68ed74c7498584170c3e4ef22efc0c30182306a25fcf61153903861a68351144502b634d8083017602242ef8f650112177c54d80831542038425f8ebd08222cc4380831916b604ac32b81c91f9e050c3a787570f56203c4368fc306120ae4056876b091e29641d98476815b02b40fd81c90dd213fc0d18b0f122a09ea7e2c5ed0bd6440a070c0830176177c04480e11ecb132c54d4dd7856a1daa070c0891542038425f4b3185563102070c0991d7a0c64070476b855630a2070cb5b0256072483d92630aee1d543a180e101822cac9638c40897f02242ef8aa1097e2a6a393ca8b055a295a25fcebd0632131461884bf0aee28ac1f58a8a8bbf1a6c04180bb06322cc404180890ed6177c75e872716b70ad47e24b318632020c044876b0bbe3af477387278cae04ac1b081cd0fea187c39345df9d7a2d6c18c84ed0bbe4c042098b308bbf0ad42ef4b5b86323af46eb8b5b1dce17b49804dd79bae2972596c20f005525ae4b588c2946b0aac596476b81123d9451a80891542174404c876a9527) (ReplayFast.packedGroup 6 0xefe27184df0b360efa697c07d07811ff66e08d2f0ffa385c01b83b5075e3a0c73d8e2f0abe016c6b484791cda1114210872b0fa60e3429e8d611af3091c9bf4cf988be44623fec7fd07b633e23fecdc11a5e010474484e309be13840179135269a44648bf8e830a1614a46b083b30bc638bc73d805b1ad211e473680f500de1cac21385071af20f5441f91551c8901be27184dd0ef21ff40fa84150456036c03751359b8234bc89a87fd1d12138c26e9158a26b1104395842108aa39b2210c4df09c203d42104dc1a27a385c6e091351d0537068ae8e4509c6137c744859b077e1f6441f8b071b81457689e83d51c2d45668ae9159082945762f58dc0a2b303746e0513d876a3a0c1d78e2f0492374a89ad1f11cf516d629e85b490bb0d4492741e383c62172331c36b0cc61bf2032c0650ad60eaa888d18d229d2c8e33f8b22a20f19a42455103866e4b9287ec5150a1a163a86ec53b26a9185e30c86170df91fee3fd87d0a1b7184430786fc8f4f181c07d82c30f4e108a866c2b1039e101407350cb8e36458a85acca5069a316a4b5c71103a610344b5465d8cbe1974293509986ee06743e187531bad424e0e792b324c511de1cb8476a06f073c81b50818caa19f283dc1b307f9415e6a091351a5540de99580e6a04b0ad45114fef8e3e17fa7ebc12d0caa1c341bb87c30ea6204c43393ad263a111c33c4d37825a34da6ebc1c9028517d636f85f48907120c03183ac96fb19842454a3394662df41558a3a8e4f375c3934fcd8ace1bf27a7d3c50b1528ce15a82ad14650e9e95e82a50bba0e9a7a1d343005642cc02c82a4854f07a41534f2f802a3b8600e806e9daf073c1ba4d1d839e1c449d48374964b2c9481547b18a361ec202fc51700bd341e037805500b60ff25cec5770af62e725edc1a7035e02cc74c8bdb02464cb267bd0232039318e38691728f2f456494487f70f2d30f638e84fe983f162438d85fe981f157c2c64b078b364d9257ecafd055a2c1a605c55b27092bfe1a68afe82930e140a44beb9eb23d4c1d98f4e9703025c6b8931700552d761a68b5c966f0a641124ad397022b4a56ac02f1a39295629e8b3688b3062422c49498cca2faa468c5cb24ad1ae629b93de8b9f15aca07456582664d0226ac4471a0d0e7e1be839e8973016ca0a42218aca4f820fec171059d05262b18526826b07f40a4813515aa17ea09ac14903fa174c11286f50442191c31c863f279a04d2110c1490ba207f437a84b92606088426a88d109a213049a6894889ab13540a4451f8026006c0384519803e01c2110c1fd26061bc437486d306b21ae437d86f9007603b403884c1044112e637886e90da605242e981fd044a12e46319335024e146209acc1f026a0c8228cc3490a323f545fb45199faa506c5644149981e05241b0857e829307f428c85cf0dd2052428c93e703fa177411285d9181e1ad437886f50da61e2c28f939d0b1a29cc29485dd0f160f7c52a8c01a05641041d7903494ab016c18880710076413c81e8cb91d59147e1a4859114aa4134591904f0bc6302a28cc1fd1ee205242ee851f0c8e18e428c80a48a3f07f460080410a3e016c0384c0182921bc437486d303fa1774265822509721a5416a8c0f02f613440fe85dd0f16125c50686f10dea0e1402d847900e2187400a80a489731bd47978a2d098e126a0a4c14903fa12e42e7c63f0106291c16d82e9181e1bd419093f900e2005400b85cf044a3fbc77084cf180112e60a486490c7e07f424d863f0c72191c19081390972089461e41499dc6052428fc1fd14e6010437a80710036016402b8c630a3e4e72539c55b0a82163228fc45f072a132c260850f1e8505260a4851f03fa1e2c42785d79dc628320a4cee30291088600d8165233505260fe86f10dd21b4c1ac80cd1f9a175c16a8cf7181e1be4981826d24be020c110831b0b2229c453981fd00b20b540a481d91dad3f3601d8e5727c929565918a5493cb1e1c3e149d593aa279420c89c69ad73ce46b54fa1a12608c47e442cd859a46927b8c015003a01c27a2c05b260d3b8e02d93b698033d5c8268fb7045e3002770cf57209a407c7db822f1e892c8e7ab904d045e3eda56ecee315ba0ed45918ee09ec300f40a94ad1875e0ed484045db8286480c1b743118ac60fbc689422580b208920a4c5db0bba344c37886f90dd20884188831b15a2127c24e945502913cbe516849c9e4f30341a58b269df72ddc1a58afc9dc343f42228f2e9daf464c1124b238886112476b822f1e4d2b767718add164608bc85a90c09daf110c2248ed696473b4c770822f1e2128465918a111df5340668090209de70aa41598c289ad73d4c821822f1f6934067a5822f1f6133de37886e905de4962631c321187b0c6c37886e90dea307c18b82d50da5308616b8316983f304419042238aca088a5c0c2a9056630e242ec5a123722172559cab9055a2aca5bacb75055a2e0260ac55b0a861632608c2db062d303e37886e905ca3f5a605d3a316d917ce2f9921890af192431f849e8be7215c2f94c05810a35aa5e5cb1306962f2a600ce6716d92f360f581e704f52e565bc82ad17292d6e29d905696b314c48814b378a6a14bc7d04b318a6214dc29e90be844b1594112445388a64e0a596d15d0a7614f48184b29890612ca592d05108923bd222cc04308b2))) (q (q (ReplayFast.packedGroup 6 0xf3c3fe84e309be136c26e84d5089a11ec1f983d318ea31a40088091099a11249c18cbb03790fce26a847907e606e437d83fc87e70b7426a844d08f611e41c387fd09be136c26e81bd275e02441f980d70ff6276c644844909b60ebc687810325691fee22684db09f2185c21e801300d9135626a82dd079e0e1c083800b0ffa138c26f84db09ba1fec2218e65198a24b44ed8c750fce0f34418848d007a444a496c463070e124c2668805125a0f4c3f38831091a06cc1fe8ccd8ba20c72418c47f07e206f23fdc46302221b8426f8195033e1b6426e8c8909262ba44678c8c89ab1ff429c83d909aa110c20f872b0fa645041c68033199913561e782dd19c21ff429c800b09be137468f8449006e45043eb877d1062353c26a8c8909260ebc70f855f048e163a26acce5070e079c26284d309221fec26a4ce589c6137c26e8c75091e31a2670c1070ffa39946938443083e1cac71942dd879e041c00587fd05ba33823ffc92d0fce444c092848d0202157c67244d58b160c743f3855f09a91fee6788cc509b61fec06d87fe99e311f41d78e1e8fff17443ff84d48ff7178427184dd071a1fec20a4ce9819e46a216ec4b109560e1c27184db09ba12dc26083c9097a26ac6358c7f0892110c3148e651cd2331468f8c7d0fce1afc3478de5278a0b74672c61d0a4d338625884ab079e0e1c083800b0ffa138c26d84dd07aa12dc26083c9097a382c6618e031c2226ac6358c7f088e1afc3f386291a16376c63e82dd0d1e18749e28526925b00540138124900b004449647ff88fe0fc49f747e78aba199429344d5a0f6507a1e7c3cf09a915ce38b85fc89ab1ff427184df09ba0f2c63a848f0926132c634838198ee18a463c4107900a15cc1c083b5020e337c67485e309c613741df87e70ff2105402d803b22ad041e402857309aa1ff41c083b500b6041c0378d3e820f0ed43ff8d0b08c6338408347ff99ca016c2f184e309ba20c43bd87ff22ae1052672c3b50bc6138c26e803d1a1620c43bd87ff1b661052402c4d50a93002c2a4457389aa0ed400583b31be2152622f839489ab0ed470384d50702002c3fe8e63072a0f542208e3b083e44941df44d5876a381c005845507290e061c083b51c210f1e3c280cf00d9041e0838e0287270ecc6f8438187b633d41c0848307aa390a1c0c3811cee002c3fe87eb0e56107c9b68e688703002c2208394859f138c26f80850b420f1a083c05b198635dc23c8517075210dc8da815d0026041c036849703b24eba043c05b00df00fc9c7400b8ffa021c00585491aba150473f83db07aa33d472184830fde1df415f8dbc801715242a0800b1aae0f5471f83bf0fde1df41ed91f319e1002e2a4852909be13841d985e307aa20143028393071e002c6a38e1b1c76016c1ed8ce5006213540378d150e56374c213822b00da03c406d812502ce0b3a005c6050702137c270859b077e16cc3f787eb0e5e1afc3be872b083e109c223800b000603c43b68573150634ec9bd8cfc900b152428588051a5e350c1df87d9107e454a6a1ce3b1aee386a2d9c59b077e447c2d94d2f9c6e0efc3ec883f27b120166a18d531aee353a3a3c01b0249021e04387fc8907138c26f8d2e883f137c2708605083d021e28985110a52142c26f84db09c2120c3a383b5075e33247388e291a264b8402d8d6908f239942218605083e1cac3e98805019e0e348a0802d0066349c67880871c2d2016036802d07191d1e241850b09be138470583b31be2381c02d8d6908f2380c302874700e601b4115802d007a00fc6858d3f088e107c67f81f68e8f120c70583b31be2381c2858d6908f2380c3028d1300b64b8427184dd01b6033c3a38da30bda358440287f90829358626f84e1084e107c07880f508824c1468547478c0a330c289851109be136c270816703aa06f494c802d007a342c223841f0e8e44fa241c4831c22381c6b087730ef61f643ff83bf1bee37041ec8cde9b83138c26e8db319a210526d9c0dd1b45358670885431a7e35848f98cde9ac3150c69f85291062342c01d84630312049428f822b03e533a61ec8df699c300f430284df09c200c48f987730ef6200c39d841f084e110400480f1228a028a043c08701da4012668c5eb1b451416287850b19a1120e2a185130a22143c294850b09b60ebc6e085051c4a331c6a98f6900b600e42c38e63090633841c691410882348c8e1803d020612bc01580d3037a06149c14ce180b6144c28887cd0fae1f643be83bf1c7620c4691803d02060f340154cd188f20eb400d844d2369161e26f84e119a114162a184df09c2161c6a180390a0a387c668c4430c0a358443045058072143c2948cd119c207946698d650882112470d85051a1d334666888610f9a1f641df83d91c35334622484591a1d161e2a185130a22142c26d8f691ad24b8402d847919a233146a78ce90882112468f8dd3007a161c036849f019e13ec5d7808722d933a601c850b1ad211e402d88610fae1f3c3be87f91b6633a435c8831045646cc68f4db3807601b427184dd01b610542f58db299a3016c28985110a52137c26d84e10886181420f872b26f21f4c1c69141233e00b401c8cfd19a2013c6a3808d07e201b470bc02b01da03f26e0c5430a52142c26f84e11c5a357473b8d69007211e473484430c0a0e346b0d1f5083d) (ReplayFast.packedGroup 6 0x2c626e84df13b6138c63a84e119320e240488107001602c41fe86f50ba2329c2088a951ce24f1c4278069129502c626e84df13b6138c63a84e11932024400581b3220e122c37a866507ee02561e585268123138c26f84e109ba024404a815d193231d4058847907ee2dac2e88a950822329a058c091012a138c26f84dd02ba31d44ed84e119322774058800b0ffa136c0b0847d074605543c281b9019e2a542088ca7068a1adc8bb88ce868b138c26f84dd18ea135c655862919521c6c300420f841e380c2248d1e841f110c347410b8882399422184470215055626e815d012a137c04884e11932138c63a816107460e9423f847d0fda276c4ee80b10882002c37886fb0ba202941fa8ca70c3a104454a8353275e083c1a28b4f253205541ca803f007a442c9198b9b181e2b721a2c4df09ba02540ae84e318ea17446538411152a02c40b3834486a707541a2c1350d6d05861fb83f90dea06cc246415d868a0254048800b09c213740b0815d07120d4c2608ca513ee16021a9c4e109ba0fdc23c835282bb05841a280950122002c26e83f314d60e140ae878519a206bc4fb86a70965057604886f1096605641a2809502c20fcc53585d10162041c00587fd09ba29d420884c1153e27dc0ae4a75868a174404a816109ba130465a468f888e342a1f9c4e109ba0d4e2608ca482c302c42208095092e02443478a8300160254058834509ba29ac1c2816119a2264c46e87e10986241a0b0c00b012a02c41a287fd020e02443478a8314d60e1423e86f102b20d4c25985d109ba104453a815d1326241c3f088dc82bb05740b0838508820e5488583f3181e382a1a9c5d10de2065426e89f118c22d5c052835315f129d6378819509ba22f45148a75014a28541a9c61d022e0d4a347c00b012202540588345088213741c4849708f210cc1fb8b6b0ba2029445e841113e115261fb8b6b0ba22a442088ca0868b138c26e809509c231c43fe80b1098231fc3148c7d15ca19844d689ab08820244083800b09b6066c36c8aa908f212bc21984ad0a92130c59f87e118aa0da45a98c7b0fb61a3c9e291670a4e46942d383dd18360d1404c8349055a1e325a9d1d51a591f8608b87e09553138c26e80950162130463f8ae50122130c59f811715061f8462a4a8382c649523f0c19b032a067c1a7920502e91d462608c9289ab12f424f40b1812a041c26f84dd09aa02c46728c888163025427184dd016212f463540b18016024404a84d509ba02c41fb838519a216ce25e89c0816312f42e886f10dea002c048809509aa13744e089c3191e0294208843315122f44259861d019e0e940d18161155202c41ca83dc8b0310cc05244d5812a138426e8c8709c2137404a831c892b138426e831d89be12f464c4095896e025216ec77d1505025618e871d092a025404884e309be066c0ca86d909c231bc6428aed0fda30bc26684cb1696327c1a8921d0ebe1f0416e8375055a326a18ec0950ffa12dc26f84e1193a13142658c850c52327a04ac31d0ffa041c048849309aa132c26f84b7099a0e041fb839708f202543148af716aa04f608b87fa812b041c3fe84df033606540cf8cb115ea2d4c08b813d0ea21d543af87e1243a0edc35f8094863b1ff400581070122123c24984d50996137c266831d09f612dc1c087ed0ba216046568af516a6104408b8a971a4e033c7b04581820e1ff426f8629186e1604657438189c6137c1c0431d89c6137c18e855b0bc217442e9858f004a36ac6de85330b6618a425b8c7686a70ae41a94cd187ee1e1423c83a3035e1aac2594a6b97a20fda496ca870822322a355c6ab0d5e149a26ac493020e12dc26a48cf8e2e1bf23fdc6e1032a067c36c88ce89ab123c26f84d48fb738a41d78e0a8b031b840ca86d9055a19f403f8a2288f7110424f43cf819e0ff2085ce0b26a6349a048c4e309be138426e809107b2042c6378c9909f20b7464d8411175e2a3a16ec4df09c2138c3008c6e8217138c27084dd096e0f246384095888639a2048c3d5012238441ec8cdf05ba137c26e810b012a041c705800b09c61384249858b0b2215342af8561045637c46b680530742091c3ed8d3f0efa1ae2085c091020e0f5470582dd079e002c085849308f6163c2c085d3004a368a2c0c4f90bf911ee2af8581260601cc8bc83d282171ff427184df09ba31d4708819f0db2180438b8cab0d7e496c578409599a2329a048c2dd079e041c005847b012206bc04a83d30216124c1d787fb07fa333471447fb89be1ff416e810b091e124c23d8091099a041c23c83f309ab2ba44968c8c87e711242218a6b1a3d042e16e83cf08f6024404a83d3035e0e1c26a847902160ff42e884df09ba329c4ed810700160fca26ac4df09ba0b7457883cf08f6024404a83d3035e06b41c3810700161ff426a83fd08fa0e8c3fd849119c11fee26e84df13b606c426d8c890ff61124221817f1a3d11ee16e838700161ff427184df09b613740d281a7035213ec4ed8c7508f613541fe847d074633c464484490886347c0c287fa99e3137416e84fb09be041c672c49115e23386654892d8dc206540cf86d922611fee26c918b093d135637a83ef091911ee005810705ba138c26f84dd09f631d40d3847907fa17444ed8387014a159465393c707e70ebc2088e29152a442c427409185ba)) (q (ReplayFast.packedGroup 6 0x5fc09244298a7e132c32643f3999214fc300858a8783110404a8119093e05ae1c3800b09be137424989db02d60ff41d183cb040f1904293416b93b60e1c32080a482330254005816b0c6e137c00586130c2a180c26d84e10782279c4f48af50852436c1b6836b06d201146b98cc5198232fc1f98c35189e317c10380fb084e046412687288853137c00585250a4617441f78a47195a15942088a97079a0f548858b9d0fb50fce1778cba8783110424f83a500161b8426f84cd155a18e410e8af6874b002c167c61f0dc206540cf86d9042505ae04a87850ba2002c2878c0b0162180c26f84dd059e329c4ef89e3092632b41da85750ae205ac9ab8df70b364a0c1df416b8016143c605816b0163002c30986150c0602c2167c00b0c26185430180b10bc605ae1da93571c2102c626f84e11c7e374473280fb084e201c3f483bf1cfd025600584e309be138405880950dea17542ee816b0c06185430980b909120fbc0d68e3b1cc6373407d8427100e1fa416783c10906364c03b8ced161e49ca0b5c6f525f61754220800b102a0e940b58545223200540a4416b80160fcc0b580a4812b02c4220800b09b61e141fe810707460e941c883f302d60e1c04a43f389be137400a89db27ce01b21c8c3870a8a446400a8094816302c48864107a1b6184c30781b5091102c61c0800b020e184c37a92fb0baa176405885268703002c107c54502d714fc085ce07076a39c2083c6f5041e02e2058c6f1016206b41e48b2907f102c62e886fb0de21bd426e8489096e27c420888bd016212bc9d740b189ba12dc261890703da07ac0d184c1068e23744fb87e11325002e05884b70015024628b851b07460572005c0b10122002c0838353097a0e52083c10b0122041c2af8e708217042c689415d814a0fdc1fe83d10366441c293410b821602c40b5843308520e24048800b02ba0d4c88c83c9002a02941fb43539c0e0ebc712415d81620f240ae87ed02d60e8c085848101620e24048800b09b6331c1a98785019e0e041c882490b1d0e4638d85890dfa3cbc355438189ba2a6c6db43538ba20924427416b81620f240b5815d0abe35a20b5c4e109ba1522085c0b10792138426e816b0162041c00587fd07e60d4c25981af0f0a174424a8c870c52042c651831f109d0d4e05884e109ba05ac4e789d1020e002c3fe86f10d560fdc2af810b097a321a1a2c1ad03664e94259416b8162024405c816b0dea083e37883ef265e12220b5c0b102d606cc886416b812202e405884890dde443409ec1af07e212ca05cc487090a06cc37a83fc816302443fe800b016202e426f84dd027a041c0b58ca9068a0244058846f07aa083a1a2c4df09ba04443fd8af0841f02e426f84dd02d632a4058809109c2326489d8c4b09c631d408386d9041e122437a8785019e2a548978af0841f05ac26e80b909be138c63a800b03661e14666815c82d702e426f84dd016202442708c990cc21224337844113b6138c63a89dd0ffa398c302841f100e200c3f4885902d6381c29c862e82d7138c26f8391222601dc1e683c11c7504f626f84dd1912398c22184471c0e4d4c69140b98122137c0cd8195033e138426580b9193e04f464e8c3d03ae13145768b4b190a045c1a89205243904f627084df099602e464f87fd0c52131464240b9899602c4048810700161ff409e844101720e140aa838107460d14085858b266617440d281d70f0a12241e583cd07aa1bbc3f3820f002a1ffa0aacc3d0cc205aa09ec13d012202c424481a509fe1c7c61e84850996002c3fe84c502aa0e8c2c5815c827b024427184df0dce1bd427f81a7027a1e142628c68827b024405886e709fe069424383850cd2198433284cb00161ff426284df02aa26f404a40b989c6137c05c81a5034e075c2458b7d0dea0ff46348c7715c604f459e40b9987a13fc37386e90e32122c83d8154816302c426280b882bb02440838e70817302c41a28091020e002c26d80b927ce4cd40ec86ed0e3a4c2421e851706a502e605883450122002c27184df09b6133421584ff035202e40ae8ae3167a31a408b8d23007a4e0a0aec5d1085902e605c80b1012210ac26584cd09be1384496815d193619849dc869682bb137c2088a99144e0fac50940b98162024421584ff0352132c1a2800b0ffa137c26d81550172104421685d102b910b61c4861707fa1e1421b843d07460f2c0138526885702c426583450122041c00587fd09b61ba4376871d09fa1c7c0aa930907fa10e41d183538b1639c21a2c0910ffa137c0d38c3d09fe1c7c38c84c502aa033c05c841102bb322c6568629195d055627184df070231a205cca87152e18a454c40b18016138c26f84e109ba326463a80b1074a0e8c24081550372033c06983f1152a1044653815d068a0f7405c8bee868b137426f89db09c232641c484db005610d421685270d4a0f7426c80bb17dd057626e84df13b6138464c83890082504c88c415589c6137c26e8c7502aa1e142708c99016212041d189db07120244083800b0ffa136c1e583cd0a4e186421a8e7102ba0d14654871b0b121bf43318b9b06da0114625820518650d1626f84dd09c232642158c8909b618a46558cc70e2e185a0aec4dd09be329c2c68411152a137426f89db2215055626f84dd09c631d404885d10bba329c61982ad1b6d) (q (ReplayFast.packedGroup 6 0xd345a78c5d22121e0415c93c3189504f626f84dd09c2326408c866f001617842088577152a033c73f83c10a7e162a083c09109be138438f81071936104454780cf0ed62f9a083c10701221c7c08c800b0c3e1b8426f8195033e1b641098af2820f024438c81190cde02c4005861f0dc21b64083848f0cf21934437853f0f92065436c807f06ee17b473f407f8016187c37081950db2178c2f5807e820f024438c81190cde02c4083800a823302e4048800b09be13743438ca8817302c4048800b0e3a1c6405c81078702131432640b989f20242058c091017213e404880b90e3e1c740588107023104ce3629269174d0466287851709c2137c64d8c9d0b1615dc7384107812202e438f871d0016184c28785170dd21b9c244858b03661e141ea810a817302c400586130a4a148c28780910dda1ba437384df09c2137464c80b9091206b40d281b302661e141e6863b09be136c26e8c891cc60e5495a8e07088a348a05cc09100161a14005863b093d02c6005861301221ba437283c9012b0fdc09e87848123002c36e819509ba025408381190122143c30886130c1e054c0b080b902b22a0c1a2813d09121e1423087510ba22d0c62b8c8f18160d3c05885ed0bc649b205cc00b09be137405c415380160244083809509be13741e480b98c763222048c119020e025400584dd0172054c04884611382057405283c919a1057626e8107012a002c0488461017214fc8ba8c8f0792002c2a2861f0dba066c0ca84dd098613041ee8b43192602641a8842881230e0408c80b902a6041c04a84db09ba16cc048415387120e1c1c28a6a81230294048815d0d56149c1e887850372054c37e40b98232041c04a800b09be136c26e89dd1912276c22b846908c202e41d1810b0702029429381b50dde1bdc3308390836b12240d981b50f0a16a437e41498c96149a08cc10709c2137404a831d190d041e2628107012a137c27084b71909041e04a800b020e11840a44107896e046427f84c5034a036c04a800b09be136c49685d10996041c1f8820f0c990466005811908d211849f393b90215046604a84df043a4f9c08c421d812a052625b84df092632341d28ae8823312dc5434095812a132c0a4409589c2046404a814909be12dc64f41198232052404a84cd07e61b8410e43f389be138425b8b4a8293025427084dd07fa329426f8c990882002c30f86dd033606540a485450a7e45d465083c909860f745a6809908520d241a78c5b02c62a0c21d83f288534b148d04149823219bc220800b07fa025427084dd194a137c64c861f0dba066c0ca86d90c9a184c1e484c315062d3462d834f02922bba1fec4df09ba138404a84c119310fd60b183f38d620d0a08cc0950232328c00584e109ba273c4e8861f0dba065436c86410c7e18dc65280a507e61b1443e87c923210fce27084dd139e274426f8c99069242d45f48e1904be19748b34119896e0462103c3510291046604a844109be138464e8aed02d62f1c9f38b4b151e045c20881191a46326c2c491c08233025426f84e1082245d464d40958882002c26f84db012a069c0d981b9019e046410383f309fe124c54b8411099632b42e890db07e219321f9c00b09be136c26e8a951952104465385d121b6083c34485f6841f19840058489087a004c93785d102161624683420782320254103820e87e314fc2fb420f89be13740678a950822180465342078cde11040058207041e15141ea84cb26ea0582107c095019e4ee410743918c023d3a107c393040f02540d384ff0cde035c06781b90882002c26d83f507e211f486d86fd0d9219342a2900507b901fe1bb807f0ced054e37784810279046608c8095098212dc0dc84db0016436c22081530c9a127c107415382320f241fb8095098206e426d800b21b61b740cd81950db2137433091670dfa1abc1d18385096e187c2618153040d046604a81b30882002c37a85d90baa0fd4245848d0712184c08c868907220e4a08cc6f5012a06cc1fa848d0016184c22084c10c9a15141f94095812a046423d816b0129054e4fb88dd120e054c4c9416b8d1a002a08cc4b70231054e1a78149a586487208cc3c1012a110400584df023205ac3c283f90baa17441c284790292124c1c88153195a104454b88a517e50e462a29119002a149a0a9c00b0926291c22084df02a60ed42bb8af309f613347b08b51022e342a0a9c4411c1639942228d27007a13ec2668152829317442ea800b09be13744ed8ca7029210442a285470a7e2a541ee80b514e213620b5c38702320f0404a844100160e440b5843d08f2009c1fe80a507e714fc1c9416b8016110408c83c1072205aa1e0c5d907460ff20b5c095023205ac1f983fd07460f021f9c00b0ba20fbc52383938fb60ed41c943c1812a0f04220811902d6002c26d83fd07e60dac214842d0856382a216c53f0632163a214c09507fa11f426d836b0dfa16a423f83c10232002c26f856f076a13ec36485f71c221acc2f192fd15e62d441f58cae87e702541e0811902d60fcc27d809507fa11f426d83b519861bf42d4856f08fe046400584df0d9217dc70886b30bc64bf45798cad16a231344358cae87e702541e08441023205ac00583f30852382a1f9c09507fa0f04220811902d6002c26d83f3085210ae73284451a4e00f427d883101fa) (ReplayFast.packedGroup 6 0x20208fc59b0a6a0dec02281e1037233ac03e817101461cd439c873d0e761f643918749108e1dec1e2804d023e44ac8a784a108821ad46a8803f09b24e6c0364209801a07e61748e78801b07e46f3800d08920b9c69041f98416354401c800d088639849b88dcb0c0e187c29a837b008a078437983690dda0db41a486bf03f21b4c3b987770f42210c8958e391ae636442ce8325058214241048c168417003422482eb1a41003629a837b06d20db40068d911ae238e42cd820b19d600cc8cf807d0f9a1f5c3e987d90e9a20f41e28d2b07be10cc69088030b3601140f08cc70586372c9b88e610c0a03d42118b2109460e7c284862f023a195469b86bb0aa6205a161c7a103c2181c07985090e46083416144338efa01140f091f31aa20b7c6e586070a1215642a88e231ed239ba105d39719a63542006c4330b3a14d466380451a4210d48cf8cd3001a35441058dca886b34842ce85350716331c02288731b964504006c0f30c0e00dc1bd81e10f9a1f5c3e987a10a121d34006883d05860b142a98821023a18bc318814b065a0704a00443399a6354429a8045086a0e346da8287107644a441f8432886b1f4442184338b3a20241788de68417167429a838b06f601140f082df26e221cc6908e61006601ec8cf80f50c0a1f3439191290a12082c9e5442d9d7e0ebc75b442b88d62012214c4e925150ff628b850f0b1d0fee05d8bb887e7033490f43f18e3e17f2166c2b5081617ca0c9c0cd0ed5061e83682cc816702cc5dc408d83b202341fd86e90df617640c393e681d30d549e040e381c6064c07443d18e121f0c3e2886710a217d433e43a582561d9a1d1c707029a1e32164c66705920c5a1c9c34b2436052c978409b8d5a026a1c8c06525ad0a4e2df80830525088e11187330bfd0e06158916e8583181c19282c0868b0abc2e1885484e314dc13841418282072c95942cf83963f5a153c5890bf509de83c9077076641d204ec031229e1cdc04e42718062365a09ec13d213d091e83f908907c2421210ec1eb054d083e1b6871f0ba61bf2103c247059e21cc6e18cdd1b4209c41038d85043a383c1b486fb0dda0db470485f90bca304c1928dd904ee083a123c247043a09c413d82cf041d091e1a282cf10e6370c66e8da104e2081c6c2821d06d20db413b82471bb20c945bb4345859e21cc6e18cdd1b4209c41038d85043a383c02286f306d21bb41b6822d1a7a09dc6ec82ed064a385436986bf182d0b3e138821d013209ce9c5827c84e3087470786f30dda0db413982cf07020d1469e82711bb20e4417b8e150da61afc0fd8b7e868b36841398cdd07020b3c1b683691ae237d4707859b008a1ae41a287730bca1dfc3ec8e091b8a34ac6f783df1ed10e461a48369035206c41b6818d03f63bea1c0c2cf04e6337410e8e0f1b42011437986ed035206c41b6822d1a7a09c41758dd91a12063417681711c2a1b4c35f8b2e859f36841548da105560b3a1a9c02f02e2028a1a2c53704521ae2167c27319ba0db41b48d711bea383c1678d3d063b1ae40188f750ef50b3e707827319ba08741388dd9063a0b3c6e1431d86d20dac9b782e105be380470a8ad51a110b3e167821d04e237641b683691ae237d4707859b06fe01140f086f30dda0dac18e82f71c2a1b4c30386bf22b607ec1048b82863b0db41b48d711bea383c1398cdd0b363684684802f1a821cf442382ad0b6d0b3e707853305da3852139cda1008a08741398d3d045a383c1b683691ae237d42cd8dfb0471087610e935d06d23efa10ecda11b0a081c10e8dd905ce08746ec8e0f05ca34f48c78080843b0db41b48ba90de61bb41a4834d064a2edc30d8dc2841f0b9c0404207808a0a1c6c241b58abe091c2a1858d0b1e06b638d85fc833706ec27281ab09d6066a0b5c0ef02d5066e0778a8082d717f4540415d9b1204720a9c24124d504f686c844321a104667f681f4820f173c06c8064816313d48b8902481232074408407fa3aa17fa005c0910162138426f807f09c6041c6378493001631dc1678ae282172f6c8d44107896e024205cc41118d902c604884b7001602c4048807f0dba138c26f819b032a1b642348c690c3e132c2668c79167a081c57140918016041c058846100fe02e426e84e31a26145c04884df18ea002c08584c10c99042e083816b0161041e048839508d2002a05cc091001602e40588469072902e626e807f09c6002c30f86e1032a067c36c8ae50172084c63e40b980161a249ab8392816301fc0858f6906a5025696286c48123002c29f85450a1601fc689839280ff02541c08091017201fc05886e9001613741e484c30d9a12f43c28107035e033c09e8119196a104454f413d991e1044544411989ba02e404881530dca002c30f86dd0336065436c811902220b8c17a923f068622a208cc4dd0172054c09e811882a72d5c2088a28827b025408b8d2282332be42088a14820f1c6c38b864c812b02e403f80910dd21b940058685079211841fb809508f2126203fc1070232024426f84dd027a054c655871700fe329a0a9c119035a21bc3e488630f56041c04886e509be06540cf84dd02a62e9a09ec119035a041c048800b0c3e1b7426f819f0db213740ae813d194d057638b815d195506b6005861f0dc21b6433c415d8dca218c43287ab10921b0c0a9c34906a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x152a0a4c26506da373c39086fd22061ab40a482f8862b04e41b681bd062a0cd419e82f90dfa215c39045f18baa0194039805b1f462ebc038803d00fe041c2f885f318ca32cc7ea8349069a0be442b8cb68be701945d791fb049603bc96591a9037e16046308af916ae15f41a5814b174e2b3c3df86db25d917c68c085d580fe016c96793b7054a033403945b3896e10f203fc07f00e506d6163831680ff01fc0da805b00e200fc7d18581850613f61a48fd4836b06d42e785fb0ac90c1e2b3866d1ad101fe02d8f711f4606d42e7838509fa0c1c2c083ab0a16145ca1f807f0ac916065d7943e860f13f402d8fa3060e2ebc5b6430789fa2db402d83ab0a2e142c1838f71036a0e5c1c2807f16de2dc45af85d516c913f602d8071007e3e8c18385cf072e160427e85b280ff1c7c03f44fd975e2e8455b81cb05ea13f45cc45d58aee100c93c88d08b6713f41d4458180b601c401f8fa3036a0c1c2e784fd07522ebc24e8b2289fb0c843368a2d05050ee63878577077113ee85590f108923c72104c57d077106d6183805b0b223da487e8495036a17f438f87171f46033c07781d500e20824a24854905521176585881917610cde2d5833704dd0c1e22e83070e36125434a85fe860f016c3c58307181e14342a180711f460822183c78b060e033c02d845d26e601c47d1803f01de06a4349868309f612441d685630f0a1bf41e484d1232e09f419b828289f71174346830700b63e8c5d78071007e01048d985cf092e11e427e830700b63e8c5d7878b19d22b4c02d8fa300e200fc3c5808909f513f679c8add1de50c1e02d845d0b9e3da41d48071007e124c56985d51ad62acc183812b06362dd222ec45d0e3617f424ac5d11dc5117602d878b08ba03b4038803f092a303c2868208892b016c22e8071008203b43c5858b092a13f41e588a489fb01c401f878b04133d9410444fb95fa20642c0449580b601c401f866f0baa13ea22ec05b070a16cc1b180ef019e03243d883a90756142c28a845d00820e5424a802a88bb0d8c22e80ef0192033c3c584fd114917565698401081a307415492a48b6702dc3c5458b83b230f22c4c923055a245a2c0cb7f055a2e922b2c5650f1515d6095930c8ae3227415589168acb3acc251c08305e50ce615984a2862b0c5419c44af895e2ae22afcb45191e206464a4553895613622a4cb6d15f620645b945478a8e2ce41a88c668a8f0d2c5ae45459496214c5fa44fd89560f4a27dd0ef1f2243b4761935b057d13e651582ab1655136e38e8bc6895f0ac450b44a3940e0ad455c44999ae20d545c044958cc22b1a242cb3114aa3e042958f7e890318cc31e852688ff11fc2f68f2c88ff42b42f590be88fb3e345fd447ba0462af212ac2870b3a4ec4003825488df210c280445d8cc2122221dc2a90562295a133c51d04cd10de15982a90562297221ac607058910ce2e98024873f1b9c37a85fe84af0c94699825685eb04b48968d3685e7033415242e38e3a124c9f342e183a24df2160c6c1109a17c2138c66d28210436255810c84cf097443c425388ae184c255843c81c74854071425182960d3c0bb4209802200ec01f923883f3092487641e58a6e08b414385eb25d1047e14393ca801b07946e5811f001a081c1ed8ceb1cea07e473c81e51b964dc4730800d040e1afc2998ad51a420b7c6a883d5153a38e20fcc1e51b96003410383db05c233ac6a883d51cea094471c41e584123544175800d040e0f6c69082091aa207e46f3800d040e06a40d88ceb031a05c40f29369041235440fc81fb1cf2379c02286f30dda0dac1b68e750da61afc5848b33040a2cba0f2c1e5041307e4104825303de003410383db0501094e006820704a600c41ed8cea84a70db41b48d711c7239d42cd81f91bce14dc8a7877b0eee1cec4218253101239e2129c537001a081c1ed8ceb00fa0d4c1cf8d2084130da41b682091b2235c49ae8e751c7233ac128c2711c9908260fc8de7008a0da41b6832504a22ea20fcc2e71cea094c1048ceb05ca35446908035008a0da41b691f30a6e1dcc1608d911ae209a41338e390b2a01dc1bf82c303f10b061728d51041233ac0228251231d094e1048ceb05ca354469080351cea47cc29b877304fa01141b4836d1ae20ba471c8e7906fe166c03e82c2841300341ed8206801b003473a411f85aa379a006c00d1cf2047c6e582e126e20b8c6a88e611a421114669411f801a39e408f81e585da354208fc11f22521dcc0f2411f823e36440068e790412354412982f31bcd094e2ce8045064a09441294209823e364429a8039041202641c581ef0102003473c82f51bce0c943b7919d1cc238e4255845c8413047c6c88ceb0582354421982091bcd10ce9af91290ee647ca160cceb0066047c6c8800d1cf20b041798de702e20bdc69042c1808a4d8c39a912904a24f2a08fc00d1cf214d41c58369035206c41b68d711c7208246f382c1023e10d46758433031910d604c939703120202160c033007233ac9cb8d50823f08246f3836d06d235c471c800d1cf214d408f82c119d610ce1cf82f71aa10e7e03e859b23e6489c3b9877b0fb21cec1e280a309420d3c22e876f1cc10b061b683691ae238e42cd8045272e35446da822d047217ac726411f8412379c1b683691ae238e41c58d2101e6047c04c820ba72e) (ReplayFast.packedGroup 6 0xd3c4ff84b713de0e94951896e874b138c0a583850712172c06386e3106e1f8c43889d91996261447281c107490d3e27186330dbe05241d389cb0cc61704371875911ca17c47b941498e6e0e9c46d8737020e0d3c31987010d3e052c1d381c102921ce431b89590e8226843a48685018222ca3a4c385070e0e2443f89c3096e05841fb86870b7e46223a0c4e302dd18de1d381490382083c4d08fd50976138c4e187c70342064c31b47398e6e0e9c49b4737869e18cc380869f0c521cce362872990fa1f2425d46e19b0621c2083c633074e0e141c481068dbf132c36c46dd88324fd2083c6550cae041a36dc2ad22dd1b661d3849f003d18ce319801e8d670f8435946338c661b0e1d3849e8d773c8c2218f0c8c670e9c29185110996193431984cd121a07c44d983a7139200a41c18017070e238409281170d1e1acc35d8f0d07c23c2a35dc443075e3c8a359c383070a3c542218f088d1f0e141c383891e323c6c1f08f128c67253c3198383070e2292319c383070e0f7431988c3096e27ac0a684cb14061a3c4fd809906a20ad43c646af8afa2102356c401081a26c2353c8270fe220ac4098ea3073206741f443a789a20e9a352c70b23a1198e1c283890caa198a31dc63b081a27fa31ec38707121dc49a4869d0c7918ee20081f1136d13de2e584f68aeb0cf431d85771a510e9e2ba84c5074e134c484433d870a0e2432a865706791a3e381870113f51a1e27084df13990e9e2ba83a7098a27e21d3c575098a237c1d389f48d0b0e141c38b6a874f0e9c963465d8af242022bac65d103215d233ec34f23bd19de1c2838912ea332c4d245758aea134c4644575839a197438287bb070a0e242ba8ccb09a6240c096930c8aeb15d426988f48cbb23940e68a030e16478c41587530cba0e141c486750222472c33b8ccb0aea261233bc4ed093919d60e6870b23c620ac3a9813f0be30e141c4812d025617c2332c70b070a0e2433c93930cc7195c2f841e3870a0e2432a865703c505be2e5816e8cbb118400f464b876219d2322c2b327450b362e082cc8c830e64468463d93ba2a0c4ca463b8b82170c4d6820f12c118de06188b28c6713344864625899a232230dc1c5029a05d230bc69d0e0e1b1230ac3af21ad07e60ab833e803f007c28c81f9070a0ebc1da824921a907e61c290c9076207e228cc0170a311846a2283af076a4352307cf8707623e6a09ec383070a0e2409e83b121f2110c880460393aa104445b401f87060e1484f801f002e01c412490b9076642aa0efc1df006201f492345f783be14dc2cd931b229d17d629e8d168be73c3c85e8f2b088a43ea2f8c985199627620f8c385070e07c22eac1fb0b4702dc13c456b826a484a189c313044d155604c8250874f0e141c4812b025a0cf64bf8ccb13a108d638584ee83c723d46658902812b0d3c0a5869f0e06170420580c309c6094492080950eba16c43d987f10ee21894938922d274215540f14233869e4cfa107c5dd070a0e1c06c83fe83e317441fb4149870a0e24095812d020f25e466589ba80ff01fc0838149092a07c403991e507e201942fe82530e2e485c0ea8548820f01fc2ea8149092a0194129823506da4dcc887830703e24be437e871b072e083c37f82330bf6475c29481070e2e4b2c03993d700b60cf4038802d242e06fc0ea8785077a077c12585e123020d0c1a4914f0ee61dec3bb87d510860dcc3e188670fbe1f041db837b074e2d8436d86df0ca2194c28485a30a024fa41c643a78be22fda11ac149092a175403283a700fe0db49b9910f060e07c497c86fd0ade1c5c37f820f04a6080c039921703aa06fc2b58b1917f212ec4f282348be32ffc40c8b1c8ad7478c415878704690e9e2fd8148867b448c08382a285a30ac450e425380b63e8a0f8c1f100fe05242ea8107092a0194101805b072e01cc1f885fb235217f49508fa30ade35e446986ff05060d248f784d90882094c11a8cd306e61f0c3ef83b684a7234c3c487c506e507c60a484950bfa01fc0a485d5221e0c1c11090cb0bc20a1402d807300e23e8c06d803d008200fc15b87990f3e1e6c40187d50eea041c0168065221e04e42fd91d707fa14fc0f8852905a2110412942d188e20b4423c838d1da63e0c6b18f7a85a33df47ce919f1d3d094e009871f23de1d02056c34d0159088695e92cf075105260a4807f1ed24b3c8fc831b0b21052603f82d106da4dcc02d838504a601cc0388fa31ee2033402083a7062a01942b58221221e47ec5d783070636052412e828301120d2417487210a961bf429386192276127c2208fd5067a2e7a0a4c05b00fe01cc0668315221e0c6c8c083071f4601945d791fb044215ac038803d1ee24c0c1689373070a488c9eb92212596400c0a484d8862b4b3c9db82a485a3016c9bf42538baa094c03f8065221e01cc02d8fa301124f5c80192ca84a7175495e910f02720c1c168848900ca01cc02d8fa3175e01c4020851f00fe47ec110856b020e03bc0ea87852442094c26c854b12924732168c05b00e201042ea806500e63e8c5d782d1062a127c220833d88fe334c05043158636443a168c5d5221e0c6c2ea92bd00ca01cc02d8fa3175e01c4020803d2606443c183807f23f608842b5810703d20db49b98385093e17c49248265062a068c0a482d10676149c37e87210c8a)) (q (ReplayFast.packedGroup 6 0x41c07c86330c521c040b080ad070e0e244ca833d1506277434e841a803f03e431986290e02058409e84e302de148c28883a70c9a0e141c3801f067a0c2443190e5219e0f9431e401f803e065c1a8863301f218a4380816f0a4614441d3864d07060e2485890eb0c4a11140e582d3099a23d20cbc3850712332c1d3849a82c30e9c00f84ed093d04f607c863302c204f431489b7033227e209ec19702c203e42918511074e19341c181f10d864eec09e90bc8333083c319896f0d0a07c446389ff0aee0d120cbc16101f205bc0568633070e0e244db8989135a2a0c11a89a91056209c40988671036066433b8655083211d40cb91da8333195c1844161870a0e1c1c4837902c206621bcc0f902de148c28883a70c9a02b43198387071226dc4c48629150643ac4d48419134a133431b419981f205bc0568633074e00a400b83870712041c314899d13b2239454184cd13de049456c8910820f03e40b785230a220e9c32680290706005c1c490b121d6111435d84cd024903e60b780ad0c660e9c1c38389020e26344e58a830e0226fc26f869d01f22684107868503e2256445989c7055e170c2bb884a81f30e9c4e580f9099a23fc0cc85c10b96167a0ccc3a707120e1c056898d150626fc34e84df0c661c0408387710f7e12ea07cc38702de0e0c1d290a5074a05bc31983a713960e241c380ad131a2a0c4df89c3046a209c3f8881b245606641f4869d094a03e426f8701020e1dc42e385c51056219c447837907c6189c310876d10161a9c21143e38c660e9c4e58701020e192a1d2c3a713860e9447f863302de272c1c48387015a263454189bf046a137c38088270d3a041c3b885cb12b217042e385c51052212444785230a2219341bc838507ca0f9c2ba83e30be23c5446b90d88be318cc38083a7111e0de431386210a121f349ed911507e622ca2bac383070a426a1f1c69d0e0200dc1f18ddd0d810f8e31386211ed50e961d38389070e02b44c68a8302ce13620b7c0ad0c660e9c1c3838900160f8c083898d13962a0c38089bf0d3a05bc4e183a5134213641c38383081222cc05a83dc82df0e9c1f189cb070a0e1c1c48575199605844bc89a111b604ac0b784cd11fd05be1d38389070e02b44c68a83137e1a743198701020e002c0a681c102de100c2cfc9592546271a2bac3a707c60e141c38575134207c45b589c7082222ca2bac3a7080610144e388b309364cd21f1c5230a220e9c32685f107c6167c2ba83af088a0e9c0148017070a049478a45758be20e142cf85230a220e9c32685748b3f0f8c2f883a70052005c1c28389088611241d781251e250f8e2f88633099a0f8c31484490b3d13ce8f584f28aeb0e242ba43e38be20e142918511074e19341c483e30aeb0ebc86943e3898613342f883e30a4614441d3864d0c661114301863b083215d2301c383070a0e1c1f08f1503120f722f8c6030986180c1f1863307060e141c4862b0c5213344fc85f1213a0f844db868503e2231c20989fe8be318a422385f08c57148c28883a70c9a0e0c1c490b70c060e1c1c291af0c76106431984cd0aeb18ac0f889b70cee26b42ba88d88c570e9c31586ad135918ae1c2838707121a140b088b70c56274231dc3a7070a0e1c1c489a9099a1a140f8816113ba22ec315c41313a9180e1f185230a220e9c326863307060e141c48603216e427431483e1136e1a140f888c7082227fa301c5230a220e9c32680ad07060e141c383890c5646bc30184d9150626244ca868503e222b420989988c070e0c2918511074e19343158387070a46bc31984b70c6e180c20c89a90d0a07c431d88ba8c070e0c1c38385235e269434281f10c0518ee20889d48c6f0e141c3838908e2058433b89b711f621ac46c462b87c6148c28883a70c9a02b43198029002e0e141c383890c52111c4ce8a8313de10644ec8161136e049435943e38a4614441d3864d0c6600a41c18017070e0e241f190a7215218a42238f0b024a17c6266859f93f219d447245758cae1eda1f1c385070e0e241f18443075e43121f1c5230a220e9c3268385070e0ebc86341e38d520d747f441598cae19e20a4c1350bf902b60a484cd0159052631981590e0205241d388ff03c60d3446481cb281a0c22056c3e3029218cc0ac8909074e02b447f43e382b20e9c1f1842f13850f8e261863302b202b41f1441b8d8a106c43d40ad8d3e074c05643e382b218cc314869f0a4614441d386df0c9a0e1419e89dd09be053c2cf922b0aea27cc0f889ad0be20f941f190ce8be31c0434f841b106915d631487010ae9167e19e881f0837219c18440918dba024443843a5841e1a140f889591166271c27a85c3234d056636f8149122205641a7c4cd13f1056636f8149122205643198663074e272c26e870b0be227bc0a7834f104e206c3b8923b094e106c4db820f0749106e20d859f069e20ac433889506f20e0c1c285c707ca1994315844322b642822f8c6df0292130c48843a5874a25ba1a7c70b0c7613ba0acc38707121a64350815913dd052636f8149069e27e41d389cb1e4a23921d2c5cb0b8626dc0f889fe869f18cc36f8149074a1c341a743a58d4212dc4f7434f8c661b7c0a483a71396198c1c2838707120d3c4db820f03e212dc4b789ff02c21a1c4f785c30dc227621a7c6330dbe05241d389cb0cc6) (ReplayFast.packedGroup 6 0x9c29285130a42146c4a8892f03f21c1c6cf83710f8e1efc08a81cb201102fe0138023050a07b40f481eb124a244c48d80bf0e0e07c42b8889d1f62367c7f8900b0182073c04a829106561f1c3df81a12692049c180864f062e246208ac02303da07a40f58fb11fe2402c1028291051e0cac49593490342036632788ee817f24941a6891a810b138496d4027804607b40f5816306820cfc06c8699028e068c0ab8027124a260c4f6890f0552071410280850952207c41187ad0f924c848b783771446275c4fb870d13fa4ccc2498a00810b009c49280d913060c8c0118205055207b40f381e903d602147d8402783da07ac19f815701b20c8c01181e703d202fc08a820d040a0aa410a8027010b3cc47d38faf233a168404285030f1e44a476e87a50ee60bbc1408fb8804f008c10283d902c60c8c29281ed004e079c0f481eb1fba3cdc7d58fbd0d7e14dc2ce8fdf041e29047ed421583da07ac19f8157042a177c4754281a24e209210ec03326c508561a880be841f183488b876e841b0d44479411586a2239a05fc023017e04541028bcd122502fe0f681eb067e055c06c81630046079c495897b123223cc15480bf074504560f481e70646058c0f681eb06821a6419f81571f523ccc13d8023279e24ec47581c50746083c70280310a7644448d140d983da07a40f58341067e1bbc7f340bf81320a02048c24f0429008e08a802301223cec10682ff08120aec45f40918046045404881ed03d207ac79d934322460a7c37a85bf0de222fc05f81af0f520d1c387889f03a622ac45384dd01b208741b088c503220d7c44d421d83da07a40f590591ffa0b347e340d986920de415340918046036c08a809106160ad410e81150046036418582b506ad0bf617e831912550d5e0f681eb201e0c947fa430b83ce07ac15d9087069209ec4a340d9822a008c06c81ed03d207ac9a19123053e1bc4494899685ff02440f481eb224626ba06cc2b5241a079c0f5834901b209ec49740238046045404889ab057627c42e084e303da07a40f58f3b26860a7c45e820d0dea1bc405f81af0f520d1c4be899303da07a40f582b50e22073c8078ff51f6a0b3619582bd865a0bf417f9188857707a40f591228563193c18b420d8046045404882b1041a22f2158c023022a0244209840b13550a9e455834b11350876927920d041b101c45741f9869a24ba07cc1cf01f104be475834b125d039644f8933128e23ac4a881cf275249ea06cc1ed03d60cfc1a081af0de2087204ac34d1dad024606c85dd0439008e26681151e764d0c0f492cf03d6448c14f86f50f5213140f681af0de20d1c0d985bf0a4a009c00e81e70046005426584b7087a07e415382bd041a026405e827b069202444dc89d7131e2244480809513a5024608a934303d207ac891829f0dea1ea426281ed035e1bc41a385bf0122264415d88f68123138c08a934303d207ac891829f017e1bd43d484c50b7e024448789fd130627b40e1814b08160ac432d812f0d4203942f491888123138c08a93430dea1ea40f581e9053e02fc2df91230d3e02444de89c511fa25dc0a7870303864b22048c11526861bd43d481e903d6448c0488893120a278404ac1c3012902464388091029e208c479876526750af645388ab117222c404888b4854f25cc4cf89a3130e02444d3420d841a0a9c47988f7120a024447e42a7854e264415dc9711316265c4cd865b0e0618d2158c1c305990a9e4a1893b125624d4048c65b012108364a1893883f31bd41ab4173881e483208ac92703ce07ac13d811506c225b208ac349070e23c41aa8955029604544af8943013205cc9cc411586aa255408a871f0c02250c1f88957013202dc45180c303f2101494641f98562245c0eec2a7086505ce3af87c12209045608a817309ae23c20b9c115031e25540fc89630e2207b40f381c502960d2c1b082f902220dcc3e3876302e5063e0f681eb06ba476208ac96d070e23c41a881c503f207b40f3818f0f8e1d8c08a82f9022207744aa81630c3625720eec351038a052c0b9c173013219ea08ac96d070e23c44b1835512aa23540e2818f0f86219c38881ed03d204544a9827106360c644ad89670cba245a08ac1c5031e1efc3d9927126521a7c0a587c110921f1c3b187c30f5a0d44388888d03ba0aec15e812b06b604540bb86c7111201ec9e588810f221964396820d06150d6e0e2818f248a1f0a0fcc38512da0d6c1a8834d11e207e44aa435b86b623c41c3c35f06f10d6e1c2896d0c3e0d6c4ae87290c2d0d6e4b1838512da187c388816312aa1a7c39941f983da07ac1ad81f8870b0d845e643838132250a1bcc1e703d602ec14041f183ce07ac2d1416382c607c21acc1ed03d60d648ec434f8e1a40da0c3c017030d042e00b810a827f195c09587530f5a219c09f8fc30cf2044498c43458ac209048dd433d89222df219cc53d0a5e3d62184c6f50dd21a5a11ac65f0ad9083e383912106e107c60f681eb0d620d1a0ccc4371465065e5c98b0310322e5a0b7c1390cda507c96b41618e2244da09ec339095d041e05b836281f34ea48124017802e0c7c28c40ad829a2b82014c2590ba9007e0fd857e802f1b64265801f015a244409e80f902de148c28883a70c9a00a41c1801711ca049408b86bb0d1d02b60b0834f003f03e43198629003e))) (q (q (ReplayFast.packedGroup 6 0x71401180c103e2002c147873083e3009c1af88e706c22494107927b0f8e20bc93b8921096e07c448f420f80460a142b8420d9a56447c8a841e7841a1b8a0c7c70d0f69058e4f8818f117903960e881c3120d025604a81630c2e039204ac027012a0d8449981e7080a039204ac027012a0d7c49984cd01ca079c204893e812b079c0728095080a23e204ac1e701ca025420289b4812b079c072840503ce070c01180c101ca002c0138349055607e449987c706aa261c0a581a1024e025420783f11355025604a87bf0e0e008c0f681e90dea16fc18b9349041e25ca0a0c117028107c61c181d283cf188444f82af115e058c45f80e5004e0d5444d88c50e0e008c2e588ab052a07c40ee81e6855f039445784cb03cf100445e416381ca104420188ae81cb058c0728023004e0d24156920c83231f1c41784f481cb008c0c880c102c60394013834903ce492c04c894311d5079e013835f0322079c0b1419181ca188444d40e58046058c2f085c301ca064445788ab055e231438182a7052b052c01180c709c6009c1a481ed03d207141ba87c70f7e34c43ca9349024e0a543278303062e229a157c385113d064615780e50322059c1b38026855f0644265893e831f008c06080270692063a0c8c02702c60d2401180c1031f0e0c92540e582c6009c1a480e503220abc0c784af13690abe0b180e50322079e0138349095e24ca0c8c027118a0d7444f40e5804e03941aa889e81cb1ad40b1862500460abc0b385e101c9058e013816306ca06440f3862706aa264a313c0270692008c155920c8c4b0d54013436582c6009c1a486250c4e0d940f38023004e0d24389838324990d960f38163004e0d941b089f686cb058c31289ab06ca241c0a580230b96138c013834903f218ac38387bf041e4d22312c023055606460f3836502c6009c45e819106c223120c8c89b004e0d240c841e783ce085444f41e782c6079c49f43658c4a058c013834906ca189e90688bc86cb009c31381e713ee0d9449f462b804e0d2401181ed03d226ac4be870704e23b5c4e787c70fee1902313c0270692008c3838ed70f8e1d143e5462580460aac310c0270c330d7c44f41e7804e0d249064163899a079c4d78619054e27f4485862113c2058c4cb869f029622fc48581c30046172c2718027069207b40f4870703f21f1c3df8d310ee2049c327820f062e2602310c90b03a602644a189468c33079c1c289468ae30aa42b8428f851e232a0f3c1e71e5d07c60f8889c83cf079c0eec1dd07e1079e11581e703d63fd47a98d6f2089185e45f8405135d018e03193b4868f025c2d6826a81af035c01540af815e3a6214bc347037a0a5c8f64563816a3a6224cc5631f9905463bf93b10e460a140a84017802e1262240c0170901180e00b92d084cf005c13345f1802e1aaa2f4c0171e85177e00b92988737005c1cd45db802e4a6a052c0170149175600b93bc8b8f005c96045c5802e4cb22e0c017267116d600b91a48b47005c95a45a1802e21e22cfc01722ed04c600b81308b13005c8894575802e442a015c0170055149e00b8526887f1864256843e85330a6413e80828a4700d428cc60721b91446079860719a9140e0179056810b009c1a4802303da07a41b0835f1306266c48788c5039609c40a580c106de275c04287c689df009c277836111c513be29285130a42146c80444dd8396176a15dc2bb07b9130e37885fe81b3073c06c40f9856a03e2257c2b51a39025638380948953195c357449183e216221d1c35d2359074e1a883a28163074c0584475807216d221bc0c3219910ce38984ee8837073c812415589260552203c00b1a310fa60058dae87cf002c6fe43e5801639521f1c00b1ae90e9e0058dc6874b002c6c643898016352a1bcc00b19cd0dc60058e5886b7002c71a4357801639221a0c00b1cb90cb60058e1c8657002c727430b802e0a1401190b2860300c454942ff8e0e512a17ed3d31f090b3638093e88577130c1e942a780460aac7e580228523033c3c2428f83da07a4095812d123209c448e428183da07a413889cf025a237206cc2ab06ed009e06c84d7004d04fe9fb813f105507c61548022825f07b40f4812f125609c449c812d119904be09588cc81b303642658026822b45ec14a40d9979a07c40f681eb004e476401181e9050224bc475893f0296071c09781151f620cb4148828f054e036449542a780460a3c14884dd0e260af2097c1ed03d6009c8ec812e81b313740f681e90e2648443e387bf034203643b842818046009c04182ad0ae6251a10ac2ab004507c60f881ed03d6009c8ec8023179a4f3c10a41f183ce07ac0f8827b127d07c615381f1050213740f681eb004e476401181e911d604bc0e9871302963ea47fc8ff105160bf40d087c706e50a9e0f681eb004e47640118bcd113e04bc1558ff0850307b40f5802723b22f344974215825e3fc2107c7bf0f2a1f1c06081cf0aae083618181a083f31c1c76b927b1135024619880910665068e0118319063e24ac466894d0cae4d1c1488770804f07b40f58bcd12a2009c0fc8351067e055c4754027979a254401385250a26148428d9009063224ac18f894d0e0e079c0e581a3232108167d687c2834704fc3e14115804607b40f481eb1ff2402c1438fba817f002c6f040279e5e07c401180bf0552) (ReplayFast.packedGroup 6 0x53c233846d08b63ab482890490c0a0bac1ba8f570cde05ca0a7c14f1de901869a68541067a01842c7844f0aba1232063d30700aa1dac1b38f69018d0e0e2e685fc86eb43f46a44367a69a0d9c22f8f1c86cf11ac9a643658b7a29cc152433195a60aa4159840118390b0e1618c83081a31fa181c33106ca0d7c7608ec706063b221b2cf211e2e0c0c791435f81ea05c41694331a106423c84683038c0a0012169c02f1b1600020dfd0e91e523b2c8488171037d0b0e2018401196906fe98981bf057b100c59f41bf994231ec0df8c50856300c428c42af8b520f4a002c59b06fe14cc317885910be216c284873b108600140f088091a823a82153c07d03f10576017815d1a8107960f2901e85470b5416b828283cb3ffc8448f6f1f92079484a41df9f6e41447ab90351d5a40f429d837d00a6077a14bc541052e010412742978ba2213a0dfc39924a21f741db4061a20e2df403040c7852e4d34269805900ae15bc1c5800b052a11541ed84bd08be121c07781bf05462e2c06384030b7a2e7a151c4011722206458040c7960a2dec55b8b8b17322e6c09680c7073205341db87df0eb50a5e49e8405081e2e2a14ac4d126990a3e20684328503103c9d14263a7224fda104c70b03a20822127c3cf1a0d0936126840d080628e41e78b8a849b2e7c51d8401079e2e32120d1cd07b9057e131815f24ea0a8a030c5410b1d0176030805d023505f60be811a8127024c08d42338a6e07ca028c051052d018e0288062842b014424c420f80a24eca0f4c0512789079e0288d2c837b014497e419180a24c220b5c0510b45058e028919a81fb014407e412780a21bf208dc0510379027e08b82d280070024001809e80a305ac02884e909d60ebc1da83a91c4e058c08d40518322394427484e5092e05ac08d84eb09d20ea41d8852f041e344401b8e510882118422681271c6238843e687d70fa6181407a88030e9a20f46868051227e079c3174191841e3944274816b09ca346c0c880371cbe14e42248215089a392c30281e9093908569438e50841f4824728420da57645020cdc059048248c20b5c6f90dd617f40b5820d07b6066a106ce5109ce05aa0ddd16122a106ae9b38642813b05c404e416b8df21bac2fe8dff1c2605ac2f58da482d737fc27593731be605ac6fc84e515020f844528bd882d70f646ff86f903761bac27281ab09d605aa0fcd1f300624d9a0f8c60d058907a6337842483cf070417a41d388be012a0e7c46926a1068e02c81a1847e369a0c8c6891ab105d605a80bb0f7905ce01890dc82c71394274814f8d2a1272097c1f30ef21ddc41e88430c62141c40441278a5e00dc1c64115801e1d1a085c5391dd20eea072c70510ed037e1a8834d155501ae008806a815b0d7c085409583961c347e740918b9e4b5a042c6070a661afc2ce863110b244a43d0825680a303d42228422802b0054028822b1dc101460138051010a23141b0889e810b021401381cf042a0d2404887c706dd02463ab88cd025e375a042c051042a008c06081f1012a009c1a4835f06aa0d844cd890f039e052c04889fd0ba20fa460f8a010e1a3b5c3e381a1010a04ac4714085804e0d5404284ee8123052c0e780230182009c1a481ed03d2170c388921b0f8e1efc3ca87b30aae465404889ed09be45ac35081a1057a1dc409382b1130502460138349096e27dc209920c80a3008c02882ab004e186444d8095004e227c1aa8943038a0a9c45580990ba249f41f8875f117a20a48a5405183e2009c1a4802300a2222c04888bf0e06227c1af8355113607e445581c50f861f1c3df87c10d3e052c3d687630f6621241c98331049a093c11985b1234229bc0ba802f1af60c7c18c87351182225c45382c32621024644f80950ba2009c1a4835f06aa07e444d88ab07e2250c3e3814b117a02643b1939880a302540b980510ba218041f8838712861bfc04c80e500460304013834906ea1f1c3a280de80a305cc04a83df004e0d241af835500a2242c4cb81cf0e0e0dd43e3882f0122278425b8fd113e1024638383750f8221243e387e30d3e074c8b4926d1112454488f816280a3009c0b9809506aa0d7c1ef83490046014447b921b10ba1f1c3df89930fc61e5425b9195132221a48b440518e06008c2e1802702e60d7c060834903da07a434f8115039e48643e387bf0f921e542ab8051120a137c0a781a10ee2079c093864f062e23ca028c0230b86009c1a481cf24321efc3ca85570f921f1c34f87030182052c02883e903da07a40d0877103ce049c327831712f501460a58027069248643e088490f7e1ecc3e387e30d3e1c0c01185c309be02b48b48771111201441bf809082c730146958874822b009c1af8349096e039408a87c724310456013835f096e039401185c301820d2490c8115004e0d7c25b80e50d3e1c0c01185c301820d2490c87c90322241c0a58163001606840f3828112f9058e25b816282e7068c10680270692149428985210a3605cc442420d8bc202541ef80270692133425b88eb1276073c383837503a61a743e387c124da1f8c4249169111208320d1c1f107d2009c1a485250a26148428d8947039e48640d181911109068e01180270692073c90c87bf0f2a465438184b712761a740d141f192262274013835512360d7c4738361124a083c93d87bf0296)) (q (ReplayFast.packedGroup 6 0x4c0c0cd84950ba6089422e80cb03464cd40d7803b026205ba0d7c1a3266a08ac28f80cb08ba066c2e98225092a0d8c0b7c2c902dd068e0cd85d304564c0c7b8851f01961bd4112808306d6068c01d80ed01d604c42d481b5243e059425e86350c21068e0cd85d30456147c065845d0dea089424a836327ae0c5c16481b509320b6c16c85fb1d3215a4315419b8bf606bc0cd92a323fa0164101822b08ba15bc06583f30bfa4be446986ff2606147c1fe90fd23ae395c7d1826d007a4f5c0d185f100fe08dc3c487c506ed068e29f91830ad2068c1a183490c22110473984eb0c7906be8f285fb23061174065836b04564c0c28f8f710aba02741f88655007603b47d180b50736168c02d8163036a05942c181af03c9195622e92f907e2027411585fb07fa147c8c1856901960dac1b193d709320c5c0da82db05b2158c32a807f0c5717c4315465583ce193c73388a88c9f3d2c66990188c7b40ac6698f568c574794065933525ae39cc30881af915206bc7334619a0423a947a58ff100f61892308cfd50c31117618d80ca844718ac5f140cb829208ac0658320835f0aa4115944910322c2a065c7930456032c38d90cb0445032e11580cb23ca06bc154845d289106be31a84dc819718f41a481d50456487c05a81af01961842326c69503aa009c006921f016a06bc064818d0c97147c0b54253a42e094c8bc463d899a3f545648bc117f204ac383925a8c770d2c5e94637a7462fda31ace670c67428c5fc46318242048c015462f8e1a1c1c5ff462b959a045c58e416f82de185a313c49d0cda29a2312c0310355188601e851f0249137673384dd159204ac5e045118a22453a2fbc37f0bed18665fc8ac917be0fac58c4091812209c226ece6709ba2b22308d1b3031910be5c28b93085e2e5a07ec0fd024916cea228611213e0ecc85c4037806e3a2a0b7c16f199613142d946179fb212720c7cab5171e063c5c44615806a2882306c5d30449120601384810da500660078019255608022f8c16f0939175609883208b47395c2d145cb8a16145c32645c38a1a33e22d4c1631f45168e9818131093115a62b480048093012423591188ae3185485d4569a3ee0a5a2aed0fd2805156e16b827087230e441384557827219b40da4553a0420ecc80d454d876a17d47ac45259e96345c80c4521806e3b3a0f3c44103ce2c9228dc53716b513be7a98d17204d139607684e482931c5c0a444eb80fe4b5c1a244e9896e490a273c3dd096e4c3a272c0eb01fa15d2087c2d505ce043a1d7cf7d075e3e1a261c0ab0b110bf617e917d24ca3e22257c6e50985018e03183ac87c31b2c1f0435f80320d7a24cc2d5062d11b628b91b481ab016406a44618092446a113c28500460db409382a5072615a4113435f801e0d7a214c4290cd2149a22dcb471922206464b442589564c3a1f0c6cf024d0eee979930e876f154c1ee4399842a0eaa1c9c66b0cce149a1c3cebf07663b0a1c2ccfb1d7504a63418693024d006e01f82010252180c152801b23cd0e0e1a383dc84ef09dc568908b076241f21bac6a906c90c4e2b4831286cb18fc38a86d286bf006c2f4433582560744181c7af2621077e02d8065062906fe020927e82e7016c8024101820200aa0a9c0552529041e2f882ae80c3103403040c780ae041c036409d8dce1bd42fe40618802311a002c249260e015404e93b9016e054c1b280190a820d7c002401d85ca05ca002c3350a82054c124930700ae4ee402a809d03be02dc9eb876b269a007426980db1ed201841b28019018e0444220856f07160a0c1ea8455000a145487e83750b19001614182d704fe09bc19e809b0dde1b943788527062e17f42a683210cde0cc418190df20d206fc875860700090cc6198824c866b15040a98249260e4ee402a809d269a02dc06d83650032031c220845508be0cd4124835f85ca05cc1c1858c866b0a0c16b901f1d5a05c41af82d301e6404214ac0f305a5053e80f8ead20a2413c56a904881bf09f419a8282813b0924039934d08be15040a98249260e015c02a83db01de06a49cd934d09a6036c1b28019029e460c7b48061052a115425e83d501be1a4404e858d0f1607a48cb8323206a3fdc81e938920810276348854102a60924983805703be00742fe85d5010615040a98249260e015c0ef91831ed2031c16a809c81bf037c2c841df8d16163c190855d1821027675681df20a23d5c80f80090a76027206fc56f0b1e156c2ae85fd0dfe1c5c19088d3062e0b1c16a81e5209622a406f8bb717ba13dc5f640df81be44cc40c8b14870714546a4436781060a941f887bc84d714ec9ee422d9aca1ae2063c249018d037606e8181806206040188d40818f01cc1ed80c6829f09ac1b390fc818f031c98380db1ed2015c030805500b20d942a0939b045a1a542a093070032015402c8365018e3da402b806101b64e6c116814f06cf09ac4988515035a16320a7d34d260e016406d80c7230611ac0a7422da306016400c858f21fa12742ae826b029e0b649fc8320829f3b6477a8ee51d2a3bac1168300818f4c1c1b3805500b20d9400c80b70ed64f5c063814f066215040b983750b1e43f42ad85fd0dca0cf21bac71b0bfa1bc42e6833d85460b944a0417386ea352438d8382829f02dc98380550ed64d347b4805700c201641b280190882) (ReplayFast.packedGroup 6 0xc8404d80d5007e0bac16b806f0402395c2e2827127f20064163939b093a341421640d580e64e349eb930307a6164406a81d9175e058c27485150756283206ac073004e4e3411f836301b60f4c2c888d307ba0d1c03d8619141a0e5c18385cf036a245417f904a81370c84039836327ae003c04d803f00de395c16380d4813701cc066939b001e009c9c6823f27ae0f4c2c883dd141a016c110831103be0c541e09213259648848c091b70136136414e91cc844f0154979835f091e0f8437a84ee8123020c3c58eb325e60f740489212843f407c82690412026414477a85e30d7a1afc23787a2831f01441db4091a3560fd4987407b9cce2fd2007c0731ee2024421e800f05ca01ec0abc35502ae09f203dc07b001e0f4c3c5409180f601fc28f93031ee201cc1e98591001e0b541728349043e010472b85c5044e0c841aa827d012235c455d939b07fe2b4c33f85ef031d089e113821f80f601fc1e985910b6501ee03d821f00e63dc421e407ba6060f4c2c8800f05d20b942a5807b04fa352428e8515048101ee10f800f05ce0ba4172807301b60f4c2c8838300f6110450881ab0935087e03980db001e0b9410f835504fa35c48278f571d5a0a9c81e421f843e089e0208e5707a6164417382d505d20b941e9832105f60ff210fc2e705aa0ba417283f30641003e17382d505d20b941e9807326060c84212800f00820fc403f82e50b220ba42a58321019a0dac1b1939b25e60c4c1b0827d04ba1c841c984990532087c113810707b9109628f930306d617a437a85a287e30bec03980cd06d64e6c1f9849d093e11c433684410b4600b42f8847907e2334c7ae8f490f4e3d521f9c2fb07e50f8621283dc862703349cd836d0aca020c189921307ba46ac98783e10e42459a1f8cb2d20623d3480685111ddd083602d8a0c835711e4506407b955e08347538ff300f606aa0fec3f1000210ec7a68ea703fa3bba21fcd77042a11e421f42bda6260af45ab400199a63a5c7ae8033071a1f5c3e9873d107a00049a781711e920b6476744318e3a2282106ccd31d2e3d747a08ecf006608346bd419986d61242035c06b086217a40cc44f796ae2be41f58cb489e301f431244ef8de21872275cb35069a2d2225ec1a9031912be76e8fb90a463eba24ac08306360d1424a8eb286730ce42a684ee892b0bcc3c5443b887640b2085cf59205a415480a860702150a560b88294891f16d4152445d80de127433693f885532bf41548b2a858f0b1c1a186ef036910f628f930306423d1402085d50b8a4e6c31341ab9d4e3bbc7a6802f035510ee7d9822f1e9910c600991be885b4134756901f1fee3bd480981a10a8e0c940b885791675091e0d08247031d10a603f85b287e72cb41f944159eae40ac5928cd287fb15945918f5720a2404c30a8ef487e73d5c82890131dea40ac59280351b0e1af21f8cd010a490f4e00e807287730ba41414359978a00bc74f409f8382027a104c40f041105663868158830f0d640c343afa686180a133c50d04cd0e6e1b585c087230dac2d04297838e452a0afc29700090346068815e86d73cec00a433b8a1e10f2160c70305810c5e388945285ff10341dc41e588760792129c51d0481079e818900d1e9a148c77741e5946e0aac5bc405187ba12f41e9401d8bf6007438f860100a2001405b8051003a1c7c30083f12736032404ec8a5096e169200ec09d0636007204ec051016e17ec1b1869b0ad2094c00e805112864be404e831727f2158430692330ae6079491a81e70a8600fc17685270b8e187421883b683cf1a6c28f825306c6007404e869b062e1584028860d05060b9c174923323fa096c91a81e50ad217a401683fd0b1e14a40f38f6906760bfc85584fb19a63e4219dc01d04a60d8c04e869b00a20c5c306828305ce0ba42b980db0bc20bfc1c884fd0ae210b41d791f30ef61ddc4528e730e76210c1e984ab000214042f9845b190e13c457542ff8be200720f3c25306c6007404e869b00a20c5c306828305ce0ba497c836b05f6036c2f083df22f24af403f847103ce0bfc31e84790676105480790470f4e40fa19dc58100a10bfe40087f90efa1f3c8a792b8859709f4981826e84a7014405b82a300a108fe0ea93d71d324c0c325423780624e52099c701026508961ae826e8213042408d41e580a209748fe41af9a824a3c8a841ad804e17120d1cfa1203d06860d0835106962e1a0d0caff1611066e165833e82df2e8c55b8b9307d62c120abcd7107b9052e19d82f8803b1a6c00e414980d215d42c481910919007619093030bf60d148f281ad0de2173402880b7003a4f5c151894081970d2455f405d8852049a028c14b00a208fc2fd40518296032c02e8b6d00a205245b9405da54648cc2b085fa80a3032c558814b0406011440c8afb03aa094c5b293fb08020d349d18b630106055c02e816f0ac216e40d092f900a105be25785ff0f021c6c190414b829217ec2b7814b06360c640658b7316e21c04558816f266a07641298b6528be2da409c866d091e06d45b38b63059a2eec17f416f81962ac40e58b7316e21c048f28b5f16da15240ea825316ca4fec27b834d16d2155c5b1414b8bf609240658ab116e60c8434a933516da206457d81d504a62d949fd83490c9904c6095814b0c5e195c34f8740819705241158f710a3e)))) (q (q (q (ReplayFast.packedGroup 6 0x4bcc0d381b3097d006615482b315f9003e28a850d04a5000e02d8c0080030f4c00780010332000c34186930032010470680732606147c03885c500ae4e349eb939b041e006c041813503a6117c14183491faa05bc15984f70abd006e9c682f30f1609cc03d828303fe33e200cc00107a600649818073005a11041e9800f0002000c00d8683033201fc1b180ad006e04d401f8baf013900fe24b83b7091900de039938d07a6003c0008003003609cc03f803e805b0f4c00780010006006c1398073005a00dc3788b370b4e4c0c038827305461a340cc807f27ae01ac0ff8227067901ae13982a30d1a066403f817b044e352201bc3d3001e00040018073033201fc01b81ff2606395c34a938d020e0f7201fc3cf02520f74258930e806f003c001807304e61a4c34182832606395c9c6807a805b0f4c00780010006006c151803f005a1a54346807f0cde1b5c17e851900f2334c82f401b8d1a0c6c041878b1d660db490982f3025208ec98185ab2206052c13640038002000c17682e905b60a0c041803707a601fc048400380020f4c0018019807a0b9c175828301a9000e000807f001e0f4c00184410032057c02083092606147c02583951cae0ebc2868d490f150066001844107a6003c000819900fe17cc00c80732606147c00d868100d600fc0ff894b08da1632035c5f3088202245da806a80f7049c179833680d7162c1db401b8852000200cc00100fe003c1e984950b65000e1e9800f0002066403f8003007e0b9416b801b02be0c2400c806b06ca147c02585c509a64e6c1e993030a3e17a403580db00fe4f5c12783310686422456285468037000c01f83d3001e00040cc807f00e6147c0378e5700ae2df400d81ff0b6630542c682f30a2e39cc7798b948037006c3c5400387a6003c000819900fe000c0af8041061201ac06d803705060d24981851f1cae17142f4939b15a62c8c126908680f314dc8a7877710864d6c86e85190a0e41ac2f585b6806f0f4c020878b06be01c2001c00100fe003c18d866f07a601cc981851f01b6000c151828304fa0d24125807b068a021c03c8037028244740178e9a806f334c019803680f329e406d810b02d63cd488e8e9b1eee3e0c7af8d3f03c2014c07982d302d20df42ac8607269e05b442c885f0f421c8c284874b0d7a10d403c8599023a04ac3b4833282d7453c3bc883d217a4d3c82d410b99a621843e9883d1f3e4d3c7b14087810e3e04861905f036e1462043ccd31f3901ee242808702163df403d8141806200d4748407b80f64d6c8a7400380fe19bc04184950f1617a4242802d010e042c7be914f0ef64d6c39d807b1e223ae400182d51abe41e2085ccd30c1d021e79f8cd3217501ee7bf905d0a324302000c00100f6074c03d800f00021a540d14001800201ec0ff83d3010e303c0af8c00810f01ec17582e500020a8c04380730096036c220901f1d5a404c14a8ef4810f021c533407b87a6003c0008089176a0a0c17482e700f61a5433782a302d60104038804d00e6250c28f85c51c1a3d141aa834927362fac28d819708820e5428682cb050a4b3c0858eab208635ac7da93d500620462085d1cf02160af427b85e702822efa0cbc4af036a08bc0cb829d19f106d677b90550a4640520b5c485141a147c02d8071005a05ac2208a111aee11e4236416b83ce334c1c68f5d267a3d2203dc00105060ba4007866f036a077a000c00f063600040b581bd0d1a01cc7b8851f008217148cc8f4502be0f4c9c6823f273601ec233862080f70be40fc81fd0c6625ac03d41fd8aa640720fcc6a306c906f600081b59e8a057c532416b801e0c6c039800100823dc428f85c506924e6c26e4107825208d41e781068217414c04dc3b32071000603980db0a3e4c0c7b8800f063619bc04d91830d2a1a2c1a28b2d03be000401e82d900e217140da8057088204940ea81bd02fe4f240b58cd71b7e36046dd8d351b3a00c435f8a7e8003077c5968b250c9e00048178ea71e9a3bbc08581f883bf2cb416a82e7164a079c6698e971eb63d747a4933d233d026e04d81a3841a01ba04dc09b00e6147c007831b0cde28d4349868d0346374c50641b58c9e00047538f4d201a0ac481841a3890a036c9c68a0d221e068c0fe410b8012357a04dc2e705aa0ba4172800f0636026c039938d0a3e19bc3498a0d221e068c0f3810b1ad60ce20d1c43f1421042e08583b503cd026e17382e905ca105200cc6ef0dca1a5a007c00f004e01cc28f801901360a0c01f85c5273606d4141804b09a601bc02b8073004e147c01f85c51cae0bb40ff827f054601fc1e98591064210f42ad8c21264e0b2437386ef0dea0e4c8e686d304be0ffc56282470a8e068a0dac00f01360a0c037805700e6009c28f803f0b8a395c17582ed03fe09fc151801907a60c8422e855b18420b2437386ef0726123c369825f1ce646d42f98ef3085d026e00c81b50082026a0dac3d301ab395c2b2409b803201fc1e9800f0642159418680908033003c00c82a305060bb4175809b00e60f4c2c88027064210f417d821f209d026e0078019050601cc013851f007e1714151939b07a6164404d83208033147c039800f004e0f4c00c8f45008201c42e2805727360c842c8862714c9026e037805b08ba299a00cc073001e009c9c6823f06c64f5c28f83d30b22) (ReplayFast.packedGroup 6 0x72c0488b15003a2c6c0618afb056604d43e18753245d030e0e58091162a04b400582f3042e080c58687af264102460488b1d0926030c2c58a1c8187030c58d8091163a124c330871d001630f40aa81a70352105c09382b501f21a642568b11162e1e141de84a510461f2409a40c381222c74005871d0bf9030658d857700eb2c6c384800b00e90246048800b01822c6c384857700eb0a7415a82b3143a2bec1798203042e01d458640c1803a1c7c048800b0bfe15bc168809506322c32048c4cb163e02442628b1281231c340e583770f86219c0058629059a0c3c2b78fef1635018e0e4870d213240da005c08300c62c740058091163600742e88a1d1622030c1a7409180c62c742bb800b010616fc0488aa68017018c58e80830df61ba42df88ed11d2002c0bf816d16322c442e885dd16362c2c20887090aee28740ec93e7098a132c30b84b716262c7c58b86290d3a34a416086530cae19442d785b1161a1db409c872f275e051c060886d10c61f8c3ca922b180a0f0c06282928183018c58e817f163205b458885d11636131458984cb163e18a418740638df603040bf8b19154e05b458885d10bb22c6c2088a1d03b20b8c21880cf099612dc1578b1516262c7c58b83f9025a10641cb806308e6051c408881d23b505b6202840304c1030655380c11636020c2df831f15f615ec04840c181822c6404185bf003a17442e98a1d16222c2c0618aa70392459439f87f10c820fb458a839709262df40d28c3c818313b45538b1909da0ac450e80c102da2c6a158c2b1003a0c1a060c70f010613d4416874301822c2c2ee8e2b1621030620981cd0182039a0b6cb19003a17440b682b181064e8a157c20d0ba22c6c2658b1f0e060f2458b869d07aa137c1f785bf055e16cc3f18493106e2c5432d831b16190abe2628b1307aa132c2d98b1f09260abc58a417f860e103c0bf42af877a0f2458b869d2551098658d817f803a2872016c2430afe0f7411e806700d20d8c01682e7072a14340bf849f2736064c165417f8afe0d541ee83950a1a14a4285827d00ce083411580db02fe09bc03b82b104c20f7c14880251d5a413c81e85031de9098610680db1a260c4a0bfc0db050a033418a82b127a207cc3bb879d05fe298a016c3dd071e0bec22a827d12860f749eb820d003a036c1ca84c5055e043c015807704c205fc01682b106274f443128386861b07342794309816e0c220efc53b03bd0a6e14d82d3022e0a72185c20d146906b60d6894521a906de0db82ab185a0d445934301954e2c64586930116390b461688afa8533103448a418b803a036c4b2904b053215dc2018f931d8a0c0480341238242048c0c54309819e4b3c04542ad908a2fd2120c2ad04810c1e2068b1a82df1a0c349816e8117022c95842ff958a0ada17dc45f07b90aa61548ec485cb0a545e08dd517ed0aa67c982a921e50ac687f82b11d990b6e5db82ad17f90b5e2f282b6826307045d98bc317f62f3c5fe813117b1044e00e811285a7007430541ad8a9e15647f5411381062f8417981128317062c0d6811a859703246a442c98a6e489435c42c788f633da15dc7190da50ac61588f9a842b08541d642b1854e439a157c6cf0e410aa615390e0853f2f842018bd4853b3b7c58d429b82262f8214ccb1106962f2214acbf50aee2fda139c51b1eb614ac7ac427198a2100c62241698aee0f42049c6d302d2024a136c0830f7a0db409342679786097e55f8aca84ab291450e8a3f149e29344358a08825f1afc097425384620952082c5310209093e1b5848e849b0dac133421f8b4e087a123c319000104060f681008483005400e894682a307840a8401783d6005a097c533025d08fe38a84808477151496f8a4908162f5a11acb19163602c450e4229a7462b22113ca49056a2fd20b0c1cd02c1087e14d942e81c3038453d834b145d084e545840314f900be109802f006a3a72109ced500623a4a107c2190b8d083612480008027004c9ff42018cae04ac10941ff8bea3d4a0fec25b030d07e618f800083cf072c32b812b0e1a084a0efc62d03e506f603f8ee3259e00920ccc3291861017e8fd805f00ca142ca11401b9ae2006a09fc70d027d061e185829e830b061c1d140d78236045202fd1fb00ca0e4402f829e81a7034c06b417f8332122208dc18502fe046a0dbca8d06a228920dace5b0886391a0d1c0331d39066637786f50dee01720cbc3512419024e2cf86d2811f023c049418f8a024584119417b8b3648a20b7c497073212320b6cb19143a1024588415f8b3a057a09fc1cd027d05ae9d18a4882d31bbc2b6416183a2071c502415f8a6e08a48a7414b8a824d4a0a0c71f23c1012602483dc826b072c5114129819a50ba052c0a507ed04766ef83b51bd1042e1ee84b1055d042615d818e820f13ac1a8834b18b1041611781f281e72f941a88b12806f2fd4001c40117b1000600083db000201cc05b80f300061a54039801d00023e8c01b820c80070004039801d1f4600dc00140f380e6000405b800107b601cc0008fa300b6007401b85911419035600e84a30f1502b62f18ef8807f410401f904c813b0414084409183960582043c27d05060d746b8407987c209f2038cbbf15ce100457c406b895610e201fc5e3209d00de041835f0f1500b61d48d690bb20a4200dc3f907ee)) (q (ReplayFast.packedGroup 6 0x1f46f48207008a1bec37680e51a4a05c41a9873b0ef611d46aa8e7d0bf2049c00c86b5045604b20c6c099009e082a062c0990381020606a81c3040e0da40d481b106da36746c08d711b5202049ae82691b76335c2ca8535018a06340cd800a818b0bac0c58d35018a0d4416440818102013c1758282810304d40d2808081cb02ec07240d5826a068406a824b038601141b481a903620db40408099031a09e4005819b050e2ea41a58dea8343035412581c3009e04d413c8dbb008a0da41b68287175237ac1a5834d0016135c5db40d58496070c37986ed046a013c13f81a105ee0b7c36980d51b3a36fc0b78d9a81ab070c022836906da0a1c5d48bb7069a03520d0c1c3049608d4027827f0222081c022836906da062c1228287175206844398cdb064a33620d0c36906da01141438ba90a6a00cc0d0822d1a720d340614245840e34d40d08cd6846b092c0e18207035206c409a827b010202640c6800b045a066e0cd8d02845b01141b4836d050e047c5d4912906961dcc23a8d3881ab03546f441c3841a070a112d20f010108762fe87bc81ab0114101836d048a03520d0c53d006607d43bd877710861cec3b99129060a068410e41c385ce081c09a8d551a4a0ba4a128e808383013c09a8080824b004c09241a1838645349e591a3043a32f4381867d0ec24cda069c0d307f1066e0b88d9c8307007414d417da3560d1c1fa83ba82df1afc299859d197a20fc89487a10c0e095a0adc50526d904b60fd81a08213013c27240bd8e3e180203cc15b0335010e02180bd0306013c0be407189d20422030d2770b9220a4125875f0aaa09f201bc0cd02720a92016c01702724b3a00bc017003a3f9401b400382de0e542898041025a01e400e812d005a19843368017000601c2016c16f072a142c689812d03f200b2001c58500c202542bb8003052905be0fc824702dd0186030827082df007426982bd02de0d4426882c282df007400b84d302de1614038820d058e2afc5e1416f8b0a1c3403882bd03820d241b987c7105e1a94172407989860d8a016ca690915005e0fc8001047a090c03c806900ce02dc1b193d7025a05bc24f83950a1609f4689848b0dde1bd41798017005905be096807908aa000403380b706c6117c0da40798002019c05b8363271a04b403c81b5048609f445280970b5a042c028816f093d087e028849e836b12242438567075501e600080b7048601e2096c01d00e204b40da81f90b0906d60e5870d05ea0ecc899412da292103463941219dfa0ed4782411d8506089413e40f1841a17ea042c6ed0df617fa027c09907b60214175804e810b116410f82ef07b6081c078800d228e0b9c042812106d206240da84cb023a0ed42a385eb1cf903c66df84431b61021617382eb08b2011404283db040e026402784750ef61f5429e80390316062443982ef0de61bb40d880f1045a04b46f6876f064a36646b98e870da612cc35b8860845b110c2fa40f1808a02141ed82070132013c23a87730f4200346f1809907b621cc6e482ef1cd6062437986ed0362010c231812501e210d41928d8f1ae61b4ca10408585de36fc04283db040e110c22c8db0810b02641ed8873043e013c9cb822d1b3636746c080851b7508b61778dbe843f0f6c6698206831708ac00041319d021afc73e41218df61bb42fe40ff88ce00f409280ff12d218841ca850d009647c418f9419048e0f6c0ec84cb0afe08ac00e8baf2736464c005942f067e062c1638131159501ce0398467016a07541ca8513007a04842e280ee80e7119c0398013007a04942669418842b0fdc10f83f8839b00c49b386b88377181495341a581320a0a051d1f30ef61cec3b987d90062166c03e83c52452028c2508e8482ff40f429b822c82db0cbc162412d82da0834096416d826a3d9c09c8fc1041a41c41179073046641bc1069071026a3d9c09c9073202e17b406d8fc1045e1dcc3bb91290efe1e744218253056e4f647fd828520ce0d1c04b85ad016e35220b4c537037611d20a3c03d08a504e611e8000826b090c000412da0e241bc1d983b520c606fc83040d581aa28c202ec05d0429038e15a80e30835049e03e912b251e4a0207cc1fb000103960d884bc818b00c46b393de81874d8c9478cbc81230ad4208806280eb0ad40b4841a80172a9c0058b1b01222c640628b1f0e0a07342068f8b10661f2403a80c315f501d60488b19018a2c7c382800b163610347c588330f9201d4093400b81222c640628b1f003a287407c800b05a2036638280e5033a4972005c0d9163a002c60f40d981222c64337801d143a05fc031830106320b42062c091018a036411a4127863e2c7206cc0c5024e024458c843310661f243898a1d01b24a845854127812203e60bf8b18818b024458c817f01222c6400e8b1b0e1e3e2c41987c9039a030c57d896b01222c6400e8b1b0e1e002c14e82f3042e4fcc58640759636024458c857700ea45ba061c2b306ed03060968dd68123030c58580c1143a0aac0488b15098a2c4c0fc82cf163903060fc8b1d098a2c4c0488b15059e00740fc80c11639030e0488b15018a030c50e812d0016375c3a78753101e1f0c20d8b1b0442307c9798b1d212e2c42062c0c3143a072c0488b15025a2bec1688dd70e9e1d543a9880f0e861f0c21b837716221b5423b92f28187) (ReplayFast.packedGroup 6 0xce03580a906ae115c1bc809906e214d430980330a7e0cac34493750d6a1b2436686d102ba009c05f852702e2030c09383a50b5a0d6a054c37901321114210872b0fa6467c1b8409987ce01ac9a8846900d701ac1a08379013202a41ab80af07ce112422c8406815f01ac1ed83788153110c054409980d60de404c80a987b60f9a04cc34106e214cc035837901520e2401c8099071902a6035837906820dc41758407228202663e687d9077e0f641ad406b86820dc40598357065611340548389015e0f9c04c8407020602f41ad806b08f20cb4060c3b1041a0f92057c3d5017a0d6a054c34106e202cc1ab832b089a030404c804b07cd0266059835706561134299809909be13841c59141089202a43e687d30956043439287a1107a32141d384790d7a4d3c19680af15d103061a0837101660d5c195844d0a66138c203810305e202fc35f8cb906b6043403583a708f205bc1d280f902f902ce06083e701660f541ad40b381820f9c2718d2b0fd61cac20f84410166012c1c440c18066161a057c195033e02bc18140bd89c602ce6958d7d0fdd02be27184e10fe502a61bc835b07ce14e422484830fca4f6a053c1fb04f5011605381e5063e0112053c02914ae2b5c0e480a706de1f0c3e387530fc602a40608c23008a124c26d84cb096e2c9c0aa8c2d184a105c44c40a9805202cc52b40a7975a029c3e387450f861d4c0148a5715ae07240548c29017a309c057841101ce038c0ce8099027604440b88b2703ae4bfa05ec0290502295a054c02914ae02a4059c281184d02a602280af016602a461640b38c7e078a053c3490052295c56b81c9008a0ddc8b78707184e30b41ba80ae808b30ac0148a5715ae01140488c28808b02cc615802914ae029c60c840515ae011403140b398562b5c0148a57014e30642028c27017a4c040bb8b78814f30ac0538c27016600a452b870b264620cc3e4872722dd02f66158c270052295c10483970952300c2be81d10e162b5c24f913325ae308a059c0a7184e00a452b840f01664c7c56b40b38052295c615870b264620cc3e4838116f2174441587ad069200a452b840f18c617f42b98c2d036e0d3460683192212300c07a8ad6815f3034793834d099e30b2053c0a7017a30a2054c351099a2c9a053c02914ae30ac0488ad6805300040b48029014e02a40898217177a080c561801d17c20e7418f8be2815304e417992cf26a208342eb40a7805205a401180a7015200745f0818d17bd02a609c8067019a4e6c0ec82f3062a472437a86e9029213fc18f849a814f03341a480a7015203cc05980d100ce02ba059c0f303aa03349f29192814f0d2406682030436085c10c80b303aa029c057c5db03aa18c405780c5013a00aa059c349003a03cc5e586a917c22ef4561856b04ca08fc15d8be317be0e14733402982d200a40c840a98fea0bca014c3490052033405981fb020e0a0c05480dd0c8e18e41cd4191954a05a40c9831f0166234c18c801d0abe2eac3e187c710ce20bc22d828f062e31220c6c40d210d05a618f8c2b02d205de18c8c0282d300746148ad7012b15dc04a41678a6e182200cc019042503f61af806c800f001c07e405d800e0172091c0070245035e00380d68237001c08d409d800e027203dc00700f50526003814882c7001c9d7415d800e07a20acc007032105460038162829b177c2b1413188ca49ba047c007011e09ba096c1cb252d042631d800a80430424000401180220082090cfc302b20ae430f80c481eb0ae47e140d590521d7c41387b301aa0942010c02103f9039610783ae81bb001c013810901d603b42ba809d018903569b09270818b04d417c40b9a5e60d1c10a404f9e023bb40278f07041a3c142958f03000208ac1ed8e8f07aa074c77f80dd1da102164418a4a809f08340904045803a07740f24019880a02e2006c69d029a07143e387630fc6186c0bb922b094e03d40ae40098a6e14c482940078012001c22f800c801300040068019001206e43b594188013001c09a83950a1a0db4004804506d21ef48a1826f07b609f2022c085269a001a00cc009000e1bec376836d07b64e3410e4009826a00246df800726ae0032004cd350012340c01a8007008a013c6dc8551018a36c49b880191b3503160228d35009e36e411780091a0600d40fb8779107a1dcc401800d0a76001c040c60501ea111c0dd84230cde11c422f849a809f451c00640099a6a01140048db90aa2013c66b803105b2366c00392af1b7e00663038dbb0bee0f546d44009800e47c40064007800e081c00c83b51b59001e062813506da0da406a8d710102001c3de828305ce0892003c36d06d203546b8824b0032081c02280db01ca17940038ccf02d2338a003c0190bca0db41b48d71008a08c4103852f06f600cc0d78d4508ea189411c8773000e00242ca815081cb33cc6ad84f11c81035609a86f30dda1bdc040827d01c9020600c856f0109006637986fb0dda1bdc06a8081041a36540c680190bf203969c6826c80330354040820d1b2a0634677836d06d235c471e8019031635549c080dd1ca5006600c81c30de61bb49ac81c3041a0da46f480e5031604b2072c207038603541068d951cfa00641b683691ae238f40c68cef1bd2059c09382f7026100660e180d5010208341b683691b2a35c471e818d19de))) (q (q (ReplayFast.packedGroup 6 0x4121813900561bd404180730076139c13e403b8056020c2d9813901261bd403984cb013e00ac04180930272004c01d818704b209d413b80bb0a8e0ad40704073a286127c24e8073089a0342015c5b32286004c04992f306d6000409c802b054200ec00784e7043d027e04985b302720e7c0a085bd0366507a049c5fb0002009412182fd0272062c04f9143090a1ef418c81f314b22a8475e87730efe1e8407f861f0a96024c061827d001e3522061d005009a072c095865702861d3c3d593c32622181c7e793b105160a3406180bf01ee05b2049c6ff0e0206641b0809281ff000475e831903ce296204fc5b30002090c17e8025079e040c04f847f01ae062c2fa8441093e132c26682db00de03fc0c187010289040e0008243114a02dc13e84e709aa4c3a07fc2db0c5201ba07ec0fd081e104457c40fd942e103450a40f9837e29a207ac5e5013d03ce17980fc81cf14dc5ac4099959603cc5fa80e7013e03d404c93a281eb292c0798bf5013e0a02079c4cd01cf002c0798bfd01ce0fac5f040e781ce04da079c4cb01ce2fd204fc24700020c7c0738bf501e6133c00580f90e322f0c5fd870d01ea1aa456584c717c2027c30f86d281eb039c5fa80f3099e259407a40f9869203d65e18001063e097c5fd40f39596072c5fe870701ce2fd407984c917c22f0c000831f17f618a410040f395962ff45e180e717ea0004005821101e61c1c25d8a4b0f7e00dc5d9831f17f6195c1f5934717c20a3425a80bf0d3a2fc2079c00b17862b2c5fe82050975039e7e8882b0ea6000418c8acb025a2f0a06cd05501ea3bda027c50d223100ae0158219075d0116022804e81af011419340d58a6e4532002c0050001011601b82d2805300a40224093804e024a069c40f01b101d6208807481971c4c94940b3817603e2051c41100a50206540805280e70934967805080d701ac3de403980e600e40188eb480e7068c7bc4035978a00d41ac406f97f611f401b93ea80d700dc000806b063e11f2035c037044e000418c8135009e012403580cb006e0cd409f8203259e08ea024c049147d013e89c8aca806f020c01b4049856a2f0a021c00100ce01ba00fc0d5052d00160f6801e8007013c00290890092010c2628002800b010c262804f0092001484485fb1501013e22f804280930f6c024401f81da02ac00f4049826a010c1c783d50082010c67c804902a6013c234845505060f1c041814e80db005c540404380da010c020804b269a0074027802700020b1c033857f17c22b2c08b814d001501b6020934d26a207e40df801300da0164025802707aa0f6c16385fb01a60a0c5258bfb02062f84846908f2106422c7b68fc70c4603ca021c04100964d340218125003a18842bf831f048e0b1c1338bfa808701cc05d80b5008501ce000807306c601cc26683d5004e176c0ea804b02c6000c05140738166010403680550235014e820818b00a6041c029902700e63bc42208449208e1a3424d80731de208340299027088a06ac81f4053841a410c00082431ea614c40398ef1006a04e47da855103c2062c9ab904700a60f5482280e72075014e0c580731de200041218f5326ae411c135877710861dcc3bf8725041a410c298803502723ed42a88081089e056c819904500a63714097901d020a19bc24d8471074215dc0af91510f2d02060c580731de200041218f5326ae411c1358779107a1dcc401820d208614c4040903e80e700f4039818906c6048a039c03d00020bbc8238073204e08ac0a3903f0886041a039c07305ce03fa01ec03d00da118c06b4107a04e04d40ff410583ee1de441e934f05aa403a04ec29912c9007e2ba80eb013900260a993be800f001c00081bf00123aa409a8e9701924e6c03b822b1d5e166c90f8eab000610ac1ef8e8d078600d416e87ee800f06fc00080c9273601dc06d822b041a04d400381cd1eb23d4c00183df079a3d448c293d8801303249cd83cd00063aaa003c1bf01b60004115820d000e3abc0048236800f04d40038fa526ae3e72003c10508be001c09a805b020a056c7cc844700023d6c11e8f3d037e0e54014850b050e0eac7a38309175e5062003c001037e016c09a80411db6007c22083950a160eac91180cf000e0764a0c8f9c803f000409a8f5b041a06fc76d80a1003a3e742338be105ce007a082c1351f39006e979801a82074cc42028bd881f304d45da40c38186107207ac449205903ce2cd837f0a5a15440f085090ee60412073c59b06fe07d40b38fd30ee5035e02a805701ad010e8a180b325c6015402140e3a05217d47aa40a3a11a3db475880a32105034625c9004818b0ad453640a587960292019c0331069030e0198730818300cc41c40bf80661dc205ec0bd0a423d3205ec039006a3bba042c085081e10445fa40b380ae4b8a057c61d049d008e1208022815303bc06780168133488c00b406b941204ac7ea8fd1061a0d2441581110f5a219c09040479d8a17947634033816602640358033015e0cac1ab868d08a211e424d4033808e0cb4019806b00b60e247d182ef047a101c1f483e3015233fc23a40b385da01aa057c32d008f0cac01980af008e04c403540af81820f9a054c445084100ce019840705de01aa019c32b00660f94057832d00d602a41ab84570132184c1c584791afe0f72057c3b10131) (ReplayFast.packedGroup 6 0xee2056c0ad00a5001e7e290f4800b001400340bb800a03f2015c00500550026002800880d7001403540a5800a03e2039c00500e502060028080809300140244015802a029200cc005003102160028084817300149d5403b800a00ea05bc005277d02d600281be80bb005402e40ab800a0952009c005002502a60028198814300140b0409d800a0d9a04bc0050279023e0028a58811b001475e408b800a2a6a043c0052009020e0028aa080ff00148a1407d800a320203dc00503b501e60028a1680ef00145044069800a283a033c005143d018e0028a3c80bf00145284051800a2982027c00514b5011e0028a848087001450d403d800a281a019c005141500b60028a5e804f001450a4025800a2862010c005140900760028aa28037001452e4017800a284a00ac0050029002e00292e2800f18dc0b5806304510016002800b000202ec11e80430042083400388a5001e025c00b8baf19d24b3c1e4801b010e13642268a34802f002c002803309d2005a00dc0050016010c141836327ae00044a180bb000e229404b810f0ae9001e0058001000a02ec0218283006600841aa801d0192001c9cd801b002d0076002800b1286000411e8043050601a41b193d7006615d40878455223214340258d490326005a005c0b7000b001400581cf110e00f2005c02d00160014000823d041a007406792cf175e023404580b505d2009c2ba8099004a0b1a01ec021061500b6002802d098a4d42016c20d0016001401e858b005900f6002868d041a002c016c4c50b96020a005c4cb00160014010820d10ae28d2005c0050c924d42002c00507b60d8c9eb802d02c600740108053000a00f41c7829f013202a426584cd0016100c5ee83eb158100f60108053005a02a400284c5072900b60028021000208ac09a820d01b600b401e845f148500f609a802d03b20084000822b041a036ca0c8a42805b000411e802100a6076400b92cf034e0014958800701710016002802100a600040338069041a007401693d707ba013c04c803d034e032406780a90202042c26584cd05ce0d0c005863b204500f600e809927ae0084029800100ce01a4106939b243e005c1e6810105ce408c19f809c805b0004055802c800b008409a820d04e6014c000822b047a02f401b805101da03ac00280ab03ea011c3b981eb27921e842ba832302b2284407185f5007a4032028c20d004204d4000822b00a600dc023804f87ba00840298001047a003c1a38129259e4e6c00b4047817a09cc0fa804701b22aba023c047076a40ba023c7771086178c1da80d51fe500de7ac83b51e9900b617380dc804b01e408440238a76039a010c021006e03340198023273600b2011c05f0043008400080230b2607e40108001004a008c0348363008609f4019801d06aa35c4452829100da0764262804f011d008e00e80990042000410680db0046010c09c804701420c7c02893eb0ee615dc89490f31fc60aa408f8347200d008e00e8099081a100c1568baf0f05008600e8175016e002c06b820d0046007404c818b015600840218f1f0142045c2fa83db08fd017e05b8036806702dc106807b007204d40c580db00be3b1c7ca90f30a620604019405f841a01ec01c81350316036c1ea805f1d8a3e4c18e90e080bf01ec01c83d5000604d4017820d01b614ac03b8e9d1f1e017c0d7407780f600e41ea8003026a00bc0c581f70eee210c03b80c51d8101de03d818b000604d401781f70eee210c3ce80db039a01dc02982d726ca0a142ca8d4880f700040fd800100d202dc106838b00f608f413e88a50126025c18880f31a9101ee1c5801080974b3c6a4403d81f607c2019c3d521c5000e173803903164abc03d91f108ce012c001803307b60f5403e86bf1f2e3b24872803d054d00ce01c818b05ce01ec233804b23e20f6c07080d10072062c173807b08ce4abc025800307b603841ea807f08c214a48f88111046604bc3b987770f42200c42185bb0a0e165c2cd859903be438433786730ce200cc06082d9101a20748328617089603ec2388c5325d6109a070c46707b6012c1ea91f100fb3b1c7ca90f321c601f4312803d81b600f2068cf9300a617ec14180f4818b2c1c029407fa1ee3b24872817b1f2d01ee2358003255e052c02590f11f2243bc35f818f158a014a02fc0a100a501468f9864321e500e601c824900fd00e601c807b018a019402f825b04ba088403f805b047a4b3c18a84e707c201440d99419036901fe032807f00a501ee062807b01a20a0c01cc065007205ca068c07b018a055c85780c504ea40042ce807b1ef2014c23f8001045608e203dc00103f60312032c20d002100e6021806501da00e40298f79000208ac10690ad03ee1ddc3ce80db018a09f485783dd0126025c6a682d680cb031405b820d215a000403380d100863de400e80c500a63ad49eb83630506464c07782bf02c6032400883ab00ca3b8c28a8567023a09f4857807b26b619bc39040d18002034410680ef175e019c06480110756145427440d1816e031610690af00a642b42fd80f48187072c0958ee7024102ee121827c813f0cec88c401f838e007a049c00f04f9020e689801080e74cc404c403b818a13e2015ca5318260aac53b4011941a07e42d9813901264bcc0158037049a00440c980b7043d00ae04992f30b66)) (q (ReplayFast.packedGroup 5 0x1ec0a8804d00fe004c05a81f9041a022401780bd01be008c0b2801709aa0a140d6801b82323f8200ac07f016a002400a83d70095004603f8001047a08340f7801100b6006c043827d008e139a00dc23d03f2016c04383dd04fa022405e83110b5a03642a5804b02160172007c3dd04fa16b4025800f09d2506200bc08b015200ec00f802a801b005c006801b011a028a00bc1f90036005c01084cb00a20244621402183f2009a00bc1f9002e006c010801b004a0ad40fc87110052091c8498c088053006c0488025804a00a41f584cd00cd0096269806706a207e40168001157e0092013c01b002e00860108091009d008661d8017802e009a00dc01b0192132c01980d08037008400d84cd019d008606881f90041006e06b8247019a12ec3e1875324c6006a013c0270042310a019c1f9002f005c01980b101ad00ce05884d7019e032c2688028804f005c01080c90152104c1318ade802f00b4010805109ae019c00d870900020c6402f86570aee005a010c02100c6008440c80b300cd009618c805e8043008405880d48043009401080d301ad00860108025856a0234207800105c24c7c41583490ea61eb443380c306320332010c4132745003e007941c802f1ee4352400d83f2009400680430996009c04b801700f2191401e40178996009c070802100ee0d8435288330f92209c3d98061002e01e40508069030a1b6c01940a1869648f412580a6812f003402184cb017500360708061002e008404b800d0975025e070802106a2018400b869d004a02e4314813280c301dc03084b70175018604b80610982010c0708021011a065a030c0610982010a030c061012f12dc013406189da02ec0708021032e025c07080a1004207ec074806100d103860598076818b031404c4039807211fc81680c58bda031206ec01100b6021a06dcf5702fe3ab201fcac5007d01ce0788072805703c4015409981e20262022c0f1008901260788048803303c400c408581e2021201dc0f1007502a607880a881b303c4390409781e2025a037c0f100dd023e078808e811b03c4046408b81e2022a041c0f1010501b6078806c80fb03c403e407981e201e206bc0f115b503560788c3e803703c400d40d181e230e2067c0f1165503360788c06819303c4620401d81e20072062c5e3012501ae078806a817703c405d408181e20202060c0f115ce0fac5a0409b8806101415b4093841a414c0298093016a026a049d02f041a414c1da8052808f024c02540158a1a0052006c3510019005628e8014803b011c00e84051905011e2088403008d02b678f80ad1ded02fe34f87b3017e0a2493840bd826a) (q (ReplayFast.packedGroup 4 0x2941ed81f9096e0082007c0dd00fe08f40074003800602d400b40038006014a008c2850021000e0018036801b0d7c006401b8442003200cd2cf0019005e0018bea802b000c9e8400b854a0032003c0031eb1001612e800c8007001c001808503f201ac00240038006001e003800b099a131408a40038316001c005800107f6045422085f500b601640f7800300da005403240098132011403780950091001e0c58001000e026410680ad047a07e41238017016e0154004809d00d50026029807307aa002200bc099000200e42fa8441007e506426584cd015601d4111401181720034046808f010600ec054802b0256195c38080bf0839001e00883db004a005c26581ef0316000411e8011002a02dc02683fb016a07e4123820d017a008c0f987770f3a006400e8285098a06b401a8007003500760f78283069202340478abf0105006600080bd03de0a8c00b823d002202dc02a8041018e01fc00980b503f2007c07286f50de2009c24d848d096e027a003c07d003a026c0038018804f0e3c22780ae800f18a400380c0804b005c0c580110082031c03f8013016a07e404983db00a600040f783d5096e0084756803101b5008600f80e50dea185c22f809f0919007e2e18d48802f00441ed81ef0316000411e8011002a01b404080b707f6) (ReplayFast.packedGroup 2 0x4001800506320c7c0044005800604d402980c50492001a001c00103f608340068003016a0052001c00d000607e42d9805b063208f4043807f037a0a0c0bc8bb904fa0d540088019000a002c00d81b300e206d2006c00303f2003c02083db050605e45dc835500fe0c6400980b7016a004402b800d0dea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31101 : (runProg 6 (evenMask 217) (s31101,get4 s31101 0) p31101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h36 h44 h68 h76 h88 h90 h92 h100 h102 h104 h110 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u32 Z1606 32)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s31101 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,(R Z7446 u104 104),(R u1 Z4 1)⟩,⟨Z913,Z4730,Z913,Z913⟩,⟨(R u36 Z2035 36),Z5431,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z6546,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z211 1),Z3881,Z7702,(R u1 Z211 1)⟩,⟨(R Z1127 u118 118),Z4880,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2229,Z5835,Z2229,Z2229⟩,⟨(R u92 Z3106 92),Z6706,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u65 Z440 65),Z4166,(R Z7847 u44 44),(R u65 Z440 65)⟩,⟨Z1357,Z5065,Z1357,Z1357⟩,⟨(R u49 Z2510 49),Z6110,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),(R Z7121 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z705,Z4458,Z705,Z705⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5244,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2680,(R Z6294 u88 88),Z2680,Z2680⟩,⟨Z3503,(R Z7255 u118 118),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R Z7519 u88 88),(R u65 Z28 65)⟩,⟨Z964,Z4755,Z964,Z964⟩,⟨Z2105,Z5487,Z2105,Z2105⟩,⟨Z2966,Z6580,Z2966,Z2966⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z3988 u22 22),(R Z7739 u118 118),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1177 u88 88),Z4901,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2295,Z5857,Z2295,Z2295⟩,⟨(R u63 Z3140 63),Z6921,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4238,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R u92 (R Z1445 u76 76) 92) u96 96),Z5089,(R (R u92 (R Z1445 u76 76) 92) u96 96),(R (R u92 (R Z1445 u76 76) 92) u96 96)⟩,⟨(R u113 Z2536 113),(R Z6150 u44 44),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R Z3316 u96 96),(R (R Z7156 u104 104) u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4624,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1791,Z5308,Z1791,Z1791⟩,⟨(R u49 Z2719 49),(R Z6362 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3553,(R Z7290 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3811,(R (R (R Z7547 u44 44) u88 88) u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4787 u22 22),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2136,Z5507,Z2136,Z2136⟩,⟨(R u90 Z3006 90),(R Z6622 u118 118),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z308 15),Z4042,Z7767,(R u15 Z308 15)⟩,⟨(R Z1257 u26 26),(R (R Z4944 u22 22) u76 76),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u110 (R u102 Z2382 102) 110),Z5903,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R Z3198 u46 46),(R Z7009 u104 104),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R (R (R Z589 u4 4) u28 28) u44 44),(R Z4299 u22 22),(R (R (R Z589 u4 4) u28 28) u44 44),(R (R (R Z589 u4 4) u28 28) u44 44)⟩,⟨Z1495,Z5169,Z1495,Z1495⟩,⟨(R u113 Z2570 113),Z6198,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3394,(R Z7188 u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z759 15),Z4658,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1893 u38 38),(R Z5348 u22 22),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2814 63),(R Z6399 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3615,Z7331,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,Z7596,(R u65 Z128 65)⟩,⟨Z1059,Z4812,Z1059,Z1059⟩,⟨(R u110 Z2174 110),Z5702,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u127 Z3050 127),(R Z6654 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z375 u4 4),(R Z4116 u76 76),(R Z7800 u104 104),(R Z375 u4 4)⟩,⟨(R u90 Z1323 90),(R Z5001 u76 76),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6067,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),Z7058,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4356,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1544 90),(R Z5195 u22 22),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2624 113),Z6231,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3455,(R Z7220 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4698,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1978,(R Z5400 u22 22),Z1978,Z1978⟩,⟨Z2859,(R Z6507 u104 104),Z2859,Z2859⟩,⟨Z3656,(R (R Z7378 u44 44) u104 104),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3703,(R (R Z7472 u104 104) u118 118),(R u1 Z12 1)⟩,⟨Z935,(R (R Z4735 u22 22) u76 76),Z935,Z935⟩,⟨Z2039,Z5441,Z2039,Z2039⟩,⟨(R u49 Z2927 49),Z6558,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3886,(R (R Z7713 u44 44) u104 104),(R u65 Z225 65)⟩,⟨Z1133,Z4885,Z1133,Z1133⟩,⟨Z2238,Z5843,Z2238,Z2238⟩,⟨Z3111,(R Z6711 u118 118),Z3111,Z3111⟩⟩,⟨⟨(R u65 Z449 65),Z4176,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5072,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u49 Z2524 49),Z6130,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),Z7128,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u110 Z715 110),Z4484,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5286,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2691,Z6318,Z2691,Z2691⟩,⟨Z3512,Z7262,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R Z7525 u88 88),(R u65 Z32 65)⟩,⟨Z969,Z4764,Z969,Z969⟩,⟨Z2110,Z5491,Z2110,Z2110⟩,⟨Z2977,Z6591,Z2977,Z2977⟩⟩,⟨⟨Z276,Z4000,Z7747,Z276⟩,⟨(R u32 Z1187 32),(R Z4906 u76 76),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2319 u46 46),Z5864,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3154 127),(R Z6951 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4256 u22 22),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1457,Z5098,Z1457,Z1457⟩,⟨Z2541,Z6160,Z2541,Z2541⟩,⟨Z3323,(R Z7161 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z745 79),Z4632,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1813 u100 100),(R Z5315 u22 22),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2743 113),(R Z6370 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3561,Z7296,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R (R Z7552 u44 44) u88 88),(R u65 Z70 65)⟩,⟨(R u92 (R u68 Z1016 68) 92),(R Z4795 u22 22),(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨Z2156,Z5634,Z2156,Z2156⟩,⟨(R u90 Z3010 90),(R Z6631 u104 104),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4052 u76 76),(R (R Z7777 u44 44) u104 104),(R u79 Z328 79)⟩,⟨(R u90 Z1265 90),(R (R Z4948 u22 22) u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u110 Z2387 110),Z5943,(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨(R u110 Z3209 110),(R Z7021 u104 104),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4303 u22 22),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1500,Z5177,Z1500,Z1500⟩,⟨(R u113 Z2577 113),(R Z6206 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3417,(R Z7202 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z763 15),Z4668,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1899 102),(R Z5355 u22 22),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2824 63),Z6426,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3619,(R Z7348 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3861,(R Z7612 u104 104),(R u68 Z179 68)⟩,⟨Z1071,Z4832,Z1071,Z1071⟩,⟨(R u110 Z2179 110),Z5818,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u127 Z3061 127),(R Z6667 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z379 u4 4),(R Z4125 u22 22),(R (R Z7821 u104 104) u118 118),(R Z379 u4 4)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z5037 u76 76),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6079,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),Z7067,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z676,Z4363,Z676,Z676⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5202 u22 22),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z6250,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3462,Z7238,Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4703,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1999,(R Z5404 u22 22),Z1999,Z1999⟩,⟨Z2874,Z6522,Z2874,Z2874⟩,⟨Z3665,Z7387,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R Z7495 u88 88),(R u65 Z20 65)⟩,⟨Z939,(R Z4743 u76 76),Z939,Z939⟩,⟨(R u36 Z2049 36),Z5450,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2943 113),(R Z6563 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3951,(R Z7721 u118 118),(R u65 Z233 65)⟩,⟨Z1142,Z4890,Z1142,Z1142⟩,⟨Z2271,Z5848,Z2271,Z2271⟩,⟨(R u92 Z3115 92),Z6891,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z459,Z4188,Z459,Z459⟩,⟨(R u92 Z1375 92),(R Z5080 u22 22),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u113 Z2528 113),Z6136,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7134,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4494,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1756 102),Z5291,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2698 u100 100),(R Z6330 u44 44),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3524,(R (R Z7273 u44 44) u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R Z7530 u88 88),(R u1 Z41 1)⟩,⟨Z977,(R Z4768 u22 22),Z977,Z977⟩,⟨Z2119,Z5496,Z2119,Z2119⟩,⟨(R Z2990 u26 26),Z6600,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u102 Z286 102),Z4022,(R Z7753 u104 104),(R u102 Z286 102)⟩,⟨(R u32 Z1199 32),(R (R Z4921 u22 22) u76 76),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u110 Z2329 110),Z5868,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3166 127),(R Z6985 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4268 u22 22),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1470 u31 31),Z5124,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2545 49),Z6170,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3327,(R Z7174 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z749 79),Z4640,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1821 36),(R Z5323 u22 22),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2764,(R Z6378 u88 88),Z2764,Z2764⟩,⟨Z3579,(R Z7309 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3829,(R (R Z7560 u44 44) u88 88),(R u1 Z102 1)⟩,⟨(R Z1044 u22 22),Z4800,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2165,Z5647,Z2165,Z2165⟩,⟨(R u63 Z3019 63),(R (R Z6636 u44 44) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4060 u22 22) u76 76),(R Z7782 u44 44),(R u79 Z340 79)⟩,⟨Z1274,(R Z4953 u76 76),Z1274,Z1274⟩,⟨(R u110 (R u102 Z2391 102) 110),Z6035,(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R u110 Z3222 110),Z7042,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨Z643,(R Z4310 u22 22),Z643,Z643⟩,⟨(R u32 Z1516 32),Z5184,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2598 49),(R Z6214 u44 44),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3433,(R Z7207 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z767 15),Z4680,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1911,(R Z5361 u22 22),Z1911,Z1911⟩,⟨(R u127 Z2840 127),Z6439,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3635,Z7356,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z3866,Z7631,(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1107,Z4837,Z1107,Z1107⟩,⟨Z2189,Z5824,Z2189,Z2189⟩,⟨Z3073,(R Z6679 u44 44),Z3073,Z3073⟩⟩,⟨⟨Z406,Z4130,(R (R Z7826 u44 44) u104 104),Z406⟩,⟨(R u90 Z1331 90),(R Z5047 u76 76),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R (R Z2476 u44 44) u46 46),Z6091,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨(R u127 Z3254 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z688,Z4422,Z688,Z688⟩,⟨(R u32 (R (R Z1628 u28 28) u31 31) 32),(R Z5206 u22 22),(R u32 (R (R Z1628 u28 28) u31 31) 32),(R u32 (R (R Z1628 u28 28) u31 31) 32)⟩,⟨(R u36 Z2655 36),Z6262,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3467,Z7245,Z3467,Z3467⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4710,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2016,(R Z5409 u22 22),Z2016,Z2016⟩,⟨Z2881,Z6535,Z2881,Z2881⟩,⟨Z3680,(R Z7400 u88 88),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,(R Z7512 u88 88),(R u65 Z24 65)⟩,⟨Z949,(R Z4749 u76 76),Z949,Z949⟩,⟨Z2084,Z5481,Z2084,Z2084⟩,⟨(R u113 Z2955 113),Z6570,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z247,(R Z3976 u76 76),Z7731,Z247⟩,⟨Z1168,Z4897,Z1168,Z1168⟩,⟨(R Z2291 u76 76),Z5853,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3124,Z6906,Z3124,Z3124⟩⟩,⟨⟨Z474,Z4202,Z474,Z474⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z5084 u22 22),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u113 Z2532 113),(R Z6143 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3293 127),Z7146,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4504,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1770 36),Z5299,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2705 49),Z6346,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3545,(R Z7281 u118 118),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R (R Z7537 u88 88) u118 118),(R u1 Z45 1)⟩,⟨(R u92 Z998 92),Z4780,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2131,Z5503,Z2131,Z2131⟩,⟨(R u90 Z2998 90),(R Z6610 u44 44),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u102 Z292 102),Z4030,(R Z7760 u44 44),(R u102 Z292 102)⟩,⟨Z1235,(R Z4934 u76 76),Z1235,Z1235⟩,⟨(R u110 Z2377 110),Z5879,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3186,Z6998,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z557 79),(R Z4290 u22 22),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1490,Z5135,Z1490,Z1490⟩,⟨(R u49 Z2549 49),Z6190,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3376,(R Z7181 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z754 79),Z4650,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u36 (R Z1843 u4 4) 36) u44 44),(R Z5340 u22 22),(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R u36 (R Z1843 u4 4) 36) u44 44)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6390 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3596,(R Z7319 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3842,(R Z7581 u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1051,Z4807,Z1051,Z1051⟩,⟨(R u110 Z2169 110),Z5692,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u63 Z3036 63),(R (R Z6647 u104 104) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4092 u76 76),(R Z7790 u44 44),(R u79 Z346 79)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z4962 u76 76),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u110 Z2397 110),Z6050,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨(R u63 Z3235 63),(R Z7048 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4344,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1533 90),Z5189,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2610 49),Z6224,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3439,(R Z7212 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z793 79),Z4692,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z5394 u22 22),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u127 Z2849 127),Z6494,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3642,(R Z7365 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3875,Z7694,(R u1 Z195 1)⟩,⟨(R Z1123 u88 88),Z4847,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2217,Z5831,Z2217,Z2217⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6686 u44 44),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z424 1),Z4158,(R Z7834 u44 44),(R u1 Z424 1)⟩,⟨(R u90 Z1339 90),(R Z5051 u76 76),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u110 Z2492 110),Z6099,(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨(R u127 Z3260 127),(R (R Z7093 u88 88) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z696 u46 46),Z4444,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1659,Z5215,Z1659,Z1659⟩,⟨Z2665,(R Z6274 u44 44),Z2665,Z2665⟩,⟨Z3493,(R Z7250 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z4720,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2025 u104 104),(R Z5414 u22 22),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6540,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3690,Z7412,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3697,(R Z7454 u104 104),(R u1 Z5 1)⟩,⟨Z917,Z4732,Z917,Z917⟩,⟨(R u36 Z2036 36),Z5436,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2912,Z6547,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z212 1),Z3882,(R Z7705 u104 104),(R u1 Z212 1)⟩,⟨(R (R Z1128 u88 88) u118 118),Z4881,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2230,Z5836,Z2230,Z2230⟩,⟨(R u92 Z3107 92),Z6707,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u65 Z441 65),Z4168,(R Z7852 u118 118),(R u65 Z441 65)⟩,⟨Z1361,Z5066,Z1361,Z1361⟩,⟨(R u49 Z2511 49),(R Z6114 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),(R Z7123 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z708,Z4466,Z708,Z708⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5246,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2684,Z6306,Z2684,Z2684⟩,⟨Z3505,Z7256,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R (R Z7520 u88 88) u118 118),(R u65 Z29 65)⟩,⟨Z965,Z4756,Z965,Z965⟩,⟨Z2107,Z5488,Z2107,Z2107⟩,⟨Z2968,(R Z6582 u44 44),Z2968,Z2968⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3990,Z7740,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),Z4902,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2312,Z5858,Z2312,Z2312⟩,⟨(R u127 Z3151 127),(R Z6925 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4242,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1447,Z5090,Z1447,Z1447⟩,⟨(R u113 Z2537 113),(R Z6151 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R Z7157 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z742 79),Z4626,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,Z5309,Z1808,Z1808⟩,⟨Z2724,(R Z6363 u88 88),Z2724,Z2724⟩,⟨Z3557,Z7291,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R (R Z7549 u88 88) u104 104),(R u65 Z66 65)⟩,⟨(R u92 (R u68 Z1010 68) 92),(R Z4791 u22 22),(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨Z2144,Z5508,Z2144,Z2144⟩,⟨(R u90 Z3007 90),(R Z6623 u118 118),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z309 15),Z4044,(R Z7768 u118 118),(R u15 Z309 15)⟩,⟨(R Z1259 u26 26),(R (R Z4945 u22 22) u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u110 (R u102 Z2383 102) 110),Z5915,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨Z3199,(R (R Z7017 u44 44) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R (R (R Z590 u4 4) u28 28) u44 44),(R Z4300 u22 22),(R (R (R Z590 u4 4) u28 28) u44 44),(R (R (R Z590 u4 4) u28 28) u44 44)⟩,⟨Z1496,Z5174,Z1496,Z1496⟩,⟨(R u113 Z2571 113),Z6199,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3395,Z7191,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z760 15),Z4660,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1894 u38 38),(R Z5349 u22 22),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2815 63),Z6410,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3616,Z7343,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,Z7604,(R u65 Z129 65)⟩,⟨Z1063,Z4826,Z1063,Z1063⟩,⟨(R u110 Z2175 110),Z5704,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u127 Z3051 127),(R Z6655 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z376 u4 4),(R Z4118 u76 76),(R (R Z7801 u104 104) u118 118),(R Z376 u4 4)⟩,⟨(R u90 Z1324 90),(R Z5031 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6070,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7062,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4358,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1545 90),(R Z5196 u22 22),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2632 113),Z6234,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3456,(R Z7222 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4699,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1980,(R Z5401 u22 22),Z1980,Z1980⟩,⟨Z2871,Z6510,Z2871,Z2871⟩,⟨Z3658,(R Z7380 u104 104),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3704,(R Z7490 u88 88),(R u1 Z15 1)⟩,⟨Z936,(R Z4736 u76 76),Z936,Z936⟩,⟨Z2040,Z5442,Z2040,Z2040⟩,⟨(R u49 Z2930 49),Z6559,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3895,(R Z7715 u104 104),(R u65 Z226 65)⟩,⟨Z1135,Z4886,Z1135,Z1135⟩,⟨Z2240,Z5844,Z2240,Z2240⟩,⟨(R u92 Z3112 92),Z6884,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u65 Z450 65),Z4178,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5073 u22 22),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u113 Z2525 113),Z6131,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),Z7129,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u110 Z716 110),Z4486,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1712,Z5288,Z1712,Z1712⟩,⟨(R Z2694 u100 100),(R Z6322 u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3517,(R Z7263 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R (R Z7526 u44 44) u88 88),(R u65 Z34 65)⟩,⟨Z970,Z4765,Z970,Z970⟩,⟨Z2112,Z5492,Z2112,Z2112⟩,⟨Z2979,(R Z6594 u118 118),Z2979,Z2979⟩⟩,⟨⟨(R u102 Z277 102),Z4002,(R (R Z7749 u44 44) u104 104),(R u102 Z277 102)⟩,⟨(R u32 Z1190 32),(R Z4909 u76 76),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u110 Z2326 110),Z5865,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3162 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4262 u22 22),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1464,Z5099,Z1464,Z1464⟩,⟨(R u49 Z2542 49),(R Z6162 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,(R Z7166 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z746 79),Z4634,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1814 u100 100),(R Z5319 u22 22),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2744 113),(R Z6371 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3572,Z7299,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R Z7556 u88 88),(R u65 Z71 65)⟩,⟨Z1023,(R Z4796 u22 22),Z1023,Z1023⟩,⟨(R (R Z2158 u44 44) u46 46),Z5643,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u90 Z3011 90),(R Z6632 u104 104),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4054 u76 76),(R Z7779 u104 104),(R u79 Z331 79)⟩,⟨(R u90 Z1267 90),(R (R Z4949 u22 22) u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u110 (R u102 Z2388 102) 110),Z6030,(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R u110 Z3213 110),(R Z7025 u118 118),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4304 u22 22),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 Z1503 32),Z5178,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2593 u118 118),(R Z6207 u104 104),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3418,(R Z7204 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4672,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u102 Z1900 102),(R Z5356 u22 22),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2826 63),(R Z6430 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3620,Z7350,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z3862,(R Z7615 u104 104),(R (R u68 Z188 68) u76 76)⟩,⟨Z1072,Z4834,Z1072,Z1072⟩,⟨(R u110 Z2180 110),Z5819,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u127 Z3062 127),Z6670,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4126 u22 22),(R Z7822 u104 104),(R u68 Z380 68)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R Z5038 u76 76),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6082 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7077 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z677,Z4364,Z677,Z677⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5203 u22 22),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),Z6254,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3463,Z7240,Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4704,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2001,(R Z5405 u22 22),Z2001,Z2001⟩,⟨Z2875,(R Z6526 u118 118),Z2875,Z2875⟩,⟨Z3666,(R Z7389 u44 44),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R (R Z7496 u44 44) u88 88),(R u65 Z21 65)⟩,⟨Z940,(R Z4746 u76 76),Z940,Z940⟩,⟨Z2050,Z5451,Z2050,Z2050⟩,⟨(R u113 Z2946 113),(R Z6564 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3955,(R Z7724 u44 44),(R u65 Z237 65)⟩,⟨(R Z1153 u31 31),Z4891,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2274,Z5849,Z2274,Z2274⟩,⟨(R u92 Z3116 92),(R Z6894 u104 104),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨Z463,(R Z4190 u22 22),Z463,Z463⟩,⟨(R u92 Z1376 92),(R Z5081 u22 22),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u113 Z2529 113),Z6138,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7139,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4498,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1757 102),Z5294,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2699 u100 100),(R Z6331 u44 44),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3525,(R Z7275 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R (R Z7532 u88 88) u104 104),(R u1 Z42 1)⟩,⟨Z983,Z4769,Z983,Z983⟩,⟨Z2121,Z5499,Z2121,Z2121⟩,⟨Z2992,(R Z6602 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z287,Z4024,(R Z7754 u44 44),Z287⟩,⟨(R u32 Z1200 32),(R Z4922 u76 76),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2347,Z5869,Z2347,Z2347⟩,⟨Z3175,Z6989,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z551 79),(R Z4282 u22 22),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1471 u31 31),Z5126,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2546 49),Z6174,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,Z7177,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z751 79),Z4644,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1824 36),(R Z5324 u22 22),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2774 u38 38),(R Z6379 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3589,(R Z7310 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R (R Z7564 u88 88) u118 118),(R u1 Z104 1)⟩,⟨(R Z1045 u22 22),Z4801,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2166,Z5651,Z2166,Z2166⟩,⟨(R u63 Z3023 63),(R Z6642 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4061 u76 76),Z7786,(R u79 Z341 79)⟩,⟨Z1287,(R Z4954 u76 76),Z1287,Z1287⟩,⟨(R u110 (R u102 Z2392 102) 110),Z6038,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨(R Z3225 u118 118),Z7043,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z645 79),Z4318,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5185,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2607 49),(R Z6215 u44 44),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3434,(R (R Z7208 u88 88) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4682,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1923,(R Z5362 u22 22),Z1923,Z1923⟩,⟨(R u127 Z2841 127),Z6440,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3637,(R Z7360 u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z3868,(R Z7632 u118 118),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨Z1108,Z4841,Z1108,Z1108⟩,⟨(R Z2211 u44 44),Z5825,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3082,(R Z6680 u44 44),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z414 1),Z4138,(R (R Z7830 u104 104) u118 118),(R u1 Z414 1)⟩,⟨(R u90 Z1332 90),(R Z5048 u76 76),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6094 u118 118),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3256 127),(R Z7089 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z692,Z4438,Z692,Z692⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),(R Z5207 u22 22),(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨(R u36 Z2657 36),(R Z6266 u104 104),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3488,(R Z7246 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z4712,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2019,(R Z5410 u22 22),Z2019,Z2019⟩,⟨Z2883,Z6536,Z2883,Z2883⟩,⟨Z3683,(R Z7401 u88 88),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R Z7513 u88 88),(R u65 Z25 65)⟩,⟨Z950,(R Z4750 u76 76),Z950,Z950⟩,⟨Z2089,Z5484,Z2089,Z2089⟩,⟨(R u113 Z2958 113),Z6571,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z258,Z3978,(R Z7734 u104 104),Z258⟩,⟨Z1171,Z4898,Z1171,Z1171⟩,⟨(R (R Z2292 u76 76) u100 100),Z5854,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u63 Z3126 63),Z6907,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4206,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z5085 u22 22),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u113 Z2533 113),(R Z6144 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3295 127),(R Z7152 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4510,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1771 36),Z5303,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2706 49),(R Z6350 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3546,(R Z7284 u44 44),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3794,(R (R Z7539 u88 88) u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),Z4781,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2133,Z5504,Z2133,Z2133⟩,⟨(R u90 Z3001 90),(R Z6611 u44 44),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u102 Z293 102),Z4032,(R (R Z7761 u44 44) u118 118),(R u102 Z293 102)⟩,⟨Z1247,(R (R Z4937 u22 22) u76 76),Z1247,Z1247⟩,⟨(R u110 Z2378 110),Z5883,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3188,(R Z6999 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R (R Z586 u4 4) u28 28),(R Z4294 u22 22),(R (R Z586 u4 4) u28 28),(R (R Z586 u4 4) u28 28)⟩,⟨Z1491,Z5136,Z1491,Z1491⟩,⟨(R u49 Z2550 49),Z6191,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,(R Z7183 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z755 79),Z4652,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u36 (R Z1844 u4 4) 36) u44 44),(R Z5344 u22 22),(R (R u36 (R Z1844 u4 4) 36) u44 44),(R (R u36 (R Z1844 u4 4) 36) u44 44)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6394 u88 88) u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3602,Z7321,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3845,(R Z7592 u44 44),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1052,Z4809,Z1052,Z1052⟩,⟨Z2171,Z5694,Z2171,Z2171⟩,⟨(R u63 Z3037 63),(R Z6650 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z353,(R Z4096 u76 76),(R Z7794 u118 118),Z353⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z4963 u76 76),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2401,Z6058,Z2401,Z2401⟩,⟨(R u63 Z3237 63),(R Z7051 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4346,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1534,Z5190,Z1534,Z1534⟩,⟨(R u113 Z2621 113),(R Z6226 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3446,(R (R Z7213 u88 88) u118 118),Z3446,Z3446⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4694,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u110 (R u102 Z1968 102) 110),(R Z5395 u22 22),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u127 Z2850 127),Z6495,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3651,Z7371,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3876,(R Z7695 u118 118),(R u1 Z200 1)⟩,⟨(R (R Z1124 u88 88) u118 118),Z4848,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2219,Z5832,Z2219,Z2219⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6687 u44 44),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4160,(R Z7836 u44 44),(R u1 Z426 1)⟩,⟨Z1341,(R Z5057 u22 22),Z1341,Z1341⟩,⟨(R u110 Z2493 110),Z6102,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R u127 Z3261 127),(R Z7094 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z697 u46 46),Z4450,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5218,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2666 36),Z6282,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3495,Z7251,Z3495,Z3495⟩⟩,⟨⟨(R u90 Z901 90),Z4724,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R Z2027 u104 104),(R Z5415 u22 22),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R Z6542 u104 104),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩,⟨Z3691,Z7422,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3699,(R (R Z7469 u44 44) u104 104),(R u1 Z6 1)⟩,⟨Z922,(R Z4733 u76 76),Z922,Z922⟩,⟨(R u36 Z2037 36),Z5439,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2920 49),(R Z6550 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3883,(R Z7707 u44 44),(R u1 Z213 1)⟩,⟨Z1129,Z4882,Z1129,Z1129⟩,⟨Z2236,Z5838,Z2236,Z2236⟩,⟨Z3109,Z6708,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z446 65),Z4170,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5069,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u49 Z2514 49),Z6118,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3267 63),Z7125,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u110 Z710 110),Z4468,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5251,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2686,Z6310,Z2686,Z2686⟩,⟨Z3506,(R Z7258 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R Z7522 u88 88),(R u65 Z30 65)⟩,⟨Z966,Z4761,Z966,Z966⟩,⟨Z2108,Z5489,Z2108,Z2108⟩,⟨Z2971,(R Z6583 u44 44),Z2971,Z2971⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3992,(R Z7741 u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),Z4903,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2316 u46 46),Z5859,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u127 Z3152 127),(R Z6948 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4250,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1452,Z5094,Z1452,Z1452⟩,⟨(R u113 Z2538 113),Z6158,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,(R Z7158 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z743 79),Z4628,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1809,Z5311,Z1809,Z1809⟩,⟨(R u113 Z2738 113),(R Z6364 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3559,(R Z7292 u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R (R (R Z7550 u88 88) u104 104) u118 118),(R u65 Z67 65)⟩,⟨(R u92 Z1011 92),(R Z4792 u22 22),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2145,Z5628,Z2145,Z2145⟩,⟨Z3008,Z6627,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z314 15),Z4046,Z7770,(R u15 Z314 15)⟩,⟨(R Z1260 u26 26),(R (R Z4946 u22 22) u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u110 (R u102 Z2385 102) 110),Z5931,(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R Z3200 u46 46),(R Z7019 u104 104),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R (R (R Z591 u4 4) u28 28) u44 44),(R Z4301 u22 22),(R (R (R Z591 u4 4) u28 28) u44 44),(R (R (R Z591 u4 4) u28 28) u44 44)⟩,⟨Z1497,Z5175,Z1497,Z1497⟩,⟨(R u113 Z2575 113),Z6202,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3397,(R Z7195 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4662,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1896 u38 38),(R Z5350 u22 22),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2820 63),(R Z6422 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3617,Z7345,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R Z7605 u104 104),(R u65 Z130 65)⟩,⟨Z1064,Z4830,Z1064,Z1064⟩,⟨Z2176,Z5705,Z2176,Z2176⟩,⟨(R u127 Z3056 127),Z6663,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z377,(R Z4120 u76 76),(R Z7802 u104 104),Z377⟩,⟨(R u92 (R u90 Z1325 90) 92),(R Z5032 u76 76),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6071,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7063 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z669,Z4361,Z669,Z669⟩,⟨Z1546,(R Z5200 u22 22),Z1546,Z1546⟩,⟨(R u113 Z2633 113),(R Z6238 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3458,(R Z7225 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4700,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,(R Z5402 u22 22),Z1989,Z1989⟩,⟨Z2872,Z6511,Z2872,Z2872⟩,⟨Z3661,(R (R Z7381 u104 104) u118 118),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R Z7491 u88 88),(R u1 Z18 1)⟩,⟨Z937,(R Z4738 u76 76),Z937,Z937⟩,⟨(R u36 Z2047 36),Z5447,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u49 Z2932 49),Z6560,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3915,(R (R Z7716 u104 104) u118 118),(R u65 Z227 65)⟩,⟨Z1136,Z4888,Z1136,Z1136⟩,⟨Z2241,Z5845,Z2241,Z2241⟩,⟨(R u92 Z3113 92),(R Z6887 u88 88),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u65 Z452 65),Z4184,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u92 Z1369 92),(R Z5075 u22 22),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u113 Z2526 113),Z6134,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7130 u104 104),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z718,Z4488,Z718,Z718⟩,⟨(R Z1737 u38 38),Z5289,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2696 u100 100),(R Z6323 u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3521,Z7264,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3761,(R Z7528 u88 88),Z35⟩,⟨Z971,Z4766,Z971,Z971⟩,⟨Z2113,Z5493,Z2113,Z2113⟩,⟨(R Z2987 u26 26),(R Z6595 u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u102 Z283 102),Z4004,(R Z7751 u104 104),(R u102 Z283 102)⟩,⟨(R u32 Z1191 32),(R Z4916 u76 76),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u110 Z2327 110),Z5866,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3163 127),(R (R Z6954 u44 44) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4264 u22 22),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1465,Z5100,Z1465,Z1465⟩,⟨(R u49 Z2543 49),Z6166,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,(R Z7170 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),Z4636,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1815 u100 100),(R Z5320 u22 22),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2745 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3575,(R Z7300 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3827,(R (R Z7558 u44 44) u88 88),Z88⟩,⟨Z1037,(R Z4797 u22 22),Z1037,Z1037⟩,⟨(R u110 Z2163 110),Z5644,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3012,(R (R Z6634 u44 44) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4058 u22 22) u76 76),(R (R Z7780 u104 104) u118 118),(R u79 Z334 79)⟩,⟨(R u90 Z1268 90),(R (R Z4950 u22 22) u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u110 (R u102 Z2389 102) 110),Z6031,(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R u110 Z3215 110),(R Z7028 u44 44),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4306 u22 22),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 Z1504 32),Z5179,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2594,Z6210,Z2594,Z2594⟩,⟨Z3420,(R Z7205 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z765 15),Z4676,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1901 102),(R Z5359 u22 22),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2834 127),(R Z6431 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3632,Z7352,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),Z3863,(R (R Z7616 u104 104) u118 118),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨Z1074,Z4835,Z1074,Z1074⟩,⟨Z2182,Z5820,Z2182,Z2182⟩,⟨(R u127 Z3063 127),Z6671,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u68 Z390 68),(R Z4127 u22 22),(R (R Z7824 u44 44) u104 104),(R u68 Z390 68)⟩,⟨(R u92 (R u90 Z1329 90) 92),(R Z5042 u76 76),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2454,(R Z6083 u44 44),Z2454,Z2454⟩,⟨(R u127 Z3252 127),(R Z7084 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z682,Z4366,Z682,Z682⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5204 u22 22),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2645,Z6255,Z2645,Z2645⟩,⟨Z3464,(R Z7241 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4706,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2002,(R Z5407 u22 22),Z2002,Z2002⟩,⟨Z2878,Z6530,Z2878,Z2878⟩,⟨Z3668,(R Z7395 u118 118),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,(R Z7498 u88 88),(R u65 Z22 65)⟩,⟨Z941,(R Z4747 u76 76),Z941,Z941⟩,⟨(R Z2054 u38 38),Z5452,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2947 113),Z6566,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3970,(R (R Z7725 u44 44) u118 118),(R u65 Z238 65)⟩,⟨(R Z1154 u31 31),Z4894,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2280,Z5851,Z2280,Z2280⟩,⟨(R u92 Z3117 92),(R Z6896 u44 44),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨Z470,(R Z4192 u22 22),Z470,Z470⟩,⟨Z1381,(R Z5082 u22 22),Z1381,Z1381⟩,⟨(R u113 Z2530 113),Z6139,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),Z7144,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4500,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1762 u100 100),Z5295,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2700,Z6338,Z2700,Z2700⟩,⟨Z3536,(R (R Z7276 u104 104) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R (R Z7534 u44 44) u88 88),(R u1 Z43 1)⟩,⟨(R (R Z994 u4 4) u28 28),Z4776,(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z2125,Z5501,Z2125,Z2125⟩,⟨Z2994,(R Z6603 u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u102 Z288 102),Z4026,Z7756,(R u102 Z288 102)⟩,⟨(R u32 Z1202 32),(R Z4929 u76 76),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u110 Z2375 110),Z5870,(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨Z3177,(R Z6994 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),(R Z4286 u22 22),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1481,Z5131,Z1481,Z1481⟩,⟨(R u49 Z2547 49),(R Z6178 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3372,Z7178,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z752 79),Z4646,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1830 36),(R Z5325 u22 22),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2775 u22 22),(R (R Z6382 u44 44) u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3591,(R (R Z7313 u88 88) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3831,(R Z7565 u88 88),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1046 u22 22),Z4805,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u110 Z2167 110),Z5683,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u63 Z3024 63),(R Z6643 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4062 u76 76),(R Z7788 u44 44),(R u79 Z343 79)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z4958 u76 76),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u110 Z2393 110),Z6042,(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨(R u63 Z3233 63),(R Z7046 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4322,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1531 90),Z5186,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2608 49),Z6222,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3436,(R Z7209 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z786 79),Z4684,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z5390 u22 22),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u127 Z2846 127),(R Z6442 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3639,Z7361,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),Z3873,Z7688,(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨Z1110,Z4845,Z1110,Z1110⟩,⟨(R Z2212 u44 44),Z5828,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3092 u44 44),(R (R Z6682 u44 44) u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4140,(R Z7831 u104 104),(R u1 Z415 1)⟩,⟨(R u90 Z1333 90),(R Z5049 u76 76),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2478 u46 46),(R Z6095 u118 118),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u127 Z3257 127),(R (R Z7090 u44 44) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z694 u46 46),Z4440,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5209,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u36 Z2661 36),(R Z6267 u104 104),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3489,Z7247,Z3489,Z3489⟩⟩,⟨⟨(R Z887 u22 22),Z4716,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2022,(R Z5412 u22 22),Z2022,Z2022⟩,⟨Z2884,Z6538,Z2884,Z2884⟩,⟨Z3684,(R (R Z7404 u88 88) u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R (R Z7515 u88 88) u104 104),(R u65 Z26 65)⟩,⟨Z960,(R Z4752 u22 22),Z960,Z960⟩,⟨Z2096,Z5485,Z2096,Z2096⟩,⟨Z2961,(R Z6575 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R Z268 u22 22),Z3982,Z7735,(R Z268 u22 22)⟩,⟨Z1174,Z4899,Z1174,Z1174⟩,⟨(R (R Z2293 u76 76) u100 100),Z5855,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u63 Z3127 63),(R Z6910 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4230,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u92 Z1429 92),(R Z5086 u22 22),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u113 Z2534 113),Z6146,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3296 127),(R (R Z7153 u44 44) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4512,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1772 36),Z5305,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2707 49),(R Z6358 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3547,(R (R Z7285 u44 44) u118 118),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3803,(R (R Z7541 u44 44) u88 88),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u92 (R u68 Z1004 68) 92),(R Z4784 u22 22),(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨Z2134,Z5505,Z2134,Z2134⟩,⟨Z3002,Z6618,Z3002,Z3002⟩⟩,⟨⟨Z294,Z4034,(R Z7762 u44 44),Z294⟩,⟨Z1248,(R (R Z4939 u22 22) u76 76),Z1248,Z1248⟩,⟨(R u110 (R u102 Z2379 102) 110),Z5887,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨Z3192,(R Z7002 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4297 u22 22),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1493,Z5167,Z1493,Z1493⟩,⟨(R u49 Z2551 49),Z6194,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3380,(R Z7186 u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z757 79),Z4654,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,(R Z5345 u22 22),Z1871,Z1871⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6395 u88 88) u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3613,Z7324,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,Z7594,(R u65 Z126 65)⟩,⟨Z1053,Z4810,Z1053,Z1053⟩,⟨Z2172,Z5698,Z2172,Z2172⟩,⟨(R u127 Z3045 127),(R Z6651 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z369,(R Z4106 u76 76),Z7795,Z369⟩,⟨(R u90 Z1320 90),(R Z4964 u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6062,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3239 63),(R Z7054 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4350,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1535,Z5191,Z1535,Z1535⟩,⟨(R u113 Z2622 113),(R Z6227 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3451,(R Z7214 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z811,Z4696,Z811,Z811⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5396 u22 22),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u127 Z2852 127),Z6502,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3652,(R Z7375 u118 118),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3879,(R Z7698 u104 104),(R u1 Z201 1)⟩,⟨(R (R Z1125 u88 88) u118 118),Z4876,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2223,Z5833,Z2223,Z2223⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6702 u118 118),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4162,Z7841,(R u65 Z434 65)⟩,⟨Z1355,Z5058,Z1355,Z1355⟩,⟨(R u110 Z2496 110),Z6103,(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨(R u127 Z3263 127),Z7118,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z702,Z4454,Z702,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5219,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2667 36),(R Z6286 u118 118),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3496,(R Z7252 u44 44),Z3496,Z3496⟩⟩,⟨⟨(R u90 Z905 90),Z4726,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z2028 u104 104),(R Z5416 u22 22),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R Z6543 u104 104),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩,⟨Z3692,(R Z7437 u104 104),Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3701,(R Z7471 u104 104),(R u1 Z8 1)⟩,⟨Z934,(R Z4734 u76 76),Z934,Z934⟩,⟨Z2038,Z5440,Z2038,Z2038⟩,⟨(R u49 Z2921 49),(R Z6551 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3885,Z7709,(R u65 Z221 65)⟩,⟨Z1130,Z4884,Z1130,Z1130⟩,⟨Z2237,Z5839,Z2237,Z2237⟩,⟨(R u92 Z3110 92),(R Z6710 u118 118),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u65 Z447 65),Z4174,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5070,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u49 Z2518 49),Z6126,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7126 u118 118),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z711,Z4482,Z711,Z711⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5257,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2688,Z6314,Z2688,Z2688⟩,⟨Z3510,(R Z7260 u44 44),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R (R Z7524 u88 88) u104 104),(R u65 Z31 65)⟩,⟨Z967,Z4763,Z967,Z967⟩,⟨Z2109,Z5490,Z2109,Z2109⟩,⟨Z2976,(R Z6584 u44 44),Z2976,Z2976⟩⟩,⟨⟨Z275,Z3998,Z7742,Z275⟩,⟨Z1181,(R (R Z4905 u22 22) u76 76),Z1181,Z1181⟩,⟨(R Z2318 u46 46),Z5863,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3153 127),(R Z6949 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,(R Z4254 u22 22),Z512,Z512⟩,⟨Z1454,Z5095,Z1454,Z1454⟩,⟨(R u113 Z2540 113),Z6159,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,Z7160,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z744 79),Z4630,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1812 u100 100),(R Z5314 u22 22),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2739 113),(R Z6366 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3560,(R Z7293 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R (R Z7551 u88 88) u104 104),(R u65 Z68 65)⟩,⟨(R u68 Z1012 68),(R Z4793 u22 22),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2146,Z5629,Z2146,Z2146⟩,⟨(R u90 Z3009 90),(R Z6630 u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z320 15),Z4048,Z7775,(R u15 Z320 15)⟩,⟨(R u90 Z1262 90),(R (R Z4947 u22 22) u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u110 Z2386 110),(R Z5935 u44 44),(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨(R Z3201 u46 46),(R (R Z7020 u104 104) u118 118),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z618,(R Z4302 u22 22),Z618,Z618⟩,⟨Z1499,Z5176,Z1499,Z1499⟩,⟨(R u113 Z2576 113),Z6203,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3412,(R Z7200 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z762 15),Z4664,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1897,(R Z5351 u22 22),Z1897,Z1897⟩,⟨(R u63 Z2823 63),(R Z6423 u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3618,(R Z7346 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3860,Z7611,(R u68 Z173 68)⟩,⟨Z1070,Z4831,Z1070,Z1070⟩,⟨Z2177,Z5706,Z2177,Z2177⟩,⟨(R u127 Z3057 127),Z6664,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z378 u4 4),Z4122,(R Z7809 u44 44),(R Z378 u4 4)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z5033 u76 76),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6075 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7066 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,Z4362,Z671,Z671⟩,⟨(R Z1550 u96 96),(R Z5201 u22 22),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2634 113),Z6242,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3460,Z7226,Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4701,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1993,(R Z5403 u22 22),Z1993,Z1993⟩,⟨Z2873,(R Z6514 u44 44),Z2873,Z2873⟩,⟨Z3663,(R Z7382 u104 104),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R (R Z7494 u88 88) u104 104),(R u65 Z19 65)⟩,⟨Z938,(R Z4739 u76 76),Z938,Z938⟩,⟨(R u36 Z2048 36),Z5448,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2940 113),(R Z6562 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3946,(R Z7717 u104 104),(R u65 Z232 65)⟩,⟨Z1141,Z4889,Z1141,Z1141⟩,⟨Z2269,Z5847,Z2269,Z2269⟩,⟨Z3114,Z6890,Z3114,Z3114⟩⟩,⟨⟨Z455,Z4186,Z455,Z455⟩,⟨(R u92 Z1370 92),(R Z5076 u22 22),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u113 Z2527 113),Z6135,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),(R Z7132 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4490,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1755 102),Z5290,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2697 u100 100),Z6326,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3522,(R Z7265 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R (R Z7529 u88 88) u118 118),(R u1 Z40 1)⟩,⟨Z974,Z4767,Z974,Z974⟩,⟨Z2115,Z5494,Z2115,Z2115⟩,⟨(R Z2989 u26 26),Z6599,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z284,Z4018,(R (R Z7752 u104 104) u118 118),Z284⟩,⟨Z1192,(R Z4917 u76 76),Z1192,Z1192⟩,⟨(R u110 Z2328 110),Z5867,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3164 127),(R (R Z6957 u88 88) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4266 u22 22),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1466,Z5101,Z1466,Z1466⟩,⟨(R u49 Z2544 49),Z6167,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3326,Z7171,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z748 79),Z4638,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1819 36),(R Z5321 u22 22),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2755,(R (R Z6375 u88 88) u104 104),Z2755,Z2755⟩,⟨Z3578,(R Z7307 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3828,(R (R (R Z7559 u44 44) u88 88) u118 118),(R u1 Z100 1)⟩,⟨Z1038,(R Z4798 u22 22),Z1038,Z1038⟩,⟨Z2164,Z5645,Z2164,Z2164⟩,⟨Z3018,(R (R Z6635 u44 44) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4059 u22 22) u76 76),(R Z7781 u104 104),(R u79 Z335 79)⟩,⟨Z1273,(R (R Z4951 u22 22) u76 76),Z1273,Z1273⟩,⟨(R u110 Z2390 110),Z6034,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u110 Z3219 110),(R Z7039 u88 88),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4308 u22 22),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,Z5183,Z1510,Z1510⟩,⟨(R u49 Z2597 49),Z6211,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3432,(R Z7206 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4678,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u102 Z1905 102),(R Z5360 u22 22),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2837 127),Z6438,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3633,(R Z7355 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3864,(R Z7617 u104 104),(R (R u68 Z190 68) u100 100)⟩,⟨Z1075,Z4836,Z1075,Z1075⟩,⟨Z2186,Z5823,Z2186,Z2186⟩,⟨Z3071,(R Z6678 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4128 u22 22),(R (R (R Z7825 u44 44) u104 104) u118 118),(R (R Z403 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z5043 u76 76),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R (R Z2475 u44 44) u46 46),Z6090,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨(R u127 Z3253 127),(R Z7085 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z683,Z4368,Z683,Z683⟩,⟨(R u32 (R (R Z1627 u28 28) u31 31) 32),(R Z5205 u22 22),(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u32 (R (R Z1627 u28 28) u31 31) 32)⟩,⟨Z2647,Z6258,Z2647,Z2647⟩,⟨Z3465,(R Z7243 u44 44),Z3465,Z3465⟩⟩,⟨⟨Z864,Z4708,Z864,Z864⟩,⟨Z2015,(R Z5408 u22 22),Z2015,Z2015⟩,⟨Z2880,Z6534,Z2880,Z2880⟩,⟨Z3670,(R Z7397 u118 118),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R Z7500 u88 88),(R u65 Z23 65)⟩,⟨Z948,(R Z4748 u76 76),Z948,Z948⟩,⟨Z2083,Z5453,Z2083,Z2083⟩,⟨(R u113 Z2952 113),Z6567,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3974 u76 76),(R Z7730 u118 118),(R u65 Z239 65)⟩,⟨Z1167,Z4896,Z1167,Z1167⟩,⟨(R (R Z2290 u76 76) u100 100),Z5852,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3118,(R Z6903 u88 88),Z3118,Z3118⟩⟩,⟨⟨Z472,Z4194,Z472,Z472⟩,⟨Z1393,(R Z5083 u22 22),Z1393,Z1393⟩,⟨(R u113 Z2531 113),(R Z6142 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),(R Z7145 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4502,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,Z5297,Z1765,Z1765⟩,⟨(R u49 Z2701 49),(R Z6342 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3542,(R Z7277 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R Z7536 u88 88),(R u1 Z44 1)⟩,⟨(R (R Z995 u4 4) u28 28),Z4777,(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨Z2130,Z5502,Z2130,Z2130⟩,⟨(R u90 Z2995 90),Z6607,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u102 Z289 102),Z4028,Z7758,(R u102 Z289 102)⟩,⟨(R Z1205 u22 22),(R Z4933 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u110 (R u102 Z2376 102) 110),Z5872,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨Z3182,(R Z6996 u44 44),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z556 79),(R Z4288 u22 22),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1482,Z5134,Z1482,Z1482⟩,⟨(R u49 Z2548 49),Z6182,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,Z7180,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z753 79),Z4648,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u36 (R Z1842 u4 4) 36) u44 44),(R Z5326 u22 22),(R (R u36 (R Z1842 u4 4) 36) u44 44),(R (R u36 (R Z1842 u4 4) 36) u44 44)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6383 u44 44) u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3595,(R (R Z7315 u44 44) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3832,(R (R Z7566 u88 88) u118 118),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1048 u22 22),Z4806,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u110 Z2168 110),Z5689,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u63 Z3025 63),(R (R Z6646 u104 104) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4063 u76 76),(R (R Z7789 u44 44) u118 118),(R u79 Z344 79)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R Z4959 u76 76),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u110 (R u102 Z2394 102) 110),(R Z6046 u88 88),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R u63 Z3234 63),Z7047,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4338,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1532 90),Z5187,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2609 49),Z6223,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3437,(R (R Z7210 u44 44) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z788 79),Z4690,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1957 102),(R Z5393 u22 22),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2847 127),Z6446,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3641,(R Z7363 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z194,Z3874,(R Z7690 u104 104),Z194⟩,⟨Z1119,Z4846,Z1119,Z1119⟩,⟨(R Z2214 u44 44),Z5830,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3093 u28 28),(R (R Z6683 u44 44) u118 118),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u1 Z423 1),Z4142,(R (R Z7832 u104 104) u118 118),(R u1 Z423 1)⟩,⟨(R u90 Z1334 90),(R Z5050 u76 76),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2479 u44 44),Z6098,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3259 127),(R Z7092 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z695 u46 46),Z4442,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u32 (R (R Z1631 u28 28) u31 31) 32),Z5210,(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u32 (R (R Z1631 u28 28) u31 31) 32)⟩,⟨(R u36 Z2664 36),Z6270,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3491,Z7248,Z3491,Z3491⟩⟩,⟨⟨(R Z888 u26 26),Z4718,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2024 u104 104),(R Z5413 u22 22),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6539,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3686,(R (R Z7406 u44 44) u88 88),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R (R Z7517 u44 44) u88 88),(R u65 Z27 65)⟩,⟨Z961,Z4753,Z961,Z961⟩,⟨Z2104,Z5486,Z2104,Z2104⟩,⟨Z2965,Z6579,Z2965,Z2965⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z3986 u22 22),(R Z7736 u44 44),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1176 u88 88),Z4900,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5856,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u63 Z3128 63),(R Z6912 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4234,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z5087 u22 22),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u113 Z2535 113),Z6147,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3298 127),(R Z7155 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4622,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1783,Z5307,Z1783,Z1783⟩,⟨(R u49 Z2712 49),(R Z6359 u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3550,(R Z7286 u44 44),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3810,(R (R Z7546 u88 88) u104 104),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u92 Z1005 92),(R Z4786 u22 22),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2135,Z5506,Z2135,Z2135⟩,⟨(R u90 Z3004 90),Z6619,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z300,Z4038,(R Z7766 u118 118),Z300⟩,⟨(R Z1256 u26 26),(R (R Z4940 u22 22) u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u110 Z2381 110),Z5895,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3195,(R Z7004 u44 44),Z3195,Z3195⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4298 u22 22),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1494,Z5168,Z1494,Z1494⟩,⟨(R u113 Z2569 113),Z6195,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3392,Z7187,Z3392,Z3392⟩⟩,⟨⟨Z758,Z4656,Z758,Z758⟩,⟨(R Z1892 u38 38),(R Z5346 u22 22),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2806,(R Z6398 u88 88),Z2806,Z2806⟩,⟨Z3614,(R Z7330 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3848,(R Z7595 u118 118),(R u65 Z127 65)⟩,⟨Z1058,Z4811,Z1058,Z1058⟩,⟨(R u110 Z2173 110),Z5700,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u127 Z3049 127),(R Z6652 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z374 u4 4),(R Z4108 u76 76),(R Z7797 u104 104),(R Z374 u4 4)⟩,⟨(R u90 Z1322 90),(R Z4965 u76 76),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6063,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),Z7057,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4354,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1543 90),(R Z5193 u22 22),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2623 113),Z6230,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3452,Z7217,Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4697,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,(R Z5399 u22 22),Z1977,Z1977⟩,⟨Z2855,(R Z6506 u104 104),Z2855,Z2855⟩,⟨Z3654,Z7376,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3880,(R Z7700 u44 44),(R u1 Z206 1)⟩,⟨(R (R Z1126 u88 88) u118 118),Z4879,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2224,Z5834,Z2224,Z2224⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6703 u118 118),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4164,(R (R Z7846 u44 44) u118 118),(R u65 Z437 65)⟩,⟨Z1356,Z5061,Z1356,Z1356⟩,⟨(R Z2505 u104 104),Z6106,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3264,Z7120,Z3264,Z3264⟩⟩,⟨⟨(R u110 Z704 110),Z4456,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5221,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2669,Z6290,Z2669,Z2669⟩,⟨Z3498,Z7254,Z3498,Z3498⟩⟩,⟨⟨(R u90 Z908 90),Z4728,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2029,(R Z5417 u22 22),Z2029,Z2029⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6544 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3694,(R Z7439 u44 44),Z3694,Z3694⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31101 ok31101)
