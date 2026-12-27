import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s39373 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 7231925398996240449556) (lf 57349)) (node (lf 6509830173) (lf 7600959357463881646096) (lf 6509830173) (lf 6509830173)) (node (lf 110514274869385) (lf 123157382692916) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135037413930598572) (lf 122607492726834) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 900799099506311300) (lf 3178857) (lf 891803992664358950) (lf 900799099506311300)) (node (lf 15906218155) (lf 1008908577555300376) (lf 15906218155) (lf 15906218155)) (node (lf 63228026216531) (lf 9298122893429356281928) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028069) (lf 1062972121162809418) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1224996691971768328) (lf 123156241842200) (lf 8707746009480191049784) (lf 1224996691971768328)) (node (lf 134702322573461) (lf 10469605404) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725987057755) (lf 9298276023513268551766) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419804) (lf 8707628889501600137224) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3959660571) (lf 1597516) (lf 3959660571) (lf 3959660571)) (node (lf 68723570745373) (lf 8043708252224643252268) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852630117) (lf 1098955282677751820) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 7453232280287582666764) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3293511) (lf 990873288056471572) (lf 1204363)) (node (lf 827445) (lf 131951059927056) (lf 827445) (lf 827445)) (node (lf 129206509461643) (lf 119858981978166) (lf 129206509461643) (lf 129206509461643)) (node (lf 1974385) (lf 122608700391484) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 3277173) (lf 1062942977796046890) (lf 13624270987)) (node (lf 96218744414351) (lf 136347495530520) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839151175) (lf 16107044940) (lf 5839151175) (lf 5839151175)) (node (lf 16712130803) (lf 129749620686943) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570207763) (lf 819749701120606252) (lf 990899676335603772) (lf 5570207763)) (node (lf 101717107859607) (lf 8043744272225569259548) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766813) (lf 801715506838388744) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056891) (lf 7748461248061741924360) (lf 1056891) (lf 1056891))) (node (node (lf 33537051025421) (lf 1135024764781297750) (lf 33537051025421) (lf 33537051025421)) (node (lf 1630403) (lf 9298167914032467279916) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 945837291984273428) (lf 16577781959) (lf 16577781959)) (node (lf 3375385) (lf 8707664920497642422284) (lf 3375385) (lf 3375385)))) (node (node (node (lf 565253) (lf 3539279) (lf 8707809040083765051412) (lf 565253)) (node (lf 466953) (lf 963856087935844376) (lf 466953) (lf 466953)) (node (lf 12249124504285601153092) (lf 123157785346106) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1990771) (lf 909834883244310596) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720907) (lf 3383707) (lf 990889780730888242) (lf 86321394720907)) (node (lf 32439284441139) (lf 1135026961187029016) (lf 32439284441139) (lf 32439284441139)) (node (lf 5839069209) (lf 119860592590926) (lf 5839069209) (lf 5839069209)) (node (lf 8121032761) (lf 8117197971152999383048) (lf 8121032761) (lf 8121032761))) (node (node (lf 10182836931263069331474) (lf 1116987276527599660) (lf 7453376426261984362564) (lf 10182836931263069331474)) (node (lf 8120639541) (lf 7379508371979579588652) (lf 8120639541) (lf 8120639541)) (node (lf 1827023) (lf 74773770788872) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 8707745983091911983112) (lf 2056431) (lf 2056431))) (node (node (lf 121506840682637) (lf 963849490866044944) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630687948871) (lf 11677564974) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846266603) (lf 1004411579695415334) (lf 16846266603) (lf 16846266603)) (node (lf 3178789) (lf 7453367388276404027404) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3178845) (lf 828753594928267302) (lf 13355786375)) (node (lf 8633913991695816810658) (lf 819750793317302296) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15101190345) (lf 1135017065582264392) (lf 15101190345) (lf 15101190345)) (node (lf 16846315731) (lf 990900776048754758) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956875) (lf 1080953530431176720) (lf 9003001997752602951730) (lf 9731956875)) (node (lf 3825639475) (lf 9150368772665060474908) (lf 3825639475) (lf 3825639475)) (node (lf 121510733439179) (lf 138552827412566) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 6567788562548890320904) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691175943) (lf 1008906383028650038) (lf 945864780378947654) (lf 3691175943)) (node (lf 138001260109979) (lf 109962706092076) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 76972189777932) (lf 1876163) (lf 1876163)) (node (lf 2105597) (lf 6124985642184786214924) (lf 2105597) (lf 2105597))) (node (node (lf 516111) (lf 7895981161854204739600) (lf 516111) (lf 516111)) (node (lf 7896134315035445444742) (lf 7379517383576880857140) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 110016824881924623630630988) (lf 909820589593149482) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3457327) (lf 1062926485121990668) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 8707664924895688933396) (lf 155655)) (node (lf 10805813393) (lf 9298059812248247402512) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 8265105214304626065460) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 122607895019576) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 3309933) (lf 1098969576328986662) (lf 1138699)) (node (lf 1433647) (lf 963880277192015896) (lf 1433647) (lf 1433647)) (node (lf 12470404365078690807826) (lf 9150593976835685220424) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1135043461982863588) (lf 115455701016658) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731940489) (lf 774708756574732316) (lf 8117477220718175928376) (lf 9731940489)) (node (lf 1098979476296319124) (lf 7896134290838605381660) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725718605853) (lf 9298240000213807661152) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245789) (lf 7231925392399170682888) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537361555) (lf 14631329882) (lf 10537361555) (lf 10537361555)) (node (lf 11658900734476825231388) (lf 119858310889516) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 958565) (lf 1004396185324437524) (lf 958565) (lf 958565)) (node (lf 3293453) (lf 9002758782482003574796) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3244363) (lf 7305793440084505690132) (lf 1597587)) (node (lf 3691307015) (lf 9150548910053085855760) (lf 3691307015) (lf 3691307015)) (node (lf 1053962173196812426) (lf 138550679928886) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323242088) (lf 122609103093820) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 891806191687614506) (lf 7453250302387237781643)) (node (lf 1433773) (lf 1117005965339246616) (lf 1433773) (lf 1433773)) (node (lf 118211661586583) (lf 1008923970718318668) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 1099008059235991647) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 900827139401121836) (lf 108858631045180) (lf 12013707411)) (node (lf 135801968418983) (lf 9150593952646429409308) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232520860) (lf 74773166522376) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007735) (lf 9002839845076273135624) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569877) (lf 1117015863829921888) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953940561512800755778) (lf 7379508373079091216430) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7584161895) (lf 81370840555540) (lf 7584161895) (lf 7584161895)) (node (lf 3375389) (lf 7453313345080875483148) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3277139) (lf 1098959680724336660) (lf 10000375941)) (node (lf 1333122668064718856) (lf 810742494416699416) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 61028197556295) (lf 8265123232001670463546) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 990899676537126980) (lf 7852679219) (lf 7852679219))) (node (node (lf 95118293049477) (lf 89619861536784) (lf 7305793456577180106802) (lf 95118293049477)) (node (lf 102816619602099) (lf 1117024657037197336) (lf 102816619602099) (lf 102816619602099)) (node (lf 8120967193) (lf 8043744299713359953998) (lf 8120967193) (lf 8120967193)) (node (lf 140754200477940) (lf 6124985639985762959368) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 99516339626131) (lf 13087653934) (lf 8117477227315245695044) (lf 99516339626131)) (node (lf 136901614297269) (lf 7896017206044386557996) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101304993) (lf 1098953083654496264) (lf 15101304993) (lf 15101304993)) (node (lf 1958111) (lf 8707754990291166740488) (lf 1958111) (lf 1958111))) (node (node (lf 990879889489084564) (lf 1134986279256260624) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217785703672605851654) (lf 113261375242286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943787) (lf 91266445205542) (lf 16040943787) (lf 16040943787)) (node (lf 3309861) (lf 8707745985290935238668) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 8707691956389057855526) (lf 13355901063)) (node (lf 1417261) (lf 900818886352863256) (lf 1417261) (lf 1417261)) (node (lf 15101190289) (lf 8265069196502723313736) (lf 15101190289) (lf 15101190289)) (node (lf 68727597867123) (lf 122608834904134) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745222795) (lf 94568939094040) (lf 882806686598266936) (lf 11745222795)) (node (lf 3557187605) (lf 7379517370382741323804) (lf 3557187605) (lf 3557187605)) (node (lf 121510733373595) (lf 138553095848026) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 7453232278088559411208) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 102265520750650) (lf 945866979402203210) (lf 12282159239)) (node (lf 137451504287898) (lf 8855337969871575646252) (lf 137451504287898) (lf 137451504287898)) (node (lf 1892515) (lf 891789698409218060) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 666609714691473420) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319063) (lf 9297933711458680799248) (lf 1319063) (lf 1319063)) (node (lf 1646665) (lf 109963242962996) (lf 1646665) (lf 1646665)) (node (lf 110016824868412175078228012) (lf 1062972119015325738) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3227955) (lf 6789149498030877360148) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 7453313349478921994260) (lf 1138821)) (node (lf 15100813457) (lf 1080943082922934288) (lf 15100813457) (lf 15100813457)) (node (lf 58829979639883) (lf 109963377180726) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194319) (lf 1004411580903374904) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033271307) (lf 3408241) (lf 9002812842170206535722) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 1117002666804314136) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605361377491) (lf 13825065036) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513980596) (lf 1098993765584724050) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1187981) (lf 89620667269148) (lf 990893080071340088) (lf 1187981)) (node (lf 31339772796967) (lf 9150512887853136592924) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718491165) (lf 122609640030271) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224653533) (lf 8117369107938839773192) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550627475) (lf 16107724912) (lf 12550627475) (lf 12550627475)) (node (lf 1515681) (lf 138550008840236) (lf 1515681) (lf 1515681)) (node (lf 16443547845) (lf 1004403881905946644) (lf 16443547845) (lf 16443547845)) (node (lf 3440913) (lf 7305676342096147333132) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 8707745989688981749780) (lf 1409359877)) (node (lf 1035923583015338118) (lf 9150593946049359642640) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 9150593966940080570422) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200706664) (lf 14966128700) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 42333143965709) (lf 3219847) (lf 8707854088174666743850) (lf 42333143965709)) (node (lf 1974447) (lf 16107044888) (lf 1974447) (lf 1974447)) (node (lf 999917328870719638) (lf 1080983764853276748) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577650871) (lf 6272523563778688778248) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 11544059948) (lf 115455700910140) (lf 12013756563)) (node (lf 1107986675685277846) (lf 7379481350381815316524) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1826911) (lf 1004411577682149384) (lf 1826911) (lf 1826911)) (node (lf 974959) (lf 945830694041911304) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280076) (lf 702640708586242064) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953940561512599404548) (lf 8264961095818015064110) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584161865) (lf 1099000914557960212) (lf 7584161865) (lf 7584161865)) (node (lf 3490077) (lf 882782497342455820) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3211609) (lf 7231889380094826070054) (lf 1105927)) (node (lf 58827831894059) (lf 94563100622872) (lf 58827831894059) (lf 58827831894059)) (node (lf 100949364644899552838074382) (lf 9298276008120105762874) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8255332403) (lf 122608700686404) (lf 8255332403) (lf 8255332403))) (node (node (lf 774704907479523466) (lf 819744752043212816) (lf 882803390479368242) (lf 774704907479523466)) (node (lf 133603213615283) (lf 7379472334386467536924) (lf 133603213615283) (lf 133603213615283)) (node (lf 1549304248956272664) (lf 9298140911126400680014) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 140754200477880) (lf 7231790284410349322248) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 98966516703378) (lf 1008905283517022260) (lf 8707809066472044118084) (lf 98966516703378)) (node (lf 1531963) (lf 7379517379178834346028) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 747674510333100044) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 9002920909869565952008) (lf 8658067569) (lf 8658067569))) (node (node (lf 270363) (lf 8264843985735028801552) (lf 270363) (lf 270363)) (node (lf 127007486189767) (lf 123156980039726) (lf 127007486189767) (lf 127007486189767)) (node (lf 9224444023324234301610) (lf 1099000915765919782) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162411) (lf 8117477196528920117260) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1677860873) (lf 3473761) (lf 1062940778772791334) (lf 1677860873)) (node (lf 33538124898317) (lf 1008905279020367896) (lf 33538124898317) (lf 33538124898317)) (node (lf 16175079569) (lf 119860189937736) (lf 16175079569) (lf 16175079569)) (node (lf 13724936103172250681444) (lf 1099000917913403462) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892968591) (lf 102265520603160) (lf 101162049568824) (lf 13892968591)) (node (lf 3825639445) (lf 7600959364060951412764) (lf 3825639445) (lf 3825639445)) (node (lf 138003407790235) (lf 136355548954736) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 8707610875103090622472) (lf 2072701) (lf 2072701))) (node (node (lf 1677910037) (lf 1008908582051905594) (lf 1062960569982451786) (lf 1677910037)) (node (lf 33539064504349) (lf 11543347244) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990851) (lf 945832893937762316) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 666609717644263436) (lf 3187075) (lf 3187075))) (node (node (lf 1269903) (lf 98965710602256) (lf 1269903) (lf 1269903)) (node (lf 7047028807) (lf 12080218164) (lf 7047028807) (lf 7047028807)) (node (lf 139104127639725) (lf 122607492366386) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359031) (lf 747678908983590932) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 9002839851673342902292) (lf 1138823)) (node (lf 1466531) (lf 8265069165716397735952) (lf 1466531) (lf 1466531)) (node (lf 99740291233316286277107722) (lf 1008906378532192310) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 101162049855544) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403029131) (lf 3506545) (lf 8707691958588081111082) (lf 10403029131)) (node (lf 16040452267) (lf 117653516156952) (lf 16040452267) (lf 16040452267)) (node (lf 1089988771729391762) (lf 1117005965339246668) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147447) (lf 1062970465587028060) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 1080953531236483100) (lf 1098979471933636664) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 123155772080156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 105181121531399715726917660) (lf 666607518017028104) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1153060609606975708) (lf 828737102253850632) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698373275) (lf 981902377450422358) (lf 14698373275) (lf 14698373275)) (node (lf 581699) (lf 8855419034664868462636) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 891794096455729172) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 8707628891700623392780) (lf 3178773) (lf 3178773)))) (node (node (node (lf 106501) (lf 3359055) (lf 8117477200926966628372) (lf 106501)) (node (lf 319497) (lf 810733698323546136) (lf 319497) (lf 319497)) (node (lf 59929625468997) (lf 109963645616186) (lf 59929625468997) (lf 59929625468997)) (node (lf 17248952557) (lf 134148203995196) (lf 17248952557) (lf 17248952557))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 7231952437086679138354) (lf 81000834017446539126980612)) (node (lf 16174653585) (lf 1080981565829988376) (lf 16174653585) (lf 16174653585)) (node (lf 6510272585) (lf 1135030259721961548) (lf 6510272585) (lf 6510272585)) (node (lf 8121131113) (lf 7231754255613330292744) (lf 8121131113) (lf 8121131113))) (node (node (lf 1220629) (lf 981891932693938220) (lf 1098999263142838332) (lf 1220629)) (node (lf 3825655833) (lf 8264925065921484406828) (lf 3825655833) (lf 3825655833)) (node (lf 778319) (lf 1004418174752014344) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 1098953083654209544) (lf 2105591) (lf 2105591))) (node (node (lf 121506572230805) (lf 837748699420622864) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026930679425286276) (lf 7600959373956556062766) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742795) (lf 1004403883113906214) (lf 7315742795) (lf 7315742795)) (node (lf 3440927) (lf 76972793757708) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3342681) (lf 7453286337776762372134) (lf 4765048839)) (node (lf 129205167038635) (lf 981879282806915096) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714439) (lf 981894675969966152) (lf 16040714439) (lf 16040714439)) (node (lf 16443662547) (lf 909835982755938374) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301739535) (lf 13087408144) (lf 909824988243640370) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 8264916049926136627228) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398278219) (lf 119861129461846) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 666607518621007880) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 837769597188259894) (lf 1098986069003403332) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 837764093791649836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13060808272824844976194) (lf 801717705861644300) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8657969249) (lf 8707854069482969071624) (lf 8657969249) (lf 8657969249))) (node (node (lf 221207) (lf 7379472327789397770256) (lf 221207) (lf 221207)) (node (lf 127008023109831) (lf 8855446057362144362542) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930637) (lf 882798991828877354) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326251) (lf 8707809035685718540300) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760533807327459983364) (lf 3195235) (lf 8117450189224807006246) (lf 79791760533807327459983364)) (node (lf 7315365933) (lf 1116992771199516696) (lf 7315365933) (lf 7315365933)) (node (lf 131956429406352) (lf 138551887888456) (lf 131956429406352) (lf 131956429406352)) (node (lf 13724936103172250566708) (lf 1004423676739420234) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10035172900632860393480) (lf 548888) (lf 7453367412465659838520) (lf 10035172900632860393480)) (node (lf 64325524299797) (lf 8265042150715703230492) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029609626) (lf 8855446079352376918102) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366109) (lf 7231889363602151653384) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3825410069) (lf 13423370312) (lf 1062964968028962898) (lf 3825410069)) (node (lf 68723570860061) (lf 1080958476085723180) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315726437) (lf 76972793782284) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 6567788564747913576460) (lf 3318163) (lf 3318163))) (node (node (lf 1826959) (lf 9150404794865009737744) (lf 1826959) (lf 1826959)) (node (lf 4899512329) (lf 1135006070465986612) (lf 4899512329) (lf 4899512329)) (node (lf 1135039063399416036) (lf 1004411580500721714) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522871) (lf 765693304540315668) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90117) (lf 3178813) (lf 7305712375291212873748) (lf 90117)) (node (lf 2214797329) (lf 109960827043856) (lf 2214797329) (lf 2214797329)) (node (lf 13490512009) (lf 131953475846196) (lf 13490512009) (lf 13490512009)) (node (lf 1135039063399366828) (lf 1062947375842844722) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 109960357789828) (lf 3211625) (lf 909818391173873702) (lf 109960357789828)) (node (lf 130303739125901) (lf 1116994970222805016) (lf 130303739125901) (lf 130303739125901)) (node (lf 50033618214931) (lf 8265123239698251857992) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028021) (lf 1098989367538212938) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956877) (lf 131952334995480) (lf 9002893914660080746552) (lf 9731956877)) (node (lf 134702591025301) (lf 963856087936237596) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332555816989) (lf 8855446081551400173658) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658288700) (lf 9002776794681489833992) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107144219) (lf 123156241842252) (lf 6107144219) (lf 6107144219)) (node (lf 11658617006051033448476) (lf 8265069181109560524844) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 7315693637) (lf 1099000914021089292) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 8117315066942334484492) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3342663) (lf 81370840268820) (lf 1335435)) (node (lf 1315106070263595012) (lf 136349106503696) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1053962173398212802) (lf 123157516910646) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856946281) (lf 108858027065404) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476885643) (lf 3309941) (lf 882798992432857130) (lf 11476885643)) (node (lf 131403384971431) (lf 138546787221528) (lf 131403384971431) (lf 131403384971431)) (node (lf 7986667603) (lf 16643981388) (lf 7986667603) (lf 7986667603)) (node (lf 16712130791) (lf 129757338239080) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 837764099630121004) (lf 107759119401020) (lf 5570453523)) (node (lf 135802102669479) (lf 8265105201110486532124) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218653) (lf 1004400582565707784) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056887) (lf 8117396129536604045320) (lf 1056887) (lf 1056887))) (node (node (lf 33537319477261) (lf 1080983768276009050) (lf 33537319477261) (lf 33537319477261)) (node (lf 1663171) (lf 9150666019036560490540) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1004418175557320724) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 9002812825677532119052) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9463472261) (lf 3162451) (lf 990873288862040084) (lf 9463472261)) (node (lf 860217) (lf 981870486713761816) (lf 860217) (lf 860217)) (node (lf 12249124504285601153036) (lf 131953878499386) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986913395) (lf 1004413780731969604) (lf 7986913395) (lf 7986913395))) (node (node (lf 95118293049483) (lf 3408255) (lf 97863514685490) (lf 95118293049483)) (node (lf 63225878454323) (lf 1080987063388209176) (lf 63225878454323) (lf 63225878454323)) (node (lf 8120885273) (lf 123159127523406) (lf 8120885273) (lf 8120885273)) (node (lf 113643749955258445950943288) (lf 630578721601978376) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182836929063844724740) (lf 1116987273641484332) (lf 891820485338775620) (lf 10182836929063844724740)) (node (lf 66524279119897) (lf 810742496027377708) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843297) (lf 122604674154504) (lf 1843297) (lf 1843297)) (node (lf 2056415) (lf 9002893888271801679880) (lf 2056415) (lf 2056415))) (node (node (lf 121506572181645) (lf 981863889643962384) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834057990151) (lf 1008901980485681198) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726091) (lf 1004413778718703654) (lf 15906726091) (lf 15906726091)) (node (lf 3195173) (lf 7748515293456293724172) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3244381) (lf 7231952430489609371686) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 11677319192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16174932169) (lf 113263120072776) (lf 16174932169) (lf 16174932169)) (node (lf 16846315699) (lf 1004423676470984774) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956871) (lf 1116982327450206224) (lf 1062947375842918450) (lf 9731956871)) (node (lf 4094074931) (lf 98966515908636) (lf 4094074931) (lf 4094074931)) (node (lf 138003542139091) (lf 123159932829786) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 6789149491433807593480) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838921751) (lf 1080963977066709046) (lf 990900776652734534) (lf 5838921751)) (node (lf 138001260044443) (lf 7896107278036934131756) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876131) (lf 122604942229516) (lf 1876131) (lf 1876131)) (node (lf 17249018097) (lf 6272559594774731063308) (lf 17249018097) (lf 17249018097))) (node (node (lf 778255) (lf 8043555114444149587984) (lf 778255) (lf 778255)) (node (lf 8486430125394151096454) (lf 819754093328646196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110016824881924623630630956) (lf 990885382885965866) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3506479) (lf 1098955282677825548) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 9002812830075578630164) (lf 155659)) (node (lf 1319069) (lf 9664299024) (lf 1319069) (lf 1319069)) (node (lf 50033081294923) (lf 102266795671606) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449731119) (lf 882806686598291512) (lf 7449731119) (lf 7449731119))) (node (node (lf 1006739467) (lf 3342701) (lf 9003074048749571244070) (lf 1006739467)) (node (lf 61026049810471) (lf 981894675969933336) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512451469747699730) (lf 9298167929425630068808) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9298276040563618513076) (lf 122609640210514) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9731940489) (lf 810737553593761820) (lf 909828286778523704) (lf 9731940489)) (node (lf 134152566751380) (lf 8043708243428550230044) (lf 134152566751380) (lf 134152566751380)) (node (lf 68725987057741) (lf 9298276029010826690656) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105067180253) (lf 7305712368694143107080) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361547) (lf 15033983072) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 123156845821996) (lf 516155) (lf 516155)) (node (lf 827461) (lf 801722103908155412) (lf 827461) (lf 827461)) (node (lf 3326221) (lf 6789167508031340363788) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3260747) (lf 7453367392674450538516) (lf 7158066364012550996100)) (node (lf 6912663591) (lf 9298122862643030704144) (lf 6912663591) (lf 6912663591)) (node (lf 8634058124478159274122) (lf 8265105215404137693238) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792662171752) (lf 122609640030268) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1155085) (lf 3449251) (lf 909820590197129258) (lf 1155085)) (node (lf 11745468561) (lf 14362001432) (lf 11745468561) (lf 11745468561)) (node (lf 135804116164759) (lf 1080981565829988428) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880247) (lf 1099008066416705644) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 94568939356204) (lf 990902974870536252) (lf 14161191059)) (node (lf 135801968320663) (lf 9298167905236374257692) (lf 135801968320663) (lf 135801968320663)) (node (lf 1135030266232520860) (lf 882780300131205128) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007727) (lf 882780298319200264) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569869) (lf 1135030262339436640) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953832472922519257092) (lf 810743595539005486) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8121032807) (lf 122605479460884) (lf 8121032807) (lf 8121032807)) (node (lf 3391773) (lf 8117396131735627300876) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3293523) (lf 9003074038853966594068) (lf 13221601413)) (node (lf 1400875) (lf 819749693805658136) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 8855446063959214129210) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986896979) (lf 1004423676336767044) (lf 7986896979) (lf 7986896979))) (node (node (lf 6346382602072256233604) (lf 734172510832263184) (lf 7453367409167124955186) (lf 6346382602072256233604)) (node (lf 100617462112403) (lf 1135039055815114776) (lf 100617462112403) (lf 100617462112403)) (node (lf 8120770585) (lf 8265105228598277226574) (lf 8120770585) (lf 8120770585)) (node (lf 1153058410315284664) (lf 6567707497755597504520) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 99516339626117) (lf 819754099167117364) (lf 909834883848290372) (lf 99516339626117)) (node (lf 16711622839) (lf 8043591158634331406380) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564941984) (lf 1099000913752653832) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1153058960071049438) (lf 9002902895471056437256) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 990879889489084556) (lf 7379400270195359711248) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821732469624815622) (lf 9150512897748741242926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846250187) (lf 122606687420454) (lf 16846250187) (lf 16846250187)) (node (lf 3326245) (lf 9002893890470824935436) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 882796790993616934) (lf 13356032135)) (node (lf 4094009387) (lf 98961147199512) (lf 4094009387) (lf 4094009387)) (node (lf 16174932113) (lf 9150512912042392404040) (lf 16174932113) (lf 16174932113)) (node (lf 68727329415221) (lf 1062958370959122502) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13892706443) (lf 107213926793240) (lf 891813885987225656) (lf 13892706443)) (node (lf 7852171315) (lf 100066027552796) (lf 7852171315) (lf 7852171315)) (node (lf 138003407855819) (lf 131956428636256) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 7748380183268449107976) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 12483584058) (lf 8707809069770579001418) (lf 14429642887)) (node (lf 137451504222362) (lf 9150485875051465343020) (lf 137451504222362) (lf 137451504222362)) (node (lf 1990891) (lf 1004411577950584844) (lf 1990891) (lf 1990891)) (node (lf 2105585) (lf 7231790286609372577804) (lf 2105585) (lf 2105585))) (node (node (lf 1319055) (lf 95667175669776) (lf 1319055) (lf 1319055)) (node (lf 4899528773) (lf 8265042163909842763828) (lf 4899528773) (lf 4899528773)) (node (lf 110016824881924623227781164) (lf 1098971775352168490) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3277107) (lf 747678906030800916) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 8117396136133673811988) (lf 1204357)) (node (lf 1843361) (lf 1116971880478769168) (lf 1843361) (lf 1843361)) (node (lf 99740291233317385855918146) (lf 9150485880549023481910) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194287) (lf 909828286174543928) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885902347) (lf 3441009) (lf 828755793951522858) (lf 2885902347)) (node (lf 11142328850567594819598) (lf 1135017065582231576) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605092909203) (lf 963883575726948428) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982748852) (lf 1099000918718709842) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10805715081) (lf 13087506460) (lf 8707854095871248138296) (lf 10805715081)) (node (lf 93694038668630720082395158) (lf 9298086840443081441308) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12839492374438441861196) (lf 14966128703) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 139104664527069) (lf 801715507442368520) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698111123) (lf 16644595832) (lf 14698111123) (lf 14698111123)) (node (lf 2105529) (lf 8265105209906579554348) (lf 2105529) (lf 2105529)) (node (lf 134156258156740) (lf 122605479100436) (lf 134156258156740) (lf 134156258156740)) (node (lf 3457297) (lf 7453250294686092181516) (lf 3457297) (lf 3457297)))) (node (node (node (lf 73733) (lf 3440973) (lf 9002893894868871446548) (lf 73733)) (node (lf 1035927981061849222) (lf 9298167898639304491024) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59929625469003) (lf 9150666024534118629430) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194349) (lf 129749620613180) (lf 16175194349) (lf 16175194349))) (node (node (lf 42334217707533) (lf 3375485) (lf 1062942977796407338) (lf 42334217707533)) (node (lf 16174669969) (lf 16643981336) (lf 16174669969) (lf 16174669969)) (node (lf 1108007568553951382) (lf 1135026961187029068) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9150697582724241866934) (lf 6567671468958578475016) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161240211) (lf 963864889196724268) (lf 1062964968028782652) (lf 14161240211)) (node (lf 1107986675685179542) (lf 783720898263105580) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 794719) (lf 909801897895477256) (lf 794719) (lf 794719)) (node (lf 909407) (lf 990866690986704904) (lf 909407) (lf 909407))) (node (node (lf 85837127663780156267462668) (lf 774698303697911824) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125907571875973) (lf 9150404811357684154414) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121032777) (lf 1004396186532397094) (lf 8121032777) (lf 8121032777)) (node (lf 3522845) (lf 909804095509331980) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3227993) (lf 765703203097755686) (lf 2617319431)) (node (lf 10994736881380318609451) (lf 927836086473162776) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 13893198023) (lf 927851479636213832) (lf 13893198023) (lf 13893198023)) (node (lf 7718199347) (lf 1062957271447494724) (lf 7718199347) (lf 7718199347))) (node (node (lf 774704907278172292) (lf 837759150552727568) (lf 8707746006181656166450) (lf 774704907278172292)) (node (lf 102816619585683) (lf 774704902915325980) (lf 102816619585683) (lf 102816619585683)) (node (lf 1549304248285069336) (lf 8855446074954330406990) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 140754200461496) (lf 7305577260705321746440) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 98966046916740) (lf 1080962877555081268) (lf 990899677141106756) (lf 98966046916740)) (node (lf 33539064487979) (lf 100067101294636) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 1004393985764278284) (lf 876647) (lf 876647)) (node (lf 8658067553) (lf 945830695518486536) (lf 8658067553) (lf 8658067553))) (node (node (lf 270359) (lf 6420241635954756255760) (lf 270359) (lf 270359)) (node (lf 113812943986823) (lf 131953073193006) (lf 113812943986823) (lf 113812943986823)) (node (lf 1941613) (lf 1004400584847409194) (lf 1941613) (lf 1941613)) (node (lf 3244331) (lf 909804097522712588) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40133852274697) (lf 3490145) (lf 7305793449980110340134) (lf 40133852274697)) (node (lf 59927477723179) (lf 12214255640) (lf 59927477723179) (lf 59927477723179)) (node (lf 131956429406408) (lf 123158724870216) (lf 131956429406408) (lf 131956429406408)) (node (lf 13724936103172250681396) (lf 945866978798223434) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 7600842263877932630150) (lf 10939367448) (lf 1062950674377441336) (lf 7600842263877932630150)) (node (lf 7852204085) (lf 109961632350236) (lf 7852204085) (lf 7852204085)) (node (lf 9224371956933029675210) (lf 138554572243056) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 9002758780282980319240) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 2214797333) (lf 1080966176089964602) (lf 1098989367538286666) (lf 2214797333)) (node (lf 68723570860085) (lf 963864884029259820) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990819) (lf 1004418175020449804) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 8707529812508821061644) (lf 3219847) (lf 3219847))) (node (node (lf 1826971) (lf 7896017190651223769104) (lf 1826971) (lf 1826971)) (node (lf 4899528713) (lf 963869282075770932) (lf 4899528713) (lf 4899528713)) (node (lf 139104396091621) (lf 882803389875388466) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424567) (lf 9002758786880050085908) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 882786895388966932) (lf 1204359)) (node (lf 434221) (lf 117657408552976) (lf 434221) (lf 434221)) (node (lf 99740291233317385788735498) (lf 1116992771199696950) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 1062972119954849848) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 3539313) (lf 882798990016872490) (lf 11476770955)) (node (lf 11745419407) (lf 119852807847960) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970752647314) (lf 14362001484) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986896951) (lf 1062972122370768988) (lf 7986896951) (lf 7986896951))) (node (node (lf 1543675923) (lf 1116982328255512604) (lf 9003074058645175894072) (lf 1543675923)) (node (lf 101717107957927) (lf 131951865233436) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492374438441746460) (lf 1004384089891045384) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1153060609606910172) (lf 7231952413996934955016) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8043618171440365453450) (lf 1008923975214694486) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 614467) (lf 9298140892434703007788) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 1004411578487455764) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 801717703512834060) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3408207) (lf 909808495569223700) (lf 4630618117)) (node (lf 860199) (lf 900805692213133336) (lf 860199) (lf 860199)) (node (lf 51132458639373) (lf 7896107285733515526202) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248952557) (lf 134155384815676) (lf 17248952557) (lf 17248952557))) (node (node (lf 81000834017453136398098442) (lf 3506557) (lf 828760194950823986) (lf 81000834017453136398098442)) (node (lf 1974417) (lf 1117010363385823256) (lf 1974417) (lf 1974417)) (node (lf 8120967255) (lf 1117024657037197388) (lf 8120967255) (lf 8120967255)) (node (lf 66528306077753) (lf 7305541231908302716936) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 29139004497941) (lf 1008900885470511148) (lf 129749620686908) (lf 29139004497941)) (node (lf 8120639543) (lf 9150368781461153497132) (lf 8120639543) (lf 8120639543)) (node (lf 1843423) (lf 990866691188293640) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 7305793433487435923464) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230797) (lf 900799095143333904) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026930679425286276) (lf 109962840309806) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742763) (lf 122606687060006) (lf 7315742763) (lf 7315742763)) (node (lf 3473695) (lf 1062926485121630220) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 801732000116785190) (lf 9597689991)) (node (lf 129204227498123) (lf 1008900880973791256) (lf 129204227498123) (lf 129204227498123)) (node (lf 13893165199) (lf 1008916274136842312) (lf 13893165199) (lf 13893165199)) (node (lf 16443662515) (lf 1004413780866187334) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723147) (lf 963859940119330832) (lf 9002920932959310135346) (lf 5301723147)) (node (lf 8929061900174174208146) (lf 9297933718055750565916) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104575551798932480008470554) (lf 123159664394326) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255135803) (lf 8707529810309797806088) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 100066497495094) (lf 9003074065242245660740) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 102266124582956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 1004400582834143244) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 1062924286098735112) (lf 17249050873) (lf 17249050873))) (node (node (lf 221199) (lf 774698305845559312) (lf 221199) (lf 221199)) (node (lf 118211393151111) (lf 9150593962542034059310) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930605) (lf 1004410480452206634) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359023) (lf 990868890815528972) (lf 3359023) (lf 3359023)))) (node (node (node (lf 110510650499207) (lf 3260771) (lf 882796793409601574) (lf 110510650499207)) (node (lf 7315234829) (lf 1135007169977434136) (lf 7315234829) (lf 7315234829)) (node (lf 1080987069697294480) (lf 8043744296414825070664) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 139104933028083) (lf 111057654505546) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1224988445433233416) (lf 1597464) (lf 7748515317645549535288) (lf 1224988445433233416)) (node (lf 7852171285) (lf 8855337961075482624028) (lf 7852171285) (lf 7852171285)) (node (lf 9224371956382669815962) (lf 9150593984532266614870) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366077) (lf 7453250292487068925960) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3825410057) (lf 963880282359513160) (lf 1098993765584797778) (lf 3825410057)) (node (lf 33538661785629) (lf 1116987273641558060) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852597349) (lf 76972794044428) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 6789149493632830849036) (lf 3326211) (lf 3326211))) (node (node (lf 999887088542466190) (lf 102264245534736) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 57729259970569) (lf 113261777895476) (lf 57729259970569) (lf 57729259970569)) (node (lf 9298240007368016167084) (lf 909824987639660594) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3359035) (lf 765693307493105684) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3244349) (lf 7453286327881157722132) (lf 155653)) (node (lf 6509830169) (lf 8043681215233716191248) (lf 6509830169) (lf 6509830169)) (node (lf 13490495625) (lf 136351522422836) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 1062972119552196658) (lf 1957999) (lf 1957999))) (node (node (lf 109960827576454) (lf 3178861) (lf 990883184466690086) (lf 109960827576454)) (node (lf 15906218125) (lf 109956263641112) (lf 15906218125) (lf 15906218125)) (node (lf 63227757748243) (lf 8855419050058031251528) (lf 63227757748243) (lf 63227757748243)) (node (lf 136905641205941) (lf 1099000918181838922) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731956873) (lf 136350381572120) (lf 891813888269008952) (lf 9731956873)) (node (lf 101167217918100) (lf 1008892084881031196) (lf 101167217918100) (lf 101167217918100)) (node (lf 68725718605901) (lf 9298167939321234718810) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672121417788) (lf 6789203534629336137736) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959644179) (lf 13826023502) (lf 3959644179) (lf 3959644179)) (node (lf 11658900734477227950124) (lf 9150512896649229615148) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 893029) (lf 747678908379611156) (lf 893029) (lf 893029)) (node (lf 3178765) (lf 747674510937079820) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3162443) (lf 1062930883168141332) (lf 1597579)) (node (lf 1368103) (lf 138548129792016) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 131953610063926) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 70926084186217) (lf 122608834625596) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624369291) (lf 3342709) (lf 8707746001783609655338) (lf 13624369291)) (node (lf 131403384971407) (lf 13825064984) (lf 131403384971407) (lf 131403384971407)) (node (lf 5839052823) (lf 16912449612) (lf 5839052823) (lf 5839052823)) (node (lf 16712130775) (lf 134148204068959) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 900814494413422636) (lf 1062957271447273532) (lf 10134659219)) (node (lf 135802102669463) (lf 8265123215508996046876) (lf 135802102669463) (lf 135802102669463)) (node (lf 138553499295962) (lf 1004403881100640264) (lf 138553499295962) (lf 138553499295962)) (node (lf 1056879) (lf 828737105206640648) (lf 1056879) (lf 1056879))) (node (node (lf 33537050976269) (lf 1117012565295038554) (lf 33537050976269) (lf 33537050976269)) (node (lf 1728707) (lf 9298276000423524368428) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 990873288258060308) (lf 15503777959) (lf 15503777959)) (node (lf 3473689) (lf 828739301277106188) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10000343173) (lf 3195219) (lf 8707854076080038838292) (lf 10000343173)) (node (lf 860169) (lf 1008892084880637976) (lf 860169) (lf 860169)) (node (lf 12249124504285601103884) (lf 138550948364346) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8255348851) (lf 945863680263340100) (lf 8255348851) (lf 8255348851))) (node (node (lf 86321394720901) (lf 3473791) (lf 1062947375842558002) (lf 86321394720901)) (node (lf 11289920813158069854226) (lf 1117015860944044056) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 8120967241) (lf 131955220676686) (lf 8120967241) (lf 8120967241)) (node (lf 136905775554745) (lf 8707493781512778776584) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10182836931262867980292) (lf 1135001675037114412) (lf 8707755023276515573828) (lf 10182836931262867980292)) (node (lf 8120639513) (lf 7600869300864496861228) (lf 8120639513) (lf 8120639513)) (node (lf 12987084341976450695200) (lf 1062924286098661384) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023663) (lf 7748524298456525225992) (lf 2023663) (lf 2023663))) (node (node (lf 720662262378037388) (lf 1008885487810838544) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821735768226848834) (lf 1080959575597350958) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906726059) (lf 1004418176765280294) (lf 15906726059) (lf 15906726059)) (node (lf 3227941) (lf 8117450174931155845132) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3277149) (lf 8117396146029278461990) (lf 13355835527)) (node (lf 8633913990596238000266) (lf 1116988373152940056) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893181585) (lf 7896134315027861192776) (lf 13893181585) (lf 13893181585)) (node (lf 16309182643) (lf 108858631045183) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745239183) (lf 1134996725959720976) (lf 1098976173398753330) (lf 11745239183)) (node (lf 33538661834773) (lf 7896017197248293535772) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733439131) (lf 131956025983066) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 747672308961034248) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 1116992774085738550) (lf 1062958370959196230) (lf 12282159251)) (node (lf 102816283967642) (lf 8043681230626878980140) (lf 102816283967642) (lf 102816283967642)) (node (lf 1925351) (lf 882782499154460684) (lf 1925351) (lf 1925351)) (node (lf 17249018081) (lf 6567707499954620760076) (lf 17249018081) (lf 17249018081))) (node (node (lf 86441664369572614215221262) (lf 8264916043329066860560) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466154191170060422) (lf 100067638165556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110016382146554406048989228) (lf 1004423674591936554) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3522863) (lf 9003074034455920082956) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 9518817189505810874372) (lf 3178821) (lf 828743699323617300) (lf 9518817189505810874372)) (node (lf 15100813469) (lf 981863889644388368) (lf 15100813469) (lf 15100813469)) (node (lf 58829979623499) (lf 8264979114614571089974) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194347) (lf 882806688410271800) (lf 16175194347) (lf 16175194347))) (node (node (lf 1812045835) (lf 3285391) (lf 7231925411090868355114) (lf 1812045835)) (node (lf 11142112669538808283150) (lf 1008916274136809496) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12470512453668770955282) (lf 9298239987019668127816) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1135043461982863540) (lf 1062964968028889170) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10805715085) (lf 819744752848519196) (lf 8707773031077955321912) (lf 10805715085)) (node (lf 134152768102548) (lf 8265069172313467502620) (lf 134152768102548) (lf 134152768102548)) (node (lf 53332555702301) (lf 9298276037806919712880) (lf 53332555702301) (lf 53332555702301)) (node (lf 141304224719085) (lf 7453286321284087955464) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550643867) (lf 16107462768) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 131952938975276) (lf 516151) (lf 516151)) (node (lf 16443613413) (lf 1004400583371014164) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 765688906493804556) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1089541) (lf 3293515) (lf 8117450179329202356244) (lf 1089541)) (node (lf 819750800901554310) (lf 8265123208911926280208) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132458688581) (lf 8265123229802647207990) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200723052) (lf 120952655151164) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 15944059559947) (lf 3473785) (lf 8707773023381373927466) (lf 15944059559947)) (node (lf 16174669997) (lf 14630469656) (lf 16174669997) (lf 16174669997)) (node (lf 135804116066455) (lf 1117010363385823308) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 5460866824533992112136) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 927836092177694764) (lf 111057654333500) (lf 12013723795)) (node (lf 828762948696850582) (lf 9150666010240467468316) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 138553297944732) (lf 1004410478170505224) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007711) (lf 891787497708158984) (lf 1007711) (lf 1007711))) (node (node (lf 85837127537679366701088780) (lf 1117024659922944112) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 97926681079912863791333380) (lf 98967723868206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642313) (lf 1062930883168428052) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440925) (lf 828739304229896204) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3342675) (lf 6567806593440074252326) (lf 13221666949)) (node (lf 32438747504683) (lf 837764092583575576) (lf 32438747504683) (lf 32438747504683)) (node (lf 12322920488879339945998) (lf 9150593969139103825978) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986896947) (lf 107759119401023) (lf 7986896947) (lf 7986896947))) (node (node (lf 702640716170477700) (lf 774708755769425936) (lf 7748515314347014651954) (lf 702640716170477700)) (node (lf 133602945179827) (lf 1135043453861691416) (lf 133602945179827) (lf 133602945179827)) (node (lf 1549304248956272712) (lf 8265123242996786741326) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 1153058410315284664) (lf 6789068426640514777096) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 810733704834072708) (lf 837768497676632116) (lf 8707773037675025088580) (lf 810733704834072708)) (node (lf 16711622837) (lf 8264952087519248678956) (lf 16711622837) (lf 16711622837)) (node (lf 843877) (lf 666609717040283660) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 909801898499457032) (lf 2105473) (lf 2105473))) (node (node (lf 990878240020267148) (lf 7600761199080276983824) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768159698950) (lf 117659421818926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250155) (lf 1062972118746890278) (lf 16846250155) (lf 16846250155)) (node (lf 3375401) (lf 891789699013197836) (lf 3375401) (lf 3375401)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 990883183661121574) (lf 7305658333200028598407)) (node (lf 3020251149) (lf 12080021528) (lf 3020251149) (lf 3020251149)) (node (lf 16175079625) (lf 9298086864632337252424) (lf 16175079625) (lf 16175079625)) (node (lf 68727597867109) (lf 1062972120894373958) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11745222791) (lf 98966985670680) (lf 945857082320977976) (lf 11745222791)) (node (lf 64324987412501) (lf 102265050841116) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410684874907) (lf 136354475212896) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 8117315064743311228936) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 13087752250) (lf 990902975675990090) (lf 14429905047)) (node (lf 1126002723126591642) (lf 9298059827641410191404) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925315) (lf 909804095509356556) (lf 1925315) (lf 1925315)) (node (lf 2105569) (lf 7453151215494289850380) (lf 2105569) (lf 2105569))) (node (node (lf 1826977) (lf 7379508356586416799760) (lf 1826977) (lf 1826977)) (node (lf 57729259987013) (lf 8855337974269622157364) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104396091627) (lf 1099000916034355242) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309875) (lf 7231871355800711905300) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 828743702276407316) (lf 1335429)) (node (lf 1368227) (lf 113259361976336) (lf 1368227) (lf 1368227)) (node (lf 99739700883462732043010058) (lf 9298059833138968330294) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 1004413779926663224) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 3457393) (lf 7231952432688632627242) (lf 5033517067)) (node (lf 11745452199) (lf 113254932774936) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970954113218) (lf 981897974504865868) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023543) (lf 120953259155548) (lf 2023543) (lf 2023543))) (node (node (lf 1187977) (lf 963859940924637212) (lf 9003002001051137835064) (lf 1187977)) (node (lf 93696104730989123407855654) (lf 117658213859356) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12839366271999406604316) (lf 630578720997998600) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 9445872513900345131228) (lf 8707664918298619166728) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627467) (lf 16912769148) (lf 12550627467) (lf 12550627467)) (node (lf 17181376672) (lf 9150548925446248644652) (lf 17181376672) (lf 17181376672)) (node (lf 1892455) (lf 882786897200971796) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 8117333081340843999244) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 891794097059708948) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 9150666003643397701648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458688525) (lf 9298276005921082507318) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194349) (lf 129757338239036) (lf 16175194349) (lf 16175194349))) (node (node (lf 42334217805837) (lf 3391869) (lf 1098971775352242218) (lf 42334217805837)) (node (lf 1417361) (lf 16912449560) (lf 1417361) (lf 1417361)) (node (lf 1108007568553853078) (lf 1080987063388209228) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2039929) (lf 6789032397843495747592) (lf 2039929) (lf 2039929))) (node (node (lf 14161436819) (lf 963877534184423468) (lf 120953259130940) (lf 14161436819)) (node (lf 1107986125593821334) (lf 7600842279266732589100) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778331) (lf 1004413776705437704) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 74773770502152) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736230924) (lf 810727101253746704) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125357748953282) (lf 102266258800686) (lf 125357748953282) (lf 125357748953282)) (node (lf 108807751488355205487820872) (lf 801731999512805414) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359007) (lf 945832893065166860) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3277145) (lf 801731997163995174) (lf 4764803079)) (node (lf 10994736874783114616842) (lf 11543085080) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 16040714443) (lf 13422395464) (lf 16040714443) (lf 16040714443)) (node (lf 16577896691) (lf 1098986069003329604) (lf 16577896691) (lf 16577896691))) (node (node (lf 774704907479523460) (lf 89619861962768) (lf 9002893911361545863218) (lf 774704907479523460)) (node (lf 6863008549520194945170) (lf 94568469331996) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1549304248956157976) (lf 9150593980134220103758) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 2056315) (lf 7453151213295266594824) (lf 2056315) (lf 2056315))) (node (node (lf 810733704834072708) (lf 1135006073083625524) (lf 8707854102468317904964) (lf 810733704834072708)) (node (lf 33539064422427) (lf 8264961094718503436332) (lf 33539064422427) (lf 33539064422427)) (node (lf 942183) (lf 765688908842614796) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 8707809033486695284744) (lf 8658034801) (lf 8658034801))) (node (node (lf 270351) (lf 6641602564839673528336) (lf 270351) (lf 270351)) (node (lf 127008023060679) (lf 136351119769646) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930667) (lf 93464864194602) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260715) (lf 8707773006888699510796) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4899086345) (lf 3514795) (lf 7453367402570055188518) (lf 4899086345)) (node (lf 59926403964941) (lf 1008906378532012056) (lf 59926403964941) (lf 59926403964941)) (node (lf 123159128375440) (lf 131954818023496) (lf 123159128375440) (lf 123159128375440)) (node (lf 13724918087124272316468) (lf 1004418179181199434) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1187857) (lf 13086851096) (lf 1098979471933276216) (lf 1187857)) (node (lf 4094074901) (lf 7896107269240841109532) (lf 4094074901) (lf 4094074901)) (node (lf 8191345281055680184474) (lf 138555109113976) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084797) (lf 6789167505832317108232) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 31337759285257) (lf 1116994973108994106) (lf 9003074068540780544074) (lf 31337759285257)) (node (lf 33539064438813) (lf 981879282807177260) (lf 33539064438813) (lf 33539064438813)) (node (lf 8929278100447367282850) (lf 990868890211549196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 9002677717688710758412) (lf 3285391) (lf 3285391))) (node (node (lf 1237135) (lf 8264952072126085890064) (lf 1237135) (lf 1237135)) (node (lf 57729259986953) (lf 1008905279020564532) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091565) (lf 1004410480989077554) (lf 139104396091565) (lf 139104396091565)) (node (lf 3473719) (lf 6567806583544469602324) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 891794094777925652) (lf 1335431)) (node (lf 368645) (lf 119856431841296) (lf 368645) (lf 368645)) (node (lf 129207314800843) (lf 8265069186607118663734) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 1099000916973879352) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624254603) (lf 3178869) (lf 990885382684377130) (lf 13624254603)) (node (lf 16040452263) (lf 123151745384472) (lf 16040452263) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 14630469708) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986798647) (lf 1098999263142862940) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 1134996726765027356) (lf 891820483057057852) (lf 1812111379)) (node (lf 101717107957911) (lf 136349911810076) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218715) (lf 747672311309844488) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548161054703836) (lf 7305739390291907379208) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1286173) (lf 1080981569252753494) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 8855446056262632734764) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 909808494965243924) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 7231925394598193938444) (lf 3293461) (lf 3293461)))) (node (node (node (lf 172037) (lf 3457359) (lf 8707773011286746021908) (lf 172037)) (node (lf 7046897703) (lf 85767007469592) (lf 7046897703) (lf 7046897703)) (node (lf 59928551661581) (lf 12482871354) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974509) (lf 891820484734795844) (lf 1974509) (lf 1974509))) (node (node (lf 81000834017453136196747268) (lf 3539325) (lf 9002839868166017318962) (lf 81000834017453136196747268)) (node (lf 131953073684624) (lf 1135024762163740696) (lf 131953073684624) (lf 131953073684624)) (node (lf 6510272537) (lf 1135043453861691468) (lf 6510272537) (lf 6510272537)) (node (lf 8121131065) (lf 7453115184498247565320) (lf 8121131065) (lf 8121131065))) (node (node (lf 83417800140907063963435012) (lf 1008913530458210348) (lf 134148204068924) (lf 83417800140907063963435012)) (node (lf 66524279136281) (lf 6715425585324827770924) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 1004423672310235144) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 7453367386077380771848) (lf 2105567) (lf 2105567))) (node (node (lf 88521223348365) (lf 79169937670160) (lf 88521223348365) (lf 88521223348365)) (node (lf 125357547602052) (lf 9150485876150976970798) (lf 125357547602052) (lf 125357547602052)) (node (lf 7181262891) (lf 882796792805621798) (lf 7181262891) (lf 7181262891)) (node (lf 3490079) (lf 1098955282677465100) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 8707664934791293583398) (lf 10134560903)) (node (lf 102816082649227) (lf 1116987273641295896) (lf 102816082649227) (lf 102816082649227)) (node (lf 16040714383) (lf 1080973869248512072) (lf 16040714383) (lf 16040714383)) (node (lf 16577880275) (lf 945864779774967878) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723143) (lf 981874338628845584) (lf 945853785262669874) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 7379481341585722294300) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 131955757547606) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 9002677715489687502856) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838675991) (lf 13087719478) (lf 909835983359918150) (lf 5838675991)) (node (lf 102816351084699) (lf 900814488574951468) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 828739303625916428) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 1098953083654569992) (lf 17249050865) (lf 17249050865))) (node (node (lf 188431) (lf 7600833256674315042832) (lf 188431) (lf 188431)) (node (lf 127008023044231) (lf 9150666020136072118318) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129722466349) (lf 891806191083634730) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408175) (lf 8707854071681992327180) (lf 3408175) (lf 3408175)))) (node (node (node (lf 79174032212100) (lf 3309923) (lf 8707745999584586399782) (lf 79174032212100)) (node (lf 59927477723149) (lf 900822184887795736) (lf 59927477723149) (lf 59927477723149)) (node (lf 131956429357200) (lf 8265105225299742343240) (lf 131956429357200) (lf 131956429357200)) (node (lf 136905641320629) (lf 122609103339594) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1224996691971784716) (lf 117658683621400) (lf 8117450199120411656248) (lf 1224996691971784716)) (node (lf 101716973740181) (lf 9150485866255372320796) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810525) (lf 9298167937122211463254) (lf 1810525) (lf 1810525)) (node (lf 68727329235005) (lf 8117333079141820743688) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 84626873552489231146975240) (lf 963880284506996808) (lf 1098999263142936668) (lf 84626873552489231146975240)) (node (lf 68723570810925) (lf 1135001672419475500) (lf 68723570810925) (lf 68723570810925)) (node (lf 7047258181) (lf 122604942589964) (lf 7047258181) (lf 7047258181)) (node (lf 3482023) (lf 747674507984289804) (lf 3482023) (lf 3482023))) (node (node (lf 2214830105) (lf 8264979093723850162192) (lf 2214830105) (lf 2214830105)) (node (lf 7047028745) (lf 117659824472116) (lf 7047028745) (lf 7047028745)) (node (lf 1080994218402152620) (lf 1004413779524010034) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3391803) (lf 8707628896098669903892) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90119) (lf 3277117) (lf 801722104512135188) (lf 90119)) (node (lf 6509830161) (lf 8265042144118633463824) (lf 6509830161) (lf 6509830161)) (node (lf 110514207752328) (lf 138550545711156) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584211023) (lf 101161445589048) (lf 7584211023) (lf 7584211023))) (node (node (lf 109960827576452) (lf 3244397) (lf 1062940778773151782) (lf 109960827576452)) (node (lf 129753983303820) (lf 13422362648) (lf 129753983303820) (lf 129753983303820)) (node (lf 12470512453668972421186) (lf 9150566955237920948296) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 139104664461493) (lf 1004423677276291154) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1187983) (lf 138549404860440) (lf 8707755016679445807160) (lf 1187983)) (node (lf 134152768102578) (lf 113260167282716) (lf 134152768102578) (lf 134152768102578)) (node (lf 51133398229021) (lf 9150666047623862812768) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067245805) (lf 801715504489578504) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107389979) (lf 14362894422) (lf 6107389979) (lf 6107389979)) (node (lf 95509714816837451367415836) (lf 117659287601196) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7852564549) (lf 1004393986301149204) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 8707610877302113878028) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3195211) (lf 1098959680723976212) (lf 1335443)) (node (lf 3691372583) (lf 8265105194513416765456) (lf 3691372583) (lf 3691372583)) (node (lf 1053955576127045770) (lf 136351656640566) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380161132323242088) (lf 111057050353724) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624500363) (lf 3252619) (lf 9002893906963499352106) (lf 13624500363)) (node (lf 1071952929991475342) (lf 1008919572671741976) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116164807) (lf 981902372551442508) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130743) (lf 134155384815720) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 900814488306475052) (lf 1098986069003108412) (lf 10403094675)) (node (lf 100617327796375) (lf 8855446047466539712540) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160135155868) (lf 74771019038728) (lf 123160135155868) (lf 123160135155868)) (node (lf 1056863) (lf 8707691939896383438856) (lf 1056863) (lf 1056863))) (node (node (lf 51129237020685) (lf 1080987066810892384) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613893) (lf 6715425586424339398702) (lf 1613893) (lf 1613893)) (node (lf 1108016365720617126) (lf 1004423673115541524) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490073) (lf 7231952416195958210572) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221568645) (lf 3227987) (lf 1062930883168501780) (lf 13221568645)) (node (lf 7046897673) (lf 783720896249823256) (lf 7046897673) (lf 7046897673)) (node (lf 1695823) (lf 8265105217603160948794) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 1004418178778546244) (lf 7852679251) (lf 7852679251))) (node (node (lf 95118293082253) (lf 3539327) (lf 1098976173398392882) (lf 95118293082253)) (node (lf 11289920815357093109778) (lf 1135030259721961496) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 6510157849) (lf 138552290541646) (lf 6510157849) (lf 6510157849)) (node (lf 141303956283577) (lf 9002641686692668473352) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182836931263069331460) (lf 11678277678) (lf 9002902928456405270596) (lf 10182836931263069331460)) (node (lf 12416639157) (lf 98967589650476) (lf 12416639157) (lf 12416639157)) (node (lf 17248821469) (lf 1062972116733624328) (lf 17248821469) (lf 17248821469)) (node (lf 2023647) (lf 891787499989942280) (lf 2023647) (lf 2023647))) (node (node (lf 8117288054694580748428) (lf 1116971880478343184) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98530627489893313900199942) (lf 1116988373153185838) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943819) (lf 1004423674323501094) (lf 16040943819) (lf 16040943819)) (node (lf 3260709) (lf 882782499758440460) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208417415) (lf 3342685) (lf 828753597881057318) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 1135002771930857496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16175079631) (lf 8043708267617806041160) (lf 16175079631) (lf 16175079631)) (node (lf 2007157) (lf 108858631249990) (lf 2007157) (lf 2007157))) (node (node (lf 13892722831) (lf 89620666875928) (lf 9003074055346641010738) (lf 13892722831)) (node (lf 64325524299827) (lf 8264952078723155656732) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139083) (lf 136354072559706) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 7231871349203642138632) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 1135007172595253302) (lf 1098987168515031110) (lf 14429642899)) (node (lf 137451504287914) (lf 8265042159511796252716) (lf 137451504287914) (lf 137451504287914)) (node (lf 1990887) (lf 1004410478438940684) (lf 1990887) (lf 1990887)) (node (lf 2105593) (lf 6789068428839538032652) (lf 2105593) (lf 2105593))) (node (node (lf 1319067) (lf 9150359758868735950864) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 900818886621462580) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110016824881924623630434348) (lf 93465468461098) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3162419) (lf 6567788569145960087572) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 7231952420594004721684) (lf 1106053)) (node (lf 1319057) (lf 1008885487811264528) (lf 1319057) (lf 1319057)) (node (lf 50032947060747) (lf 900819986133090358) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175194343) (lf 1004410481391730744) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885787659) (lf 3375473) (lf 801734199140040746) (lf 2885787659)) (node (lf 11142328850567594852390) (lf 1080973869248479256) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438020456222074355730) (lf 9298276015816687157320) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1117027414004498612) (lf 1062972121699680338) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10805715085) (lf 837759151358033948) (lf 8707809059874974351416) (lf 10805715085)) (node (lf 1499191) (lf 8855364982673246896156) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 122605479125012) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 7748434226463977652232) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698127515) (lf 16107044931) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 136350985551916) (lf 516143) (lf 516143)) (node (lf 15906676933) (lf 828743701672427540) (lf 15906676933) (lf 15906676933)) (node (lf 3408145) (lf 7231889365801174908940) (lf 3408145) (lf 3408145)))) (node (node (node (lf 872488965) (lf 3342667) (lf 882786897804951572) (lf 872488965)) (node (lf 1035927981531652258) (lf 8855446040869469945872) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928551710789) (lf 8855446061760190873654) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200723048) (lf 6980100156) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 24740957921293) (lf 3187075) (lf 990885383489945642) (lf 24740957921293)) (node (lf 1433745) (lf 15033171992) (lf 1433745) (lf 1433745)) (node (lf 1108007568553951430) (lf 1008926169741606988) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781943) (lf 6124949611188743929864) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 927848737165393964) (lf 1062960569982206012) (lf 14161207443)) (node (lf 1107986675685277862) (lf 6641611587432091074604) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138553499295900) (lf 891787499385962504) (lf 138553499295900) (lf 138553499295900)) (node (lf 1007679) (lf 909801896486076424) (lf 1007679) (lf 1007679))) (node (node (lf 85837127663781805736280084) (lf 1135039058432458864) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940559313576148996) (lf 100067235512366) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121098345) (lf 1062972117538930708) (lf 8121098345) (lf 8121098345)) (node (lf 3473693) (lf 8707691942095406694412) (lf 3473693) (lf 3473693)))) (node (node (node (lf 882786900221427845) (lf 3178841) (lf 765703200144965670) (lf 882786900221427845)) (node (lf 32438747488267) (lf 900814488306286616) (lf 32438747488267) (lf 32438747488267)) (node (lf 12322920488879339913230) (lf 9150666026733141884986) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255332435) (lf 107759119622212) (lf 8255332435) (lf 8255332435))) (node (node (lf 774698310208405636) (lf 810737552788455440) (lf 8117450195821876772914) (lf 774698310208405636)) (node (lf 102816485367955) (lf 6641602571436743295004) (lf 102816485367955) (lf 102816485367955)) (node (lf 1549291054145536024) (lf 8855419053356566134862) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 136905708437688) (lf 666607515668217864) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 85771907383428) (lf 963869287243235380) (lf 945863680867319876) (lf 85771907383428)) (node (lf 136351858475188) (lf 9297969755648862617644) (lf 136351858475188) (lf 136351858475188)) (node (lf 876645) (lf 1004384090159480844) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 8707773004689676255240) (lf 8658067577) (lf 8658067577))) (node (node (lf 990879889489035404) (lf 85771570872336) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 118211393167559) (lf 119858445107246) (lf 118211393167559) (lf 118211393167559)) (node (lf 15772246187) (lf 1098969576328912934) (lf 15772246187) (lf 15772246187)) (node (lf 3424553) (lf 8707754992490189996044) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1122313) (lf 3440993) (lf 91266444918822) (lf 1122313)) (node (lf 7315234859) (lf 963869282075574296) (lf 7315234859) (lf 7315234859)) (node (lf 15101141137) (lf 117661166649416) (lf 15101141137) (lf 15101141137)) (node (lf 68727597867061) (lf 1098987168514957382) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706439) (lf 100066497314840) (lf 990893079265771576) (lf 13892706439)) (node (lf 4094107701) (lf 900805692481929244) (lf 4094107701) (lf 4094107701)) (node (lf 138003407855771) (lf 138553498501216) (lf 138003407855771) (lf 138003407855771)) (node (lf 9298289549712696230074) (lf 747672311913824264) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 963870385950048390) (lf 963872585778118714) (lf 8707854105766852788298) (lf 963870385950048390)) (node (lf 33539064504365) (lf 927836086473424940) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925283) (lf 909804096918732812) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 7748299120674179547148) (lf 3162371) (lf 3162371))) (node (node (lf 1269911) (lf 810727102864588816) (lf 1269911) (lf 1269911)) (node (lf 40136939708425) (lf 9298059832039456702516) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057873069) (lf 97860763222066) (lf 132507057873069) (lf 132507057873069)) (node (lf 3326259) (lf 7453232284685629177876) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 8707691946493453205524) (lf 1597573)) (node (lf 1400995) (lf 7896134284241535614992) (lf 1400995) (lf 1400995)) (node (lf 99740291179273090748661770) (lf 12214435894) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 1004418177973239864) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 3482023) (lf 828755796904312874) (lf 9597722763)) (node (lf 11745452175) (lf 622616) (lf 11745452175) (lf 11745452175)) (node (lf 981902380672499858) (lf 1008919572671742028) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147479) (lf 122610311299164) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319057) (lf 1008895937198424092) (lf 1062950674377801784) (lf 1319057)) (node (lf 93696104730989123407855638) (lf 119857237147676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492374438441861148) (lf 1004379691844468744) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153060609606975724) (lf 9002812823478508863496) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698111115) (lf 16913031292) (lf 14698111115) (lf 14698111115)) (node (lf 565315) (lf 8265123224305089069100) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1004410478975811604) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 765688909446594572) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409392645) (lf 3539277) (lf 7748542319452104507412) (lf 1409392645)) (node (lf 466983) (lf 9298275985030361579536) (lf 466983) (lf 466983)) (node (lf 59928551710733) (lf 900822185156345914) (lf 59928551710733) (lf 59928551710733)) (node (lf 1974511) (lf 134148203733052) (lf 1974511) (lf 1974511))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 828760191998033970) (lf 80999653353768227677749252)) (node (lf 1974445) (lf 1008923970718318616) (lf 1974445) (lf 1974445)) (node (lf 9076798001593970114710) (lf 1117015860944044108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658034805) (lf 630578718649188360) (lf 8658034805) (lf 8658034805))) (node (node (lf 7748434236364146507923) (lf 981879287706239020) (lf 1062970465587003452) (lf 7748434236364146507923)) (node (lf 1515577) (lf 95669054717996) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 945830694914506760) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 1062924286098374664) (lf 2105595) (lf 2105595))) (node (node (lf 86322065875085) (lf 819734300642705424) (lf 86322065875085) (lf 86322065875085)) (node (lf 109964384813188) (lf 900815588086579246) (lf 109964384813188) (lf 109964384813188)) (node (lf 1925227) (lf 1004400584578973734) (lf 1925227) (lf 1925227)) (node (lf 3408159) (lf 990868890009960460) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3293529) (lf 7231925408891845099558) (lf 4764852231)) (node (lf 10994736881380184383498) (lf 963864884028997656) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 13893197967) (lf 963880277192048712) (lf 13893197967) (lf 13893197967)) (node (lf 16846332147) (lf 1099000917779185732) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 10939924496) (lf 891810589734125618) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 8043555121041219354652) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1794139) (lf 9150666037728258162766) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 8117233999950018412552) (lf 8389615707) (lf 8389615707))) (node (node (lf 98966516703364) (lf 1135006070465912884) (lf 1062957271447568452) (lf 98966516703364)) (node (lf 67623924949035) (lf 9150404810258172526636) (lf 67623924949035) (lf 67623924949035)) (node (lf 942187) (lf 1004396184787566604) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 990866691792273416) (lf 8658034785) (lf 8658034785))) (node (node (lf 778273) (lf 6715389541134645952528) (lf 778273) (lf 778273)) (node (lf 118210990497927) (lf 138550143057966) (lf 118210990497927) (lf 118210990497927)) (node (lf 68726792478765) (lf 122606955495466) (lf 68726792478765) (lf 68726792478765)) (node (lf 3309867) (lf 945832894541742092) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4899151881) (lf 3162467) (lf 7748515307749944885286) (lf 4899151881)) (node (lf 4094009357) (lf 1080963973643681816) (lf 4094009357) (lf 4094009357)) (node (lf 131955221397648) (lf 136352864600136) (lf 131955221397648) (lf 131955221397648)) (node (lf 13724936101522781798452) (lf 990902975072010314) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10035172900632860393480) (lf 1335320) (lf 7305793459875714990136) (lf 10035172900632860393480)) (node (lf 7852236853) (lf 8043681221830785957916) (lf 7852236853) (lf 7852236853)) (node (lf 9224371956933029675162) (lf 8265123247394833252438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889361469) (lf 765686707470549000) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1677893641) (lf 1135009371618508858) (lf 990907373722501202) (lf 1677893641)) (node (lf 68723570860077) (lf 1008900880974053420) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 1004423672578670604) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 6272640659568023879692) (lf 3293443) (lf 3293443))) (node (node (lf 1826967) (lf 100065222246416) (lf 1826967) (lf 1826967)) (node (lf 7047028805) (lf 1080962874132234292) (lf 7047028805) (lf 7047028805)) (node (lf 139104127590573) (lf 891810589130145842) (lf 139104127590573) (lf 139104127590573)) (node (lf 3506487) (lf 6789167512429386874900) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3260743) (lf 909808493555843092) (lf 1597575)) (node (lf 434181) (lf 123154966773776) (lf 434181) (lf 434181)) (node (lf 120410416439435) (lf 117659958689846) (lf 120410416439435) (lf 120410416439435)) (node (lf 8855513644349823500462) (lf 107758515421244) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476787339) (lf 3195253) (lf 93465468174378) (lf 11476787339)) (node (lf 16040452239) (lf 131948912148504) (lf 16040452239) (lf 16040452239)) (node (lf 1761367) (lf 15033172044) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 1099000919389798492) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 810742501865848876) (lf 909834881834975292) (lf 3422724115)) (node (lf 135802102669491) (lf 138548935098396) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890977949) (lf 1004393985495842824) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609204256988) (lf 7453313342881852227592) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 51129237069845) (lf 1117010366271782998) (lf 51129237069845) (lf 51129237069845)) (node (lf 1614019) (lf 9150593961442522431532) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 1004413777510744084) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 801717706465624076) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630683653) (lf 3490127) (lf 945837292588253204) (lf 4630683653)) (node (lf 7046750217) (lf 10469212184) (lf 7046750217) (lf 7046750217)) (node (lf 59929625468941) (lf 8265069188806141919290) (lf 59929625468941) (lf 59929625468941)) (node (lf 2105585) (lf 1004411581708681284) (lf 2105585) (lf 2105585))) (node (node (lf 81000834017453136398098436) (lf 3359103) (lf 882803388063383602) (lf 81000834017453136398098436)) (node (lf 1466419) (lf 1008926169741606936) (lf 1466419) (lf 1466419)) (node (lf 8120885321) (lf 117661569302606) (lf 8120885321) (lf 8120885321)) (node (lf 8658034793) (lf 7748263089678137262088) (lf 8658034793) (lf 8658034793))) (node (node (lf 10182728842672787832836) (lf 1080958479508570156) (lf 1099008059235991612) (lf 10182728842672787832836)) (node (lf 3825639449) (lf 6862999537914772619308) (lf 3825639449) (lf 3825639449)) (node (lf 1827031) (lf 74773770526728) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 882780300735184904) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682645) (lf 9663873040) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 9298059828740921819182) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 1004410480183771174) (lf 16040960235) (lf 16040960235)) (node (lf 3522847) (lf 7305793435686459179020) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 9002812839971183280166) (lf 11208302727)) (node (lf 6862972516324592599178) (lf 1135001672419213336) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092016033906830) (lf 1117002666804346952) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 1004418178912763974) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 1008895936393117712) (lf 990889781536456754) (lf 5301985295)) (node (lf 1482805) (lf 95667980976156) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357895706) (lf 136353804124246) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 6272640657369000624136) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691175955) (lf 981884785264377910) (lf 8707773038774536716358) (lf 3691175955)) (node (lf 138001260109995) (lf 7600959372857044434988) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 1004403881369075724) (lf 1990885) (lf 1990885)) (node (lf 17249050849) (lf 9003074032256896827400) (lf 17249050849) (lf 17249050849))) (node (node (lf 778263) (lf 94567664025616) (lf 778263) (lf 778263)) (node (lf 8486466157489772093634) (lf 9298276001523035996206) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68726792233005) (lf 1004411579963850794) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440943) (lf 9003001976861882023948) (lf 3440943) (lf 3440943)))) (node (node (node (lf 900799099506311300) (lf 3342691) (lf 9002893904764476096550) (lf 900799099506311300)) (node (lf 11611234445) (lf 12482723864) (lf 11611234445) (lf 11611234445)) (node (lf 1728595) (lf 9150548940839411433544) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 1062960569982378058) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1224996691971784712) (lf 119857706909720) (lf 882806689014251576) (lf 1224996691971784712)) (node (lf 134702591025331) (lf 927827290380402716) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332555817037) (lf 9150666042126304673878) (lf 53332555817037) (lf 53332555817037)) (node (lf 68726792364093) (lf 765686710423339016) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269787) (lf 1335372) (lf 1099008059235991656) (lf 1269787)) (node (lf 68723570810909) (lf 113261241024556) (lf 68723570810909) (lf 68723570810909)) (node (lf 860261) (lf 1062926485121916940) (lf 860261) (lf 860261)) (node (lf 3383707) (lf 7231871351402665394188) (lf 3383707) (lf 3383707))) (node (node (lf 2214830097) (lf 900799095412162576) (lf 2214830097) (lf 2214830097)) (node (lf 13490512069) (lf 119858847760436) (lf 13490512069) (lf 13490512069)) (node (lf 1135039063399415980) (lf 1004418177570586674) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3440955) (lf 801722101559345172) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p39373 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7140c78524a5d71e7445152e98bda17cc2ba52e7832e055a972c05f00d6101a971c06b0b4a0f9a970c2190dc61b7416e40ed81da03a401543af872e0eba96fc6e10a421c6224cc3a509311ece40587b2a5bb1b8c1b343bb808e0eea96dc60f0c1a15d2454c8ab11514b6606381cca5af3cd476181a51db13b5e96b8ed7035206ac7564ed79dae069476052d79d9e3adc0d38f32a5ab017c022807ca5a70a5413052d1872e00fc0a19289075d12663328498a59f062c06181c4893304d424c52cd8746173c2ba4087809209fc04352cb8b76023c2ac825510fe1f6640487d8a5933b9476481a51d5d4b1e095849aa58b4aec95f52c3808a053c960c01b00f94afe02f8232a57b14f429f8494a577168c2cf874aa5730e940958498a56f1b8c1b452b58ec20e52959c3a509314ac60228082a39718bc3edd1cb0fb54abe06b8292a55b1b8c1b552ab831a072a954c5cf014e0992953c52308f94a9604785bb016e4a6494f52a38c36185c2ba52a18942134a1d5c39707554a7e0478256a53b101c22c83e6a53727fc57780af16b93f462658c7c9f8b130c25e84c119113f067e08fd11f8a10bc7ee4fd19f823f442168fc89fab0fec2be83ae9fa310cc7e0cfd51fa210e47e05299a38e1e1294bcef502ee3fda94ac73f0e6e1b428d9c39b0b7a46cc9485155886a10c48aa529380764a3a948c09504ad4a3e2c183b0902b21a440a528d824200f417d91e7251747840a1479d90d21e72944c8170f3f20243cf52878aca159c37752858aba157c377477f8b4a1dfa941c76d04260e52940c7610e3549fe304838f01ae0a4293ec8b5116e224293dc6090bb618b293cc5330eb2151238fc0c701861c7c031802aa4ef16040199228a4eb160437d85e8a4e716142dd808f24260954938d1c70f8149be06a875b0e9549b61d085410a7e0f9a935c177028549a604a82548fcf22bc3f35267a4ce176c2ee8cb8a4cf2ddc2ec8ba0a4cb16242c2915aa4c704d424e4317871a0c5a930c4bd152d497e01a83ac84630854035829d0461497618d877ea4b712f455a5259813a109292bc18f0316109292ac53f0c0600ac0c481faa4a723043ed525190da1eae45b87aaa46f1a6491b524fa39620e206ac6df0dba15d2068c0d100220352926c2150461492e04e84268eff08543bf52498b96109c21180230dca15d2923c1db01f9491637085210e35490e0c184dea4831824317523f8c12089c149523d813a10a291dc5210e3921ce43a8872a4731d9c36e867b0e2d48de1c682270c120a4c0ee8318a46b01248e9802aa4671b6c0c38358a46314f4376874a877301341dc522f8cca04d416c41cf8caa15d4351868e839b07340f381cea45b0bb408f8144a457166c02c83ca8f031f0c4588780a4530bdc13c8222a44f010c912c10b0199488e08880cea443067426b921f8de214b2369c6e30e951b3e36987390d9d487644387c4a43706740a652198df210fc2f452178ee2203290ac6f90ced484e01c827b044548462dc85e4a40b010c902520f85ee09ac111520d8df6179a905c11500f94826085807ca40f032c0db81bd03f5481608580cea4070eb42f492019022221e4538886a3ff0bdc8fec6fb0ced47ee0ce814ea3e7045423b47d1a3e61f428fcc04323d547de358816d066147d608a8080904b20948f9c8af101947c600c8011010147be41288af0f8147b600c801123d7042c03f43bd8ae2157c1de51e9824205128f3c58905f6088a8f2c6b102da12ca8f1c14523c31f1c3cdc88d0f35477e41288af0f09476602583b882af1b8427b415182ae004c0a840878136032a042c087001e02122f5c3a323b1179e2f5854f0bcd47768e9814ca3b716e421985e8a3b3173c0538426a3af1bac1b351d581360a5413151d3824e04940fd51d1895a1aca8c3c5410c3a117a38fc1b7037a030c0fd8125230d1c7638e87370e3d461e10a80cd005606dc0de9186a39f0864180919c904321a441051cd8e6a18bc45f91cb9182223a40cc8af10491dc63b88818a39304a40a951c7915e1f428e2c02102a9470e2c783bca383206c41351bf800621262dd82548eeb1dd442448838b2e0f223b9c773110546f6095814ea37703348dcc021029d1fae3ba87ea90371dcc40d43b7873e0eda8dbc39f077546d61cf83bca367105c3bcc7790fad46c62f48825115e22128d7c7510c5d46b61cf8591077920b609481548ef31de441647e98fd21f4e45387d2a357081429980710a8a46a608091a790e21e4e44b87928c07059c0b5802a8bff180c2ae85fe82cb05a40b2802aa34b1b840c784f6a347177c05984428eff01ac11941e183c2076c36c835b0e0a1fec46088b28efb18243ac853501ae081c2a2886b10e21dfc3be885b0f26225426f80fd086e18b28d0c09f052e099a8cfc2fd02520b62349c0af01ed1a36349855f0d194676094865b05b1466e0f481ef039544268cd90fd086244228cdc435087643e2656caa1196e12f465651998316063c214510da332443421e90f8a33310dc2189100a32f10f488f519583d607c40e5511585ee44528c7d18f1f7610ec89b518f887a10e47db518da31e463417982e1218d463e177918ea3271cdc8c8c18d06d146368c6918f85ee0b8c85e518da16e0bac87a518b8e7a4626031918780ce07ea8c2c04b0779460e0248154a30300cc01e80391d59) (ReplayFast.packedGroup 6 0xeba9c6c5d926b94e2e304923f0fb618b29c4c189031600aa9c3c18f03954e1632c92b8a70716c403a862b24d60402193c1fb064e0a9a9c0c7930f754dfe42e883aa6fb16c403a9310a6f7063495653798b221a3a3bec1870db61df29bbc7390e7e1c6a445c78b11154dd60958152a6e71aa43a5537188164dbe305844ca6db197c3a5536b8c160a429b4c20b25554d9e01d80bca6cb173413353638dd60daa9b0c6e10a3a1c6a9afc76f0f82088a9aec0d70c1249ca9add31901f94d6606b80fca6af1d1415353558a1e4d4e3a98544a6a321c444a879310d6494c06b8609248222fc11f80fea69f13f4940534d8b8a09829a5c591236d4d26126835aa68f01cc07f534580960eda9a1c7a30f214d063e58816a67f494c3c6533d8db6102c26f533b81be113a99cd26b01f94cde2879250a66b1bb427d5251840202bc984925110e2076c3c980fc917b012406647b78f561eda3d9c7b311794c3e0d8930f01f94cce02f924ca663163c1da532f831e13e2992c6d709bd4946100925090b31e7c42c51e78ea24cbc98448b38db2479c304824d111e494c3fd93250521078636c870503c222cc92982908c631d1425a462b8c621c94315532f90da21c445088950e0a4cb6395862ca4a34c2492881b0a65721cc3f15329830206c2993c09d01a54c960ed835aa6474a4c04053218c0e18ba98fc545263b21cc44c531ba4d603fa98cc8390f194c5e08a8084a62b16c492053138c160a4a988c0ff24d618ba987c7930f5d4c363ba8812a5a7228443652c5a612469c07f47bd902a1ef2957c7d90f7d4a9603880af020146a610380b323521512949c05b00ba07ea947c7770f79491e92381b0a4f746a4984527381fa18b4935c797113549a602180cb24bf006403e5249879e12d2921c0d901fd48de09a866505b548b6007801b02a91c7e024871ea40f01249035203872e480a3bec4ff0ef9486610a92c4a42b0cec91b520f84ea4a928ffc03124d5479e3a8927aa3ab160490a51b38b1247fa8aac58124311a4e0ff86929fab10dc8aa48c7887a4a4a462c0351fa9230e04a91b29183085496948bf871e4aba45bc397251d22d613d927291630e5c92f48af8b7a49a2453c5352485220e1cc8882912f00f48f348758b12483a434c3a32491217e01f922c9017085c8ea4291871e0a4220dc39b083515162998544878b0e641e243cb87320f2a18cc38d06310a4e1c78292851b0e3c14644178736105a18ac38d06290c4e1c68312851f0e3c14743ad872e0eb21d4c39707510ec61cb83b089170e7424543c787320f1a1e4c39907910f361cc83cc890f0e74243448f873a123a244c39d0911136e29a84da89bf14d426f444d8a7211323dcc80b0f711fe640587f88fcb202c3f2479790161e5a0f2c87503c91ec643a87b0906b21d441a483f90ea20fa404c87510bd1e5643a87948f4f21d43d3400d901200323e5c8090f951e2e404878a8f0720243c147ef90121fba3bbc8690eed215e43488568f1321a43c4484b90d2212a44ac897112920f644b883c8fc3225c3f048a1916e22d242ec8b710b920c645b88308ffb22dc3fe487b918221ea3bdc8c10ef5216e460885a9073230441c47fb91821fea3f8c8c10fe1223644688a090cb22344324855911a2152403c88d100d218e45388629053229c4144805914e20123c3c8a70f0d2146458885090ef22bc43b476f915e1dba421c8af10851cd6462873490ff231c39a487d91861cd243dc8bf0e69156643d855890f321e42ac487790ee15623dfc87f0ab11ef643e855883cb1ef40f247bb8f7607923dcc7bf03c91ed63dc81e48ef71ed40f2400d8ef600323bbc77700191dbe3b7800ca4531604914530b809a46d21acc38b06b10d6e1c5835a89bb14d426e44518a721142227c539089d10561cd841488330e6c20c44138736104a246c39d09194bc610b92f0a3870e7c8e152e78a7a4b9a1ddc39f0775055e29e8156a57f085495f5185873e4612966c21725994b1e1d292c6a4bb169492e5309840e49e2948c5bd2521495e1d19256a4b30e8c92c52638cca498a91ec3a32479484e2c29212a4670e2c919524b8746492a915c39924550ef602583bc87730e7c1dc51d9873e47628d2c5212349117e2a0845e84bf085c12f4263842e098a130c21704c14c1e1d1918489e714f427943b5873e0ed2215c3a3085510961d1842488470e8c211519f8432467a8cec219233912561d2849484670854119422f842a08ba11ac2150469099610b8264a343085c8d042d584320b5216cc21905b112761d2849c892f0e9424b422d842a08b21f2c3a107c912de29f84b6896b14fc25a44b38a7e12ca16ec21905b90b5e10c82d685b7086416d4267842e099a1f3c3a107cd0f8e1d083e287bf0e841ef43e187420f82213c3a3084d10a61d1842889370e9424d44af8a7e12ba258c53f0961152e29d854a89f714f427d44f78a7a13da27ac53d09e913e629e84f8a3330e8c8cc52e387424b8a95ec3a525794aa610b92a8a3cb14fc8f2522f843248ba982c04d23594c0e02292c102994c06031924c915721bc3d1c8ab0f454bfe3bf84068463169411847b78f6e079297ec03f075d4bee0a292f9a5120eba97bc5670d151f3e45587ce8fe722ac3f952f5831a0712979c3af102a228a978c297013e098a3e6d2530f994bbe05991aaa5db)) (q (ReplayFast.packedGroup 6 0x12847a4550985f6191c90987c72a0f2234a2255058b2e0fd402a83c8aa070be48fe81a511461e748f455018b7609d494f54ff863608caa7dc6e30e2d3b1ea7d82451d8d53f623483e2a9f753ec1228f5ea9f700b412294f7024253e690987c90f3a05140d28f38a9ef0bd479c54f585be0bc416c831b1e5153ce21b8416a9e30c6c16c54ef8bb231d2a33c55f0aba156c01680130022003ca33904720923b647b894ef093e0f942509034a9df53bc1f28c6f07e640d2a77c64708fe4794a7792130f8e22348d99022a9df0b7c17582d9200d519e23f94ef07ca127c8f294f328ce3d6ca78917ea9e73f8c76194f182ee53c2a33c12129e605dca338f5ca9e70484a7894f325174a2c90954f385be0ba416c90e4a9e30484323848b109a1e7c17d8142a9df53bc7e6916522ce3d1c13d8177251953be09084a129de0fcc7ad8f5d1d86519e323827b0916519c44b54ef894211fc62a8c6f150e05dc7ad8f5d1d8610dc13d94ef0f92225aa77c4a1095e12c43a281f529de109c543903b02ee3d32a77c84b1042111c22f83c7078a10a4004855509ae123aa76c43d075953ae39f873929d31a1c38b53fb8d624feaa73c55d0ab6114c1f194e58032109aa71c041044546c604885b9086e46c420b54e184460e1c402c8050f89535e01c80331d711fae09182e3058e535c11147d5807a0d4c08f82570faa471c3f587c1058e154411153d986024f62a6fc02101a5537632c94db89c24b1aa6cc021019d535e3f387c0a9ab044406854d38246194c24654d18e26533e2c68690a99b10bc2dc85e8a997002c16354278b1a509aa64c7e71005531e2ae94c58ad61a22a61c10b28bd530614280cea97f1dbc3cc54bd8b761792a5dc019019d517e021945ea973004c01080cca96f0ec490085e4a96b46cca0c9228a9670ebc986848aa3fb191c8fe54b187ee0eba8f5c04323d552be030807ea95b004c01094ab82220332a54c7f30f21529e2dd9154a94b136420c54a3a43a1792a50c1790285527e1a987e8a3b7222c8ed549d8cb24acaa4dc56b04cd52663e883ac8f6b1fcc3da54978aca17e2a4ac58d0d12524e2b585f8a92304a416e548fa8261f6c45f548d8b86492aa45c58d0e261a22a44c4e10929521e2b5868aa90b003ca41c01b02a5520600d8234a8ff023c05c547d8b9e029c133547b8b7621da9faccad19524fd454c54798b7a105aa3bc013236932b624f8cad0976130c54e54758aca109aa35c57b05da51aaa39c3cb0aaa122aa38c775103d51be26184c9144d28a651489c7097a28c2a36c44701ea188423b546b8c925112a34c4a10789519e42587c8a8cb1ddc3e454638b4a01ac11a54618b8648f2a2fc07f28bb0064066545b81221f243c480bca8b3114c2f554578942337aa2ac57f00820fdc9c78222a8a7165c1e2545189c248f2a27c06107c9513604880bca8971644a24c4050775511e0e381a7163147ae03091eaa88b1ae433a54438b224612a20c6590d1150fe261848aa87b04d433282dca877170c2fc5439910e178aa1bd42901711fa6001800504ae1fa416354358c120a3ca19c7e510fd50c63f087baa85f1a649fc8755277150b604780bca8570d4c2dd929ea8531e1c3e254278cb21c4c34854258d723012a11c09b04bd50861fa859700aa0f2aa0fc6530246122aa0ec223283719d4a0cc88d0f8d505e32c92c6a82b017c11654138c1218b2249c56707c6124c25b536d8cc64db2382c6d90e0950462c891d8a6df17142fc535581be4dba969c5010dae1d4c100935506fe4b4aa07c1990dda13daa06c0e101c600aaa05c765280550260c086d906b1501e3578334a80b1d4c2808544a80708342a554018d3e058c18c47ff8fe61ffa9ffc7fd10f9499e2c583ae9a03132425e8d008597059401582cb066148d6303862c9fa3026c10b9234973b3f449338b9ca7fb142467753f9867a056c34c83189fa3499c68485df19693f162618cda99f733ec5628a8d097e2ada67dcfc51fa233ea9f5cb9f16ce132c52d4adba7d62aca55dcabb27f12b5e56b8b9b0a062b6a56bc5010a1e2b5a990c5af26412aee2638abaa7f705b425b53f9a7f231fc2648a88a7f312ec9fbc4bd15212aee26284b9157545be0c481c4a2933f047ea9149087a45ba9fac4c9195904be099812f03f54fce2ee85d917494fc62028047010522ae455817ca7df072c955818b04c94fb62638c76a7d7131454353e9880a4e829f3c50b0a1a2c7a9f2c18d03f54f8e0c6836aa767058c9d953e1809a054a9efc09b27bb171413153db831a4ada9ecc65b0d1d4f5e0f892f106d5491e0ff875101624e323d8c1ff0f2a1ec492353d5a6aa4f4e8d380fca7a34e0407e53cf8086032a9e6c7b527971e8c0be53c98b1a1a2a0ecc1d906b54f1e1009354a78b1b5c3824801900206ba9e1c04500fd4f0641e8870a77f0b0491953bd82520b529ddc16d09694b4e9698702a7731fe443f41e1849a07829dbc3a5074613d29dac18d03914ece34f8316908302bc93947b98f7221029d8d34302f94ebe98c80fe90031ec440051e78bb6479a9d6c78b102d4eae3b9880ea753012c8e153a7808a4a4c01553a5808a4e8e949807ca743011c1db539f8b420f929cecf37047241c29cdc18f0a3e072a9ccc263272f15742b5868ea6b74d6c22653958dbe09929c9c203272301c407f538fa682) (q (ReplayFast.packedGroup 6 0x54cc8f45553995a14f42a095611afa496473e95631d4610ccaa98e96aac732b4ab093a91af95586521953f1cfa10dc751954f0b1e36aca2481771a85557e02591c32aa555760888474aab712f46764cad8a7e32b464d555989923f12aabc19d02a15556030926caaa71d0c39e853b0a7a1c5c29255438a7e1504aa952ebaa860fac734485f85da14ec29e93a90a4a149c72886f1033a161c33b92eb10bd554e030840107c15546389953caa9f163c985554d88620ec2aa5c3b12682538aa53c275294d552629f853d0a82109421180210ad61272aa3c53d0a82029c2e7842aaa8b196c16d55438a7e15041f483f907c201846a1553d8a7614f42924a43aa7a290c54b95418a7614f42928ea30e861cf406e8e512a7e39f421b8d7d28861c5aa9fc53d0a82109421180110aba46d206ecd17085e39f206dc0db01ba1dba656c73d0a761d1c656553daa4239f429e8541155a2a5c2058aa4995b1b246564a4394863a5c29e953d0a762abaa9ec5011559290e5218ab4aa771be455a55398a7e14f4a93553788760ec2521d53703da07cc7188a6d148654e40e5804905c647247005539948654dc0a84a439c623a5c29d81ed03e614f46d581c9035228f65228a4309fe28f2a9bd52f1d2e1d0c39e81ed03e61c6418181c92a6154d60a19533a5d619daa98c53b0a7a2ab45578503147d54be39e81ed07294dae06f936aaa3b14fc5555289a51204fa6c1c4cf1ad721444074d178a7a150492c95211afa10f47514c47988e35f411d82451aa6345c6b1c05f1aaf01149054c5182561272623cd7d2a3a15f439e87471a9e00fc1d7881710261e7c3e5888d188e360c36486b918a2301417c8d6298a31ae4a9882df0cf205146b18381112d311e6a78d7d188e1ad401f951d0afa0ebc40787730b1a205c3e5879f2a6214fc2a08d6304760bd46a9814529c64b8c0d4826904d635ac6bb8d570b2e1c4c2e285b50c4217ea623cd4f007e54742be83af102e1f2c3cf8c470486357ca979531007e1d0c0f982df05fe05146b183690352538c6bb838106ea1c4c6284c479a9e00fca8e857d075e205c3e5879f2a621d0c29d853f03e61b046af952f05be0bfc0a181451ac60da426484c329c60dd4623552f9ac654bc6a74c0989863022a98c53f0a7a0464090811f1ae6356c332849caa5f1634346868f0e26196432d8d771ae6356c0d4812105ca0512a96c7130a49125e29f853d092d54ae32c92bcaa53071429344978256125aa93c3a524c5549618782c4aa4735ac9718d52aa4314f42a0951f8b86108aa8ec53f0a820fa41fd83ed1a2e35aca8dc06107c154663af85232805545e58f8501162d5456376819906d5544e2a683aea96f160ca5b546f8ec61b42369c75d0da528a6a378a28a88b15eca22543f8f3a212ca1f8142a94b024421a94a4a9eb09ec44b51e384da3c027a8c2eb05f63b2a781c27723c516ae18d82d48ab3011c02685590b563b7277ec48b00120f2a2d5c647008e01342d58ece9df70bdc13b82228b57011c0268589005a0bdc13b82230f8e223433a86b91db115662ac85ab1e05228e37084f28b57191c09083b3008e00b417d85890b563d448f487990f361e7442187c71146123444b867704d209b437886010b8a170c77e84d91df53d462d5804b008e013476b45ab8b120bec09083b30096011c026802d00223d4444b82690b5653d496b91e8aa2317142fe54f58c8e0ecc1da87990f3a210c451848d0cee135c37885ff08da14922d5cf51112e09b413b826905f61624323839d047653d48f487990f3a228c33b86750de216ac30085b710ed53d613492c91dee488614a93dc9ea3162417d864702424882781c0471eba156409083b3076a0fa4016801500260044007839f07fe3d2c2cb84a11e0654443e08f3904ee53d2781cf4b0b2e15fc090839d08fe16dc2b585c51e0609b4a7a87c1238e3d4443b929f1936194c1a893fb05ba3c5aa88cf4b094211fc4218f510916326c32084af0d5a15d2a7ac57f04460ba4178823b1e2e3ca4779831b29ea159c119550f8c7a17f27a8c77110860f142448447081654247a851e385ea06948f18222aa13170c2134f59952e132464f4559808e00b4008800f1eb21562a7bc671243f17642da4f598c8e048417d85891eb23d6c90987c10f921f1c421879d111a12348f491d50cee135c0ce921f1ead3d662c482fb0c8e0484a7b95091eb2543c910c7c10f921f1c421879d111a12348f492210ced543e44b826904da08ec7808ef1052a5436131950b8aca4932a84c2fb0c8e04840d391e90f321e6c42187c7091a225c26b84d904da3d3c78094f98b9e10a2a7bc5892a1115660238f5f008e048401694f729f10ece0258047009a16442c783b30ab153ce2ab841a8baf16e421b8ec10bae51b604884370171519e292818f0a5d3b1e0c784fa8baf51b42f24559a8ce156412285d69d8302442dc94f28baf3b6c76e8ead0c8e175c90987c7111a46cc76745d785ee3b3a2acc55d0aee156c0168011001e3b1c122864702420e7417d950b1d8a175c245848d093e135c1f284291d763af42cb85b909b21564760888d0f3619dc8f486f1033a14b22ebc2fb109a1dd442187cb113a225c33b86750b56175c2ac550b85f6191ca85884d10861e7c3e5889d23d2225c33a85b3016a3152a85d5090c8e0484245849f07ca) (ReplayFast.packedGroup 6 0x355a029c0910736125c74780db05be1aec17e8e05007236ac09187c10ede01440298d571a8d014e29f854100aa014c673ce6d25c6373235dc2df092e3a3c06d81f70e8e386c35d83011c6a0cc4702857f007236ac09186530fd61f043b783530fce01446f482c50622339c6e646bb9c360b7c24b8e8f01b63aac2bd86470d76506c6d5492f83f209ec13b8e3483f339e420881f90072554413b8d2501b6553c2bf8497125e38ec06d857f0436125c71586472a0e204a692d54f1c6107e620881f91cf132b62e2826483f3125c29d853d2a5a07e22d5c243047632b20fcc03901b615fcaa781f91d0a395c0488431125e205c3c580b901ea08ec1228dd125aa352a0fcc03901b615fc0fc954f0b5624bc40b87cb1b560bdc6f845ab81b615fc0fc954f1c86391c71f8df50736048c32982eb1b561f043f38877058e16dc2de83511bb60a04460823b1b7d07e6aa780db0e8607cca9c8129127207e4140836b0afe00e42d587c10f9220544978e431cae391c71f8ddb0736191c2de8876925f24bc06d45ab9b563494121823b05be38742d58dd0925f14ec2a0954d075e24bc1f4811508e934966d5824304760b7c17b82d51c120c6c6dd49398cb60c04a68493588620fdc1d6492f9cea390c69a839d118907e601c80db0afe04a4aa781f9125e0bf411d82451b7e370c68f843101220114aa6814d102e06743c580bc925f036c121823b1b7107e601c857f025254e410c954f015607e429f81f30a7a15049718e970152090c1228e9b1c1e385c70a8e111a4a0e5c21883ed0122011402f83ad0056203449c892f1cc624d274dc2fd0e8607cc18d836b27793a5e39e81ed052a4f7400c822d06360e52745d3ad075939e66c984109b4f14fc2a083e907f60f840308d1a9b2707b40f980ab038a314629d853d0a4d104605581ed03e6364c2088da7038e314272dc53f0a8216642cb8d8725c6366a628cdb101b61cf429d87470d921ae46288ced0a062c726a1c3fd07e2346caa18d9a8823364c6a184111cb639e421a873d0e8e1b246514e799a86364c2088e5b092e14ec29f853d1cf21ae406d4e5b81b63a1474586b91cb53a2e39e87470d91396e06d84971cea3a2c63b83fd07e234d4aa18e5a9d1714fc1ff94571cb539f629f85410b32165c6e192e31cb51ee63dc844c9ce3155c2a98efc9cc7120c1e1876e9c7f14fc2a085990b2e36fc9718e3e9ca3017c18d8ce7852a08b2208cd431b26036c39e87470d9210447218e570d72314426c84971c8d314629e8ce688231d1c6c9873d0d92350c06d84110d723942208c0db082216642cb8e688823036c1fb803b0afa54dc40688191d0a398c3b883970e8e1cf43648e511cfa31442b38e71077e21dc2088dd11d163a4c1228d4a9d27011402f80829d17358c20344118a7614f491584510976130c2088abe9ce3036c29f85411cd239c41ef8403047e352a73ec53b0a7e14f473cce9309b2338c25d8cd89cd314fc2a08dd125c639c2628c53f0a7a3142731c53f0a7a155c32094a518a23a4a728c7430e7a14ec29e8ce719da140438c8cf49c9704a416d4df185d637c26a1cd931a8537f607a862108f1350e01c8e9f092e3a1c32380db0af639e40488dfd2a9e392c218853f0a7a150464d8c9d19220ec424184111a8620326fece9b086e3a7c06d873d0e8e1b2435c8ca29b9714fc2a085990b2e371c9718e629b27364c9828dfd1b9639447254d4390320e6c6a184169ca310c401d80db0afa54ac7438091073614fc29e85411936327464883b10902120c208880d1a871dbc43b80510786350a6e5cdfd086a02ac6e54e3184ee3882700c5c50bf537f60558e791c8610ec6e5c53b03da07cc29e8c9d193e140c0e58b009b2754ac05581ed03e614f46d38d9f038e368c26c8b171b4e06ac6c94dab8afe35f601c82229a8716549368e629a2f0d4c9484d138cb604a418082da995b38a41718dc31c2a37f4521c31b239d20f62c594e2894714f42a0925881bb1dc4421848b0912155420583c481b7037406d8e510b224c148da804b09451d2637b853b0a7e556c66f46f78a7614fcaac44a39afa38c4521853b0a7e07b40f98dab038a0694251451ba88614ec0f681f30a7a4c14a9440db8b16010406d44a3962a12f458c445180b2166c1e440dba5d60ebc65680dd2a563a2c521853b0a7e372c66d84a11cd2036c6d581770806350a06dc7470e7a372c29d853f14863f1467686d10a82330c06e952b1d160e74406853d19c6336c24180db094612844098865060605440ce84510de2146c74b87132a82327a28dc4d90a36345c73e44518a7603742a0853f1cd24b8c661853d19c654ac7458d130e9207e42988cef0dae54f474b84d91cfa551c1538bd10c16114441e87350dee38c26e5c80d14861cf429d853f0e8e14f425e84c919b2337c3688dcb19c214042928e969b97290c25e853f0992337c42180dd2a563a2c3418bfd1d46122c3298e011b9636ac09d8b1501ba14fc0f681f303925544aa08c9a9b9703748ce81291b953a8e06e952b1d16046409081231b5638048ce8dcb82a60c6c0228dcb0472350a656ca430a7614fc42fcc6f097a31ca06ec53b0a7e14f47538cad2aa6394468b858701ba39f4751842d08623a5c6be85270a4a06740e186f11b5600fc17d91e91d160e9493192bd1c02190442f51e98c8e)))) (q (q (ReplayFast.packedGroup 6 0x128c6a981c7034e101468f81771479361e02381f707e21cf43a3934b0d92350c63b4d4f8086011c6b34d4b912e49c44574d438d723742623c22d052a0daa604c4070b5705dc54341f783ee311a0cfc1ff034e067c9e841f78b5638942d581f71b0e350a0fbc1f70ace15fc0298c091a6b00f47814c098a7e14f408c8121093a34d22d5c403181107de0fb8d4b0b56353a3a4c043013648922ccc121294107deaaa8dc100be07dc3a382bf0b320cc41194599aaaa370495f93330b3200f4174857f051237046c38d43052a377c136808f04461f048e387e704aa155c3a44d879b8234c602f87e9808648222cccdc100a60d642ea8d42890316542cc85970902091469895550fd236446a547e98b2a16642cb82451a6255542d58d870fd116aeaaa85aa9b230b8c7124d8d86360b6400d94fe9a9714fc2a08d4a9b0f12042cb82ef1c491d26187831b1bf2047c16244818e92165c2cc84811cd21ae43a3873d0d922aca3a4c7470e7a120436487488b57370402f94fe8903165c2cc84812a5634d2240c53b0a7e16ac2408c010fdb12f45fe448189021fb42cc8597188f091469847ed9b0e165c2cc85550b2a550c6e092bf00be53fc1878df902460b143f6879d0bc24c141ac45e1807a050a2d5c4811b0e165c2cc854d0aaa165418182ff1cb600f409085ab02861e643f382451a62550c6e08df92a4a4afa2d5c03d02ee34c4aa180471b82389402f8f0300fa04246a144819c7e0fdc6c385970b3215342aa85530a7614f46c68dcb1b22014c1ac84811a860c0c2d5804118022ffc62384390b52140440888870bc136462a685550a76048401f92d1075e1d24406881710861e7c245848d028a12f4600868327f9363629d853d1b1a048401f92d1075e1d24406881710861e7c2458145097a067460086830a51363602983591a860c0c6c4c1c302a1361e2cc85971a9f090c3f44d4b9bf24b8c6db4d358a7e15046e292e31cbd34c629f85411a624b8c68f4c478a9a14f42a083ad085e496473e47e98a7e150470892e31b711206623848100a6036c2ca85990b2e39a46a187e91b8249b40308d349a8f125c6e247e981b614fc2a092e319ce165c6fc82eb0a7a518473e85550aa6377c04a8e2506a609ac12b87e9238e1f0443a4d438a7e1504a914d358476091468f4c4786b20bf409480531a6a311c9f08d669a6b0bf40948d1b8092054a687c09b04c5339e2e282831015302629f85412a3529c6024874303e604a4689802b01360daa537c783104512061ac805314de12049828d6694df014c2408c468c9f193c6048a708c9f12ec2648a6e8bab042496a435980a6353c1ac8daf090314ec2a0863d1a69105e2c791d886b3014c6a7841701b60d642408d431b2d0d6632783591b62339c06d8e5b0afe0e6c43c877300a6353c08880db0afe396c29d854108f21ae431085b486b3014c6a780db06b212042ea85911b2d0d6632780db0afe014c6a783590ab615742c88d970082343c6cf842f075a20348e38d1b1b1209fc11d880b1b0d346e13788af048a0a2411d8d1b2666361a687c53d0a820274215464f8b7216ec6cf95471b1117561f4848123b2365a1acc5d500a6353c06d8359230a365a1acc359082f128c6cf435980820e742bf8e5b1a1e14c421783ad101a205c40891c7103221dc3e588870c9e192c3298d8d1a8e362404a826f252222bc20b8419044617949018373030e0d64305862527fd351e121823b048a36446c38e511a3534d6088847899cf14fc29e86470c92368ca938d8c98a314ec2a0955c95a7081c93d47858af251ea35dc271035602f22ead52b1b45120e2ea85b48823480c378953c87874eac1d6405380a6036c2088ad3078636bc2d58483092e3a3a2d5c53f0a8216642cb8ce689071aecaa385ab0afe14f42a084830b6e108a35dc08f2a8e16ac01c853d0a821e143e08dab048a08ec16f8d471b9a011496a80f5016e06748e2842489070e748e38877253e194c32383511c0a344c75543c395a6014caa384110b56036c35d848318a2150429f8e5b1b4608ec6c392e31b3616ec04780390afe14ec1228d1b022a0f0c23a843d080a365a628d54701560a1a241d54900a512066d383ed1b350f0e1ce853f0a7a15045ba8b6f16e6120c1e18481251d1aee56985bb00a6551c20885ab0072036c2bf853b0a7a15042128423002200842ae8d351a96484c122823b05be314498586bb0bca18842d88479075a03d46abc8170f1651fa6a5c5bb0a7615043e487c50f12221ca3f8dfd0bc934d621e930b048a08ec35d4c5191121e2490d942c95a7014caa384110b5602ac6c48de91a6a0a1c6eb95471a962b4c62881ab1bc9352e29d853d087e149c6f24d35833a00e4aa3874303e60dac6eb8d350f92484c91482e31bda344c6e94d358f12551c29e8541084a108c044855d017a4c2c21e8dda925f017c90545ab84f609b46f44411aa42014a0fcc3b1275a02f2029c4110a7a39e429d81f9125e014c2d58437007202442dc80db0af234d437885e911121e2405e819d0a4d34d6a9e84109a4b0454463c0452582054a35dcd2d1ac636fa2d5c03901b6014c35d88c70b56484a463c4971cea1f2440a88c70a36390a463c39d118d1aee06d8e851c52125c73a86470af21bec91482f70f8e223433b405380a6351c12280da80a73a0402280532906) (q (ReplayFast.packedGroup 6 0x47c1634d9b8032098a6cbc0a304c5364e2af855b063653fc6c8c01b05b91c7e10a871e8fd7194c3f547d580724a2a172c2e50fa9361e0ff92a49aef09d49654d738b06480a49ac03b1269359e17c91fc9abf1604a814d5b8c12523a459c37711652a662c18a988b57081c2d54d538076553202bc57d00ad353e01d95369a8f160ca664d4384e650aa69ec4c927d934e606f93709a5b061c99e4d2387024cda68fc38f247d34462c583a8909309d44244c898082535a63fc3792811315e106939a918b0e5c462480b84fe202a141c28327bd14f629e91a489b7162c26d4849811e2122628c58707f20eba623c4e108513026022815296431ac49dd4b038cb60bfc3474aa38d320c5a087c0210026043c0e080cc953310bc1d44a71831e13da537c06907c1124e00d8167092529062ce83e2947b1d1429f816b096a270e03281fa92fb31e42638ab492f725ec87282fb200d25ee17582e92091217e1fd83ef2101203e17e81c88e5f4db416d46f7842a0e842d280d48d7f1afc21c842f22551afe8908433223d1aee2e780a70a4210a22eac6150ae916ae06b93d3261115062ed87510c59113e06c8607089d14c6109876d0a95146e05284e90851136e020954a892f026c13244818eb61b22208c4ff26110d6603889de83ef082c1ca41ed807a0bec8f4405787da4bf2029c0572a56014c0f6851b1d0d07b602981f707e2125c02b84810942164429f81ed03e6146c9828359038e136c20894491a7a05dc52044db86b214fca248d3d02ee2a62208cd77006e02c420894491a79104602a8177079629bc03c405383ee125c02b853b0a7e07b40f9853d09fa014c2509305038e104426d8ca90a0e33da26dc53f0a7a25f2208c53b0a7e14f45818b2109fe2c8a029c4fd092e015ca95841103da07cc6b980530272071c26d805f27e1136e69c81772a6113562808aa2892f510c02b444b8506033a02bc44b00ae0d6424b80530b5615f40fb83f109aa356c6b986530246128402094b289ab112c02b8359092e07dc2d58411077e13542ea840689ab0d640fb83f108223a4c2be8041075e203442182451a72348c269c4a1283d112e02b835903ee014c20883bf239e0c6c22584071a62090c6af444b8e8e1cf436883f108961b046288d5e889714ec29f8c7f27ee32220cfc2ff05b1015e2a0841110be017c03785ab03ee0fc42be803f075e204c42a88170f3e20343b8811509a6128402b84d50d82067c35d952b1bfe047c17492d0833f385c03e80130ded015e20885ab007e07dc1f8857d075e205c3cf85410942067c25284bb00ad067e0a3813f05be046408f86f71bfe196c16c82f10636385a02bc5ab03ee0fc42be803f075e203c3b984810b6a1d642a0885f101a1dc429e8201033e076c02b88830896036426d85031439136e2a286bf10d6216c26d419f840201bc298819f0a8a21ac438885b0f2603fc35f818309ba1cbc3bd46bf8a7a270a0cfc5030a6214f4a958a1d1a22067a269c1f7090214fc29e83cb09a6133c00480570d7e04fc100897b12fb14342818ca692f714fc2a288710f2603fc4e046f78a7e14f432c849c8a83104442f853f0a7a150432c849d002624ba2a0c85f0b5607dc1f8857d007e0ebc407877309021bdc26185b50c4214ec2a0811508f11bde4bd85ab03ee0fc42be803f075e203c3b98173101a1dc424083c50796015c2be83f1090214ec29f853d0dee336466d85b50eb2181c2a2886b107211342058c9a92f7217c2d581f707e215f401f83af1026215429f853d0dee25ec2668cd909fe326a4bdc4fd027210440fb853b03da07cc25e84a11a62511c6b9485f83ee0fc41df853b0a7e101c42f81f7077e101c1f88a868b5707dc1f883bf12fa16ac6048d2c8b5716aca958e468b5725f4090857f007a25ec6a78d670b5610424bec0531ace104469882451a5925ee7818e208e87545c58c46bb85fe1d0c0f9865b06360b6416b801b188d16ae02f92088947026c14a825e882307dc1f884110d7636fc2518d870b56347a251c53f0a7a150402983591aa6125c2518dc51b8612846328c7b0816315a35dc41103ee0fc4240857d00821aec02983591aa6351c1cc853f094225ec4be83af101a1dc44218e71079621dc02886470ca637445388db68d7701042be841103ee0fc429f83af1026223435d8dc5094231ba35dc53f0a7a364a26cc001075d104635d8dbf0afa10446e181f707e214fc29e8d431aa628f46e3842d0752204c4468d911b8a128426c8cd89b2314fc29e83a524c6125ca958db71b220d626a1c6bb1b7e15f40fb84111b8614fc29e8053006e24d42188813111a350c6e28d93874a498ca958db71b2351ac6e84d438942326a51ec6bb1b7e15f40fb83bf080e0fc4240853b0a7a150408584790a4e18840ce81c306b200fc1d78817101e1e7c3b985b51a861bdca95813f0242371235dc6bb1aa628f46e394432abd28f635d8d53009610446e193a91b9a10cc39e8747236a16443648d4319451aee0f681f30156014c09c86bb1b8e071c20281a71a3e05dc51f46bb80a604e46c9441183ee0fc435d95211b9a15e4a9f95471b6654846e685bb0946354c13a8053006e36fc21e84108d77128c6a980531b8e551c6d981f707e228f46df857d007e0ebc25188171aa61e2c21d808f0d7636ea51ec1391b8e14ec0f681f30a7a) (ReplayFast.packedGroup 6 0x11941578e84a8f30254a3c4f7784ee09ac7bb5547802a551aab7c759263e18a2ab6c3530fd53ac61358eb0a5cf4b9ca844eed9dda08ec7ab556b84723e12ab4c20f2569559e2c7926caacb3abc136954c9d5f3abc11d8ec2aac754f411c824504da3e12aa0c59f041e55029c7c83d0b1601049c752d182424b429a0c83d26823442ab0c30d2a0e0c1aaafc30d06360c2a3c0c03300f21e0411150678afe45fa771d0671dc6090c11b8eee9dc73b8c79250678482091411c9066aabb15fc2c2858b22ad54ae135952aaab7167c9264ee384763b8aaaac11f02423c3aaa9c6490ced554602491bca9bf004ca6f554d9dfe08ec76f554b8c8e19daaa4d5491e6a08ec7725549847209148375547804e08640a7830a9c1f1d0439d87171c1e19fc96d55438d061202a98c3df148234f4a9884e51479550614e822f068e4ad2a9fc5b30b6232eaa9ec2450472414aa9cc26f1d6154de13690b2a3c7478c7625533a14a09ac8925531948234f400d849aaa5b0bfc38b547b8cca51ea9fbc03d1da1381670293f6aa57025417255298e821cec38d53c1a7824d52a92c5031939548e5bd84c914a1548613d8fb8a1433eec13690a081a7005401180d2aa3709349b554098b5a18ba9fbca87281231da69ec7450b3a486c9fb4adb95b634f455755179062224298ed31d0c55541e094814eaa070fbc7e654e9863252fc1474cdf99be12f455954e38d061b32a6bca5d098e2daa9b8d371155d065696e8195256d13169f584c9098953461d0839f080d453616e830a9c7f167471f51498a1615127eac5c708aa108a7e0cfc122923f5421f843b229953362ec8704a9930f3c25b54bf8fc21fd2a59c043019952862df85f8a16f403417490b6a91f17dc2ba548391421c0270bce170a8948fe30a83cf247d51ee09a849aa697147438a4e2b85924d2c1b4405980b238aa03fc04300fd01b61ed806c9a7b2b6c69e84cb18e551ae00a802301995176007945c925324a45f25457829207127a4c7410e8a3d22a23c42d08763f4a6e1c18d1b860da267fc15b06252ae667f944715722b0aa23c4c9098633e255cc4bb157150e62189030a857196c16c48c386a6230a071c0e300d9506ea0d83f707fa3caaa0dd12307f23cd2a04c4c318dd381670284c10996337a702ce0515654ffe2e48266a7fb2c8455d53f78b3a0f7a9f6c2110a953a162ad93ec99f73a145594abb957633ea8ced20323394a7694e859d080d4fb62ae861ea7bf14442848caea7a7171c21353bd8132025c0fd53bb801e004407953ad80ca0f8a9d5c5c904c54e6e05181faa6ff06dc069537189762aaa9a5c1ef066134f669e8ceca3fb05b48fe8334a67b01248dc80d2a66f00641f1532f8b920982494c13b15d50b461689190924b24a44928574949b0b045265329844e500297ec2271ddd2cd606b8b349a5b159c2b5861e90bb14e469686db10b94bae5bf8b7108162e22965d4c9070d4af6198832f02d249326cbc3671b2e0da20cac19504c5390e7218b9ea3d347a45c540bf8eaa19bc2ec80bf0d854a962df85faa51706341648368a4f7085410c832e98ff1724687487d8e821cec38b485d90ba21f2400cc7f06f2060440052718db21c02936c5bf0bf9175630c85d49b7344bc6dc9124a4c72e3c52a84cb16c148fe8fe93faa44b01240a7521b896612bc0b583e2a4070e941d084aea3fb08641d286650ae947a67218a5491d723a44758574927b24ec49e8574859b0b3419851c587ce01a419a44bf970e12fc5c751a7898e2e2a8d2ce8f14a9467630184b49f8b063c24d4f9181e607ea73ec4b51cfa12ba7a8c09f04c53d2e696937f1a713d2627d81ef096d1ece3378a6c835f1b5c0c187030f6606ba72dc0b51cb53c0e42f907a9dfb1bd49dc4eab8a424cba568c0b115a13a9e010801b01e53a8e69c8b649d3f0b248fb4e9b82da0cd274bcb1b0276300a749c73b0e8a1b22747cad502762d1a743c34b0d951a7e1c6869f27725002742c13b16393a0667884cb18e939f60b3849a9cf30b2495b4e6d816a14347364e7583de0cd2738c15b154539b61008375265139a628e84f89cc7102c5b24e5f8fe60c6272dc13b0365395e25e8cdc9ca301041d84e47a3a605ba721c4c9171d38fe1e7861e9c770fc48a24e35a21a3ebc7d3842f1f511bce379887a9c633d6c7a684371d8538ae2cd83cc9c5310bc45b4e258332064424d4e2182da0cca70eceb11f220fd47cb4e1ba8721f1270bd1a701f137366e68b949c2b45c47f0843122ad38467088f4907d63d02708c3f907e645120e8c13b02f906d67a88edd05d23c5a0d9c1b303a206d2707c7410e7653a267fcd07159212f467f4e0980ce08ca702c4bf155537fe91b83349bfb011c03f4df980ba12da6f8cca10bb632926f6c5db0bba31826f4cddf19e13796035924c9b8f019c6e34ddf956213246754ddb8cde33ca6ebcf4b1eba0fb47a14dd3866a0d3a56dcd3d15b5374652d84bb14ad373626484c317252e5652e8b9f097a2e52458c42f1161372e90088b69b8f0c8411944c5898a293a6e2c3bf080d22b609482d8817f370445640bb817e000c05d4dc385fa07126e0c8950c4d36fe1a990e285470a8c30f4dbb9f6610bc7d84db988623eea6dbc09b019d36cea5f814496b30dcc5ac4db18086033a6d7c2090389369e22a924a9b4701841f14d9f8c92))) (q (ReplayFast.packedGroup 6 0x17e2adcc2172b7159c65908de51c4159be3538330acdb089c59e566b806e069405e56698b7617a2b33cb01194a143c64f5665813a4812b31c88b2859598609086470919597e2c7943aacbb0ac423b565b80960332b2cc20b0391595e0c7820d0a3e0722b2ac0d727a1594e35284ae8c370d341ca41978c361d2a0c9c19703255836021960caca30284213564f8dca588c27c564d8b221a22b25c58d0bf159261a581f6ac8f16bc3145645866e4a0ab21c347250559060cc963f8dda0da2b1ec6a5249158ee0428d2aac732214a5e56378ac615cc34456358b220ed2b11c3a30b1a588aa77cc7929de31520c9c193005558ce24886a924355726ae48574ac6307d425b533583324cd2372c6e50dd215d2b17d471078d58462c39610ac5b0054013814ea37300448dc562b8bb2394ab14c5390a66330ab13c2951bc9000e29c853500055896a298d2eac07580cb0756238b8615d2b10c03b2bf220941d6561f8c6a1d2a2dec5390a6a02542de841a999b14e429a85370a6633dc1e78cccac3b15942fe55f5abfe57d4b05561b8ec6100635286c8810701842008082ac33006c0a756179d1a39c46d65615a4ee387aa60c27924e9483613e920c882b027402494c0800720743b88829101a105400183acabf314e429a95f8ac1714d4299960aac274c341d75611875e4c34b07c5350a6e191c243560d813a00aab04c5350a6e191cb0488b6ac171be42895609a61a121ab03c771078d581629b853302ee133cafb96039086213ab00c855103d57fe29c85350b72104aafec177099d514e29c853728a557ee42a84ceabf3024420a43ab807e0eac98695f78a6a14dc0908488abeb206443055f3825600aa0c2c055078d024e8e3809304ae06143b755f18b721062af7c6fb0b02178a0a3c0df028d57b633d86810ba957ae353874aa9f3029ca7c54d980d657aa8c4c01329b11ebe00a8023019d1eb68c4823483670bec175900081f3080c09d80b103661eb43d787a30f2605f40ee80f895a302cc56855eb8b4a0f8aaf4c07700ea26d2af3c42d09b5579635684b4abc74db416b541d8b125072af0cf0b07d63c22aefd045206210b481e55dd8cc219743a555db8d521d2c33084b693ff2a1403889fe8caf195c32a874aabb307fc1c080af0361575e91e86eb0b9e0daa420c1ff108157560a4814b01d94c4e06f93128c17182cae9c227117d574635186a10ae9523e2f8948eab9f1d9c1a681f6a5d31d8c97486a10cf61b2aae6c6e10dba1cfc24086811cfa0f5406a441f883e117a38ac75b0e291f6e2d7875501ae49043ed8d1eab97100ca5755c9804610a2ae3c67b0901571635284b4ab87182406b937cab7f15942b595beab83156c2af921b1cfa56fe24d801b07c556f62d0874aab77163c8db55b9842a0a9aadbd2a9054d4d5e9ab8334ab6b182431687db052550263aa9408828f182c9aa8147052550ce29c838f0c1650cc14951e1a3c204f2a62c58d298a17eaad9c659092956c62ad85650bf556be0f881c8ab5b01341db55ab8b96108aad4c5c10bf537fe0b68b2123ca37946ff4147907e1f8a029c05301b505060a380050281559e14095108c4f102c30387510bb2141436b86271132202441f84df2ab3076c2265551896e180c0f781f501515346a338daf0a5d50fe2d8862a83db16240f649358afa24d26b3c5811acd357e01b8d5e8547172415154358c66559a738c1c32aa139a63708e68859b1aac166433d867a39c299dc60b2675124e354849298a300d462842d18dce0b42755c6e11d5538863588e209bcb16946f24da78b8e369a3dcc5390f714e2e090943ea53b0e3ca1a4df9871e4e2a6e8d4d1253937360308df8948311645204b95972a37346e84d579aae0eb2832d0650476444266fd37119be33b29b8d55926e14286ad190a0a34f29548d38b60ab4f29545c584bd170d24f62ba88eb127a12f449955a384f2568aad2c5c7084554dea9b8fe0ab4709ec1378f8ca3fb47f48f255a1a7da11ca594c3751651567e1e78b209caf395c675559d9f7209b484f51c3808e470a1ddc58f0775566e02f955aab33218c40855978a0e14346714211822a0842acad58d034a3fb2ac9c27704d63ddc11d8f969f1f09ac13b8f8eab2341ac11d9122ab1f456411d907e9fdb3fb411d902e9f133e2411d8fe2ab1b3dfc11d8fc6ab1341e411d9152ab07161c01f92f30cf1084631b8210a5af3b5c122954925ae55ac0d282391fe13bb6776824504724212964c0772591167e2cf822e9caf395c5584c2b82b6057461552af8b7a4abc4574211856a084298fc759263e18b2abfc68315b554b616492dc8547167c1514211ab1208443a0873b2b1a54b2aa0ca5509822e1aa96d57f0422560c08882af2a5a55049319563aac654e2ac6c6830e2d562e13b8f98ab07560cac4d5411dc556167d7826d2131560e10895832afe56143a295432b0f11bc8f45585822254e4aa09562ab070a64a96c7410e761724997952d032955fe10895412ae154e613d9538aae355c484382391eb555c6122823b1de13876a0d827704d63872108c7452afe1cec9f6926d0abe1474ab884690422156ca988e7d2a863812abfc7452a8655faac0c59d08b2187aabfd57115b555f6742926caaf73aec1f68ec2aaf30fec1f79166aaef16cc2d88cf0aaeb1f2c11155738b6616c45645571a4da) (q (ReplayFast.packedGroup 6 0x2fc51f840d15662a5c286925106f65a2c536440d952e077c4df874d15621c1452a80bf147e1fd455785dd0a1a16bc20647f58e9a2ac40ef89bf0e0a295405f8a3f015e07fc54b85dd270616bc543862b11321e5407e80d908c22a923a6c1df137e02fc51f870514aa02bc3a680d1137e11b4543808500ea16cc761474d83be26fc05f8a3f0e0a295405781ff155e1d34438879326b21ece1588a628e9b1d5cb4985448e531d84125824d14fe1b8c3698367063e0e52382c6eb0eaa16bc0ef89bf017e28fc0ff82a914c6035c54b80b126724902375c2b71561186e0588a9688231b8c94041df8dd60abc2088ab303be092c05f8a3f14c6093453f82bb2a2a2ac455687550c121ca430d8ab5088a0e042ed93c5117216bc6e0461b85762ac4304841115661d540ef824b041e1d84a9686e325ba4ad453982bf05fe0cdc11386990e2e16bc18a85d31b821fd2208c20f0ece186c2088a6c8cdb1d44a6641e18ece083c1ca41df8dd60abc53182bb156218243828ab50ea211140ef820f017e28fc1c085db03c229fc336839525061d9c559821b14da3a7c9b84705856a29540ef820f256a19b61a3872883bf077c15d8ab083bf19b455a82b514aa1d8410781df0d87186c39441df956619b455a875514e61a643b082af14c6182411385af067653a414781df0fbe494c94e88a9111e1b5436186290cce174c38b466d8cda1bae15a8a54888b02fc2228a3e8cdb0aec55885db0ea229cc10782af14c6089c304828f24a6223c314821b0b5e29b455986698ece186a222c511152d08ae2ad85670d210766117822d0aca366a05fc0bf1566573c3a641638ece07da05fc163156a076452a822b14fe0ddc05f82af137e0ac4558844525062abc8f3850b152d111605f82b1156216bc0ec8a5502c62ad42ed822b14fe0ddc3a7820b072618ac44888a10e0a13f42a58a970a162aba115c0bf03b229540b18ab50e9a08ac0fb876b1562176c39b928b14e6464c15f93e3041654bc14b93e5067616bc0ac862b15461fe444d422b84560ac405f440da63a4c22115c74d03b2295455885af02c62ad42ed834714e61a6419b874f041602fc15789bf0c56224c44c87f3115221cc37586c304562a5c2ff840d155e142c984440d937e076452a80b302c62ad4334866d156216bc2ed862b113220d447c853109fa147c8d18445155a10343138877154a20342308c51010a3d6a3a6c1d914aa1ca610d8a6c83b30aa405fca9714c6058c55a820b03b2295415a82b7137e2ac406b87510c1217646fc94131ab629cc448822511420d6c55985af0e9a0cdc1c9834714da1ecc05f87290e0213f4285854b155d1d369418e2126e10d6e3b3964883b3058c55a85df14c6082c0ec9283072a2abc3a687670ed6142c5598ab10c1216bcab781d526e237e4b388a7283b3058c55a85df04d2298c1058337043629b41a395cf14e62acc11386990e9e076453f818d06b61bac3fa87e12626347c1468aa51562092ca8a8365101e119c29246eba8025474375435b8d32089c0ee80d7063226fc3fa82bb112a2ac4304964683b30ddc36c824d03b2076c0ee835b0ffe0c62141c63d0bfd058e0b18a6d050626fc208c2b50ff90a0e0b18a6d05060adc3fe428384161d8407a8415155a4ad455888f714c610443048a7306960a0c5598aa50eaa16bc54b862f249e34e247bc16314da0aa43fec21b14a910560c78eab0a4249140e48415039510461058ab101ea1d8453182bd044e035c3048293152e1f8c4398411155a063c2909245050a072a208cab108221ff2141d519155e082c95a834b156612ec55586b102da492456d416384164ad419b8761068e573c5398ab30d32058c15482af056229544df8ab10b5e0a0c3fed519155d0a0e3aa8a970bba18ac4498899115221cc36184110cce4b7c5564163ab9e2acc10592b5068e29cc5318163056a0adc4df87db1561058e47b8a630ec2082c95a828314fe2954126834714e6089cae78ab30d320cdc3fe89bf05762ac43aa85af0c1253a4147815902c6494c555888f0a7e18a43ee95a28ffb298c1418a7f14aa09341138699066e03d406b82bd051a1f7c3f187f310e61e54a00831506322aac15f815903a614fc3ee87fd09fa148c55787570a891ff68ca87fc91ef298c3b0820b256a0a0c53f8a55049a0d1c53982272b9e2acc34c8337015604444df80d7051a1f7c3f187f30f2a0c640e980fc8ffb26fc29f8a5503f61ff405580fc8ffb063c0c5818911ee23ecad187fd0616052c0dc802b0e3a1c642e085f30e7e1b7406a842909360f74aa847fd860607343898a9701663e623eec25f013e4e6a141c6e326f64f6c6e182ff05061c5a375c18d062a0c6415f815906d20d949f286eb25e107661bb824d0db20a343ef87dd0fe61ff40ec8318ad271324b48c50d152d5a3e11380d70c1222fc99fd33f01fd5a361a38e20ad170d3434186cead130d2c35386d0a7630cfc038820302764ec46c34b59867e0d1460248f586fa2d62479c8f511e600aab43c5af04915a163a2959b06655a0e2e184289c8f391c0fd56818ade158c300567f84d63e62b3ed637060d59eea3d9417060d06ce0d990d505d240caa14c58b0afe43fa05bc039044650a405b56798bba177c67953f3a7e62e8c2ef8d0cacef2a5cb3acc9b0986328ab39c56f0ac617e22b6c56d0ac2) (ReplayFast.packedGroup 6 0x135c242905726660a2442487d71042212c1e5800909111c1621b843d00f2432c3828425048f004421e8079048e3c3c7848df5200a4a4c905470580f210f421b90cb0b9e42347878f09005e100c864849d219a1284868859707d2174c0558704a00b01e421e802f07d23c3c78490d10806432424e90cd0942165c21f90cf086e432c2e980ab09d20294a7c8425211a1c16223846308ca40141e2449d887a01e41238df5087e433c21b90cb09c21e0c097849d0e0a146a24ec079087a10dc865843f219e37d412384e1005e3c3c7849293093a10a4211801108ca01f224ec43d00f2091c7878f091bea10dc865843f219e13843c181fb025e3f54a7c802f0806174c05585650ad6172c24e8b2109564afc3a582a7022a18fc77d518b8b9e029c14a851b1d3e29fa86ec23920ad401641187d910920a2477dc2870579091e21e8079048e121482b806b00be101c0174485887a01e4242424780f210f41238ad1a0ae121611d90d0848f121403c843d048e3c240178403219243442cb85790732045c21f90cf0a920fa421b90cb05120a54785908d0fae35dc410864115a2111c6e2c2b108f12b462cb83c5093e1284a4490cc890b2b441164247847201e421e84372196045c21f90cf0a92091c23c845321920154223802f07d2415c242822d04663c2c2ca87d710420f22242c079087a045c21f90cf0a92091c23c9057090a2b460f4924d0b460e44198448580f210f421b90cb08a643242238f0b0fae2084a8290d0848f01bc017843d00f237d421f90cf086e432c31b84630c7e434412390c9047e415c97192ff0d6247943a584e12b55091e03c802f00de3712017c43d00f23bec2428247022e47c4017477795a22762123c079087a3bec1238485848a3c22123c079087a10dc865802f014a37d40088115264500be77d8079087a00bc82b9317047e3c22017c079087a10dc8658dc12192089421f90cf1d3e3bec6fa84850aca4aec28d84270a8e18fc22b847d022e04540fd918b1e1200bc3eb8f0b045a091c19090b8890b3bec03c843d086e432c6e090c9044a40143eb91c70f8200bc784805f022a0204022921320020bd485f402f9042165c1cc8579087e10f403c90cf086e432c01780552a0a508422381470bd6109484684e1011e35dc86684850eed401621e80791e164ccc7848f0f848a3bea785c079087a0a2414a884921193bee21e807921a13a7e2e584e70851370622994d894ff0da4a3e48b9abba126a440d5fb103d21e61f983c88f07028422b8424891b139cad540ad89d206e4293407980f256b4246900700f210dc21f8245117101e621b840500f243641228f0c80f310142468079200e09147654079880a10fc03c8a7f1e2101e698283e90f064c2c2bb855d0abe536c05690dd00f2439401c80550942191c43c87c1081a430a43cc77110860f1c243844709ae108a056c40507d21e0c6e080ad0907091478b40ad8942165c1cc86b90c8e02b400483cb103e1dc440d888d110221e424186709b8309147874783891a10dc6e08783080a0ffc1228f0a9b83370455195ad20053706ad690049547539c22991b7001e0044a3a83e28f070ffc86b40ad8c8e165c2c084a10d72122c42288430ee62274a7b4079880a3c4a006c17702420e7401b805507e6128455185550796208c3cf8783001a04fc0568078954705dc090803700aa12842458aa31099366e22983e29a871e043e480b10f3a0502539c2fb0fa91236246801314e646d42c8811902ee04e4122897b0fa912362468a73048a437409085851a6a430a559c5910d212a8e3cf8783027e02c403c448d95661234539843715452ace539843f14fd2a8e47b824521b129fe12290de891b157c8da8011076a15ac3208a73086e10fc53f83e907fe437c86c90d7188e109c214805521ba111c26b8121094258bc2464a7f848a29ce09c8437087e22e41f493e907fe3c4c785859714e646b4009843f1e22161421b8f0d11f23c3c0908d351e0d29ce2c281b51e2e484c35c87c70f8622343b9921f0cf123e632c88f789c2126a45cc3b527420edc2ae8f111e1a00441d98c471e1d22a617582f705f63ffa44dc89b05d20bd4863489ba04e0b8c80547b582b61ed419e483583fe02c49ae480f8c12472c93f47fd83020de40d847f98aba15ac34847f5a88607123d9c55f26151d3604881ab086a02f2394cd4305c6471c3e092128e0b15ac24d46eb8a7e4dca361d36d05b9186e2af85f8889f0a6c9264445895a0f9a206c5891df5075602295f282030a54a85880a81f703ec0ea810083bf03649d7844e817f111455887b30d86077c4df861b14aa02fc51f80af0dd62abc2068ab30ece07fc06b93590f1a1e4c92988710a8a1c941499689044e29ca361c6eb0d862aba375c1df137e111455882b114c6035c109846d150e14ec05f8a3f00ea021430d8a55015e1a4c3c6925301a22a5c233863d0c6e2a94762860b26d6177c53987291569186e37584458e0a2abc2228a55081a2acc05f8a3f03be26fc0ff82a914c64a0c06b834b14e6347c3f187950c3603f2382c1df137e02fc51f81ff088a295436192790eb20aa49a88a628d8702fcb488a3e888b077c4df80bf147e02bc0ff86c3156a0e043a885db1a462abc9c18a87088a1ec42308899246a2a92361c40d15661d9c3828aaf04261b0a382c1df137e))))) (q (q (q (ReplayFast.packedGroup 6 0x24dc30380d908164d6a492c8cd119602d442fc5dd10bd235e2b180150a3a46d47e0485f842e217a159c2170566238449f89af0166177c42f42b3924a0acc46b82170166217e7cc826b1f750ace49294ab0ae6158c2b78569119a24b44a280d90ea248d444c8795272623aa072c56f2956008c21382b301ca0aacadc811110bd24962ee85d91289217e2b785630bfa007400a846f022a29048db85730ac615bc10a8569042e55c4ab1893f124a16c4718823910bd52ae078861d2b71522610a94891efa08ec7dc5489842a085c1369487a09e08ec84f54838ac615bca8742b98bea0a1c15c946aa18344e417590c0a83b1b8438c53358ae6158c34853258432085cb4f436d803a085400a82b506d94a2677f83531e25480ea85962ca3c7080c038817ca2eb007410a801506db01f4aa4419983320db28afc219042e4b7230bc617054d45461a58e20a28b0d1c0fb480183fa143c0bc8800a25f1cfc39c955106d141ce1b483651f6717346874f038386396e04e88bc9c7718cc31c86569c2f1a8c2d34d6d807e048494483ae98e331c461c8c7918de01e4608499783d656ba461c26b11851bb6175941c86db086410b86ed06d9264e100850d0162385a4c8c9911e560fd4891499187de0fb479a498b8b0e0eba42fcf0310be0fd483949898ec61b224c3cf1d07da3c924c2c1e907292606a9c91e292f31d0438c496da2123eaa4aec73f0e3125268a98fc7086a452a42ec38b0eaa2172489cfb1085a3eca35fc6bf225e44942169136906b1d5441a48fb8c12473242ec60710b923ce223847891b307d422f47b990861ede44e954a8b570dec72d456d85920c122b0c76b03ed0e8e41f88090816556499243a183ce0daa1cfc36506ce079c39b8394804b520c436401f8dc61c6200bc0170a6223ca00bc8f3003e11c41d18025002e0adc067401f8746009400b94ab003e54642b68561130e16ac1d08991132e25e42ec839f0f6e0fac8b245ab8ac2261c1d18025002e11bc066819d22be23ea00fc561130e16ac0ce915f003d1586a7b85ab11e65464a4489930ac226022d5c3a3004a005ca5543a38b560e8a2b8c0e708bd0e962d791cc8747262c2b883a329ee261a1d1c3a107460e944c388fb1326480c258895d290e132c39f874503de07d41c6897908de13ec236845f11b226244c889851302080c4a494cb081615843dc81831225228e93f824b050d0e7e1cf83a1074a454425091448f6f0e7c1d083f71c7515c62b8846d0f6d15c62b887b791f613044bc457188de118447d815d0a6e13f41d183a5130226448af88d9130a07fc05880d90c0e15c44c49335114625b44cb838b03021edca7d45718306102c6b687b88ac315b41d092030e8a0e8c1d284b103ea117c0f7873f09f653dc2b88561131226144c889970d12102c31385d90d7245d2489d51912255226a7b846d12f2264c26588faa76f080c8b5c0712d1d457e1d083a3074a13044898979276e54644c4846d130211844cb89910ada26142ec840b22d612848af48f3931616aea4488fa805302c42d5401f8052007c012801711e525761d083a527f625720f9c1f30e955a86181814c865f1a9c197569f831a0d92b1cc8af085e471cb1c569d8a6e14d4247569b8c7a17e2b4cc5b9085e1792458c58311615a5e90b83aea9c71d6ca7156958a5e3f02b49c73f0e2d5a4605980faad1313fc7a5564981ae081c07e483b9a72102c41d88310885591e31e8286ac5f182498f48a38a3a228a44dc8a911355476a8e81c4a6231d5406c86070b5e4c42afdc323046557ce103931eaad70914ab5556f8ba618b2aa8c1e7072954be3f993f8aa5b55c4a91ceed0dfe5522a8ec18d05b9542e10592b4aa131e5407f5505869a4a0a758ceb11d6d228e1d183a5114553ee05887fca9ef1a9490153b78a3e4edaa73c0b115a553360f781e9039142c6135827921614ede0c793b6a9970e841d186050c0e117c4c2494987420e8c06b80d91291522626484bd2912264c3528986a90f0e841d2815b02ba521aa44c4bd2406261a8c3c0f1230d521e4ae93fb130d25264c29187129151e62ec931ea80316342fe53b3a04a0bec89f53af85ee226a9cdca49098e2d029b9c74b09d622e29b8c7110e161d2a9acc4532a114ce622d93ba962f13fc2868b16a6471684352944ea63b16fc2e0874a9f234ef47c851fd87aa1ac48fe52f98eb61b42979c6850b254a76a918b76a5171574a43527d826a4792928c1672009490632c849aa43f027c05085d0a3cf1d1439d86d0a39719ec3408574a3271d9cb44518b82ce12ca867c6a50d620d3a866c76129f5432e131825f0b9a0da2864c5a10d4a0f9a846d2f30ced401635284b29e1f0d4c82d40b9812202e2785c0c32371046e0b8811b0bc13a6e1a994cb04ad1de6a3c8779115d37d6389943a90971c4cb2548218eb61c5c39f848087670edc1d983b48fff1c04314d27d0c511c1697c8140893b127403a8077136512764ec8071149d12163588e9a848f1384a3d407986e60b049df87ff276500be1238079087a4344017823b20ad00be01783e900f210f47878f09080643248688597093a43342508437219612142138447078a208c3ec846508c610fc86785d301563c2c15e918b050d121603c843d005e0fa47878f0921a2100c864849d219a12842cb8437219615942e7908d0e0a) (q (ReplayFast.packedGroup 6 0x7400a807d042a085c73a8edf1dee3bf611d92889ceb085410b953c935f24341b8894a93370ad410b93248573085c15c81989333085c0cc85f52649251610c821703324b744a2897104d2086410b819925ba26844cac97726b623c42648974928b25144bfc375134125164a282690432085c0cc92dd01ca0aec48c8609134225dc9ad9569068e239c48d8337121a259e113815b0d3253a24a2c2690432085c0cc92dd004600540658907122e232c4a2897726b64cd24aac2172b15251610b8f8d01662442483c21706ea3e3405780b511a9217e85081110f5d1cd629b853513311bd610a81152a911b6601d942c8c53194ca4f87ea8333039410c8027042a085c00a86f5056a1cd40cc8629128a089c3a886d92d3e0d9c48486d511ca217c48f837f027605347f546d98e6a1bd415a8629128a1d440728199044e086410a89230db223944aa891f05824152472c0e5044e18241c7821526b6250447485af0d324fe46e493b88c5306642b1856f0dea0aec15a85fb01ca085410b822711ca03940cc86f5056a158c2b782bb0bf6089c10b82151eee04243f0957104e654f20ccc0e50e6a18242b1856f0dea0aec15a85fb0432085410b897f03325a7c483895f121a259c490850907021d442ed9071047618a24bfc7350ac615bc37a82bb056a17ec4bf8967124226542ed899a92ff1bd415a8219042a12144bf88e912660cbc4d5c4c312810cbe10c8215065d268610a8217290d25fe2b1856f0dea0aec15a85fb042e25fc37a82b5043225549ad83472cf9266e10a8217214241c408482391e6d1cd62b1856f0dea0aec15a85fb01ca085c4d7893f0e6a089c4b1890712e60ddc4bfd0a102123712483c219042a085c1b383650e7e39d239ac219042a085c39a89732d3e24641c088e5a09e09bc838473581ca085410b824d06ee413a37ac0e50432085437a899b0e6a0adc4bf88e5135e081c4838071097a5a3c4d0848512cd25fe1598735056e1bd44cd897f0432085c6e289ab12a60dcc1bf89732d3e24624d5d35b135a132448146298c524f124bfc6f513361cd4159897f1356039430488c9040a51e446a49ab8a1623524bfc0e50ea60854103935126124f1ca0284fd127a02aca91935c927b039406b8609042e0a1c2e9862d11321e549c988ff11ce247610593868e6b039414482bd0dea266c0728219003a085400a891d0e6a217c03e8dc5127a24841138ee105c6247c9ad84c9128124f600b85730432158c2b782150ad2121449e432f86960cba39ac01d002a532c48e876b01ca007400a897f12aa01f439a91450fc2089c4cac96706ee25623f0c215042e09ac76f47358046085c00a80cb0e6a3ac41bb87e092ff039410c8023042a085c00a969f06ce0d94065873f03de3ddc19a897f044e259a4bfc0e50702089c486491d8432085c48e88cd11ca25fc1c0837728d52476038885f12fe2474483497f80de371248ec38106ee239c10c82172d3e23c246bc215042e09aca9e485f8ae6158c2b7856911d51f8648780af11a51cd64a288e50046085c00a80cb123a02bc75846f5932a45d40728023042a085c00a86f50e6a032c3f0838106fa3ddc48582272c8624323f0c6f50e6a24241bf891f26b64bf239ac6f501ca0e3c10c801d042a085c00a969f0f5e5a044aa8c572c864d6c03e873506ee233449b892111d2250406b8535030e089c038820329ee1ed239ac8d3124623c4038897e8deb26ac37a935b29f601c446b88ec8deb26ac15b885f2c8658dc072838f042a1bd447088c911c6234430487510b5e089c34c93f92112372477e46f581ca0e3c10a80d700e2240c48288ef0c121d442d782270d32347c8448dc90fc21bd439a485f935615cc2b1868b29f601c44768219004e005442f49ab856e4a0c07289ab26b60d2ca7d88d711da254c4a5953984065a3a46bc219004e005446b54fb8432085c467837306fe51ae469969f119526ae00e801500fa0adc0728219042a51ac4d588e111c616bc7778f13044e0b8c4689643119d51ae0728219042a240c48285af1dde3c4c11382e311de590c47649ab803a005403e92830ae608640138563042a080c4d5834f0d16121442f8c05129f130c4a749ab856e590c4d592fca64b51ac14352fdac6e551a4d5c0e50432085410b932513564a2497e8963044e3b84a7bc3531dbd4bf607285af2d1e2592944c219042e4a224d5c0e5042a25cc4ba89590b5e4bf24cdc9ab11be45d448094f700e224ec15b899aa9ef086410b838106ee53da4cdc9ab22ea53ec4a8935b1352007400a89a700fa266c48054fb8432085c1b9837f29ef25c4b4f89169337085407282190b5e130c777899b044e12144b054cb80fa37124a3c2ad08f103964a382af01c94d6eae7935aa95716bc317498d842a085c4c6535b84320d34b168304a66b239c264891a931b2634ab282712a7925de4bb933512460dec487533586de0dc44844977923e25341ba890a92ab25dc48f894d06ee25524bbc97706e60df44914977928a0dbc4bb4f99a1921b426e2c2152a9103964a394ab01ca3712757d0690476445a4bfc217130103964a3897f05620aa4072498d842a2496ab58eae91af4cd442fc153275d0ace00e801500f90396072856f2956008c21385630f5e17f4159898d11ae54644928f99121202cc42f4f99a95602c40ff885f125a) (ReplayFast.packedGroup 6 0x451447780711dfa3b7a0e9c219042a0d3c60288ed090a253a0b0c0d301960adc0aa801d002a4d6c1ad807d02c224841b7894a82c3039410c8215044e058448f88e9058201c4770416181ca09341b7872511d905560698219042e066496e815512ea0adc9ad8923043625320aac219042e066496e815511e103de03880f682ab032c10c821703324b74264951912e1034e06980e50432085c0cc92dd11a6035c4b9815512b2347c3f18795272623c20aac0cb0432085c0cc92dd042a12141ad88ea81a7066406587610416105400e801501a645149ad807d02c2055446888ef06da25920aac0e50c120e3c113815511ba232447185350db650ba0aac0e5044e182406b88bf0fc61e540aa93931209058600e801500fa03941c788e11346240c4b189ad01ae14d40c3815f84061ed41a9872481a7032c10c821501a6057c0b08963090a0d6c4ce89ad0986240a0b0c0e50432007410a801503a5057e06980e50432007410a801502be058446881d38582089c82d824500fa3b820b0c0cb04320854242835b11b6238c26188c882bf032c0cc820b2a161d8420a80d302be1ad41a7801d002a01f41b68219042a121439a875501ca18241c788ff11fa16bc36d86972399057e06581990ec2082c20a815f02c2080c48280cb06b623ba0b0c0cb03321d84105841502be058407280d7071e086410a89a512ca14d40c38485133e24140ae93812725058606581990ec2082c20a815f01ca0d6c4af895b0efa54644b0415f802e039406b85730ad2158c2b795c90332032ca8583370582074c16080e5071e086410a8217044e347c6da904d20b21f7c3f18251049e0d54110821f07361fcc0f2831502c2057c34e869b251d074e07280d70332032ca85833703a6089c68f94bf062505563ed80e481a7039446780d712a60664065950b066e0cbc480894a8197032c37a91750197086410b819925ba032c14580d312ee055448593af056a14c4389932481a7086410b819925ba032c48780e50ac615bc15982b50576242406985fd2b4609344aa42b38196232c10c821703324b74487828b01ca0854b2182b3121a235447340cb8516086410b819925ba039410a82b9120e234c06588e1056637141b888cf2c864d6c46888e3044e16bc787905282ab009c00a81548197241c4cc80ca920f0ad4065c28b0196245415d890708d224b248ac28b0332034c10c821725ba039410a8915291225dc7bb82272c86256248ac0e5049a25fa483c92b0432085c0cc92dd124603942b1856f0bfa244449b85071e95032e15c8219042e066496e80e50046005446688d30196241a15cc2b901ea45d2488c75f26c1241e12689068573039406b81990516086410b92dd25060cdc15c8977056e237c1b88953065e26bc480cd1f0fbe1fcc072822701ea007400a807d11da1c941a98cfe865f254c07a801d002a0cbc03e88ed180a0db6038836c91d725bc47884c312e9237e0cc8219042e4b744b542b985164a0c19b81ff01ca035c07a8219042e066496e838f003a085400a964326b601f415c895912ea23c434c822700e2056c18c8d1d0fee1e540f281a101ed0ae607a801d002a0a2c03e935b2c8607fc0728219042a06041ba82b912ca241446ac22700e21c941a98ee0857303d400e8015051601f4b2182b9124223bc15b807112c60db62d79288857303d415c835306d91c960728215042e089c0388ede86db007400a807d01ca085410b8e75044e3b7a15cc0f5003a005403e80e50ae608642b1856f042a15a415c88eb056e089c48185af20b50ae607280d7071e08643da80711a410a2e10c821703324b74072838f042a1c94145836d122a0ad415c8971122e237c1aa835303fe0dc411380d712a236d49ad89a90f6a240215cc8d50516259c29982b5057224541b687250432085c0cc92dd01ca0e3c4b9891911c20d541a9837101ae254c9ad89ad0f6a240a46ac9950eb20394304828b12ce0db42e9931f1236235448881ab26b9246e1458967056a039430485d3263e13f414287590a1a13fc49e88ca85730ae414549158516246c15b891492370db410c821703324b744b8891712c20dc44a28950922b0db410c821703324b7448a891b12e6258c1b88953128b0d1c4a2491b851624544b3836d0432085c0cc92dd056a246c4ac89af26b6259426488ee9237086400e8215002a1214197807d1236234c1b88ee3068e233a48dc75901ca4d44984850d27e9245610c8215121a0cbc24288e71236130c48a48d5856a23524cac99b0515259e1038201056a232a1b6c36d051525160cc821924060c12145c28b126121064d588e885171c9410c821703324b740728023042a0054126890f12e22514136826f12ce032c46990a11efa035c145863d12e61d644204967822252224a2c219042e066496e80e5049a2652392c94501ca259c15b82bb121224ec46680d7134e3e343f182910e4a264c4954f8d856e0aec46689a701ca035c48482012a11269e2b985630ade15a403888ea92cf251410c821703324b7400e801512ce0ad47c68971122e269c8ba837112a24d6c03e8e75135216bc77f49678432085c0cc92dd01ca0a2415e893f041e182495a896712ee26824b3c33701ca4d6c1a388e91282259c4904f8d8432085c0cc92dd01ca0ad47c6897311a618243ac927f24a6223cab7899a9f1b))) (q (ReplayFast.packedGroup 6 0x3e46370819a9f1b12b49cf4f77814a10a2787d3c1278d24cea8a947a85930b244994efd8ebe14742a544e5894e138c2728ee18e7a014c5204e518b163942076c0ed054d3b7e14a88e89d0f019c03181fa9ceb04d433294f080f7017403d899f80b6267a723c02102a538ee0db81fa9c571a9c7434e0f84164bd26e2cdc516d22d742ec8b6c9bdb0bec9c74dc59bda31742ef8c8c9b6b1a9436848ed880612d2029c05311d9353e02993a2923f014c48f48cb80a6232a495c053125534760298e3a99ff014caf14cb380a63e42551c05326392a6e02993729173014c45c49c380a64dc24e0c0531c8d1f7602987dc8d87014c361419780a6065a4d7c0532bb51cbe029872e935b014c9de49ab80a6577232bc0530cad1eb602987ac9353014caf546d380a61b4a4d3c05326d9269602993e48ddb014c376412f80a604ba34fc0530d3d268e02993a4864f014c19349a180a64a4a4cfc053240d267602992ba929b014c90c464f80a6193a30cc0530c311d2e02991dc8e8f014c8e9473d80a61d2a0fdc05303f51b363be86cc8a7f014c0db91dc8a77014c47683e288031d9420040538e7a14ec29f874700a625324cdc227028d2666a1b8daa932b069405bc277016d26360bc8aaa9213191c48442c78ca60b1a4c2c295050d25fe6398c6f097a2a1a4bbc07113e125d6323878481b7159c347405380a608ec06d4973804209924b8c9c5138212ec4e3496fa5ca08ca4b5c26f2cd125a6250896128e2507a4b3c045029925968ed874c8c530d4c3144963852a09fc15e4705807e1c124b0c4a12455257e2c482eb2aa519de33b855724e9256e007961892b3036430385db24e51a5e5c8850117110e9634b8755074925569308c9a89ab135454d4953994a140464e45038a06143c6594951aa4a2c024a7c56b0abe17f24a6c6c919bd252e2c785fc928b003ca5d490d80aa24324a0c27f1b6d24fe29d875f0dc6232a49ec3b7076a003c2ad83e29277090c1208e30926f3ddc827826d1ef924ce1a3912f1c560cc439b8984925b1d9c4c2966e925718ecb0f4923869a55a2490c01124bd247e02193a292371a1433e85729233298c2648bd4922f3794590491584064fe4a5480fc921f04a41808152921b12840bb8121099e213c3b8884328e5242e32485810df616ec33b889d238e1f9c74d49098b1601048464907aa2a0b72354c6a902ce12c2482c2910e564d22481c0af27a9240630488d091ff1d442ec941291fb1d64317415583fe0552014c50d005123c63d595d891df533c36448ed80d2270a475d12d086644d2474c0a70b9e098a473d4610852172c38d48e586461aca471c0ef00552386464825929d615ca46fc0c9018615d246ec6591c4a4ada46dc2072589112e04d844a8d5312bc59086a905b111ae04e804b019e163c2e1846b0bf9000600080090285235e95482ad28f923561378585102e20443e58887107a59a416f86f12515234e37087168a0b02649bf43a38a0a181c1d148d18a1651e2467c20300e64c6ca0448cd809a4dd2465c59d2b79005e00b91ca9193005ca4741d5802e075242fc0172c9d210600b960c8dcb005c3724193802e064a3f0c01727111ed600b95cc8f5f005c974477d802e574239ac0172ba91c9600b95ec8e3f005c70745d5802e175237ac01728190b2e00b82ca8ddb005c7e846db802e4a8a34fc017274d1a7600b92da8c9f005c38f4619802e49ba301c01724a9073e00b81ce81ab005c06a4165802e05922bac0170c0500ae00b802a8ae7005c2ba456f86e64efa2b4c51f0a6113165ca821b08e3193c60240278c921bb200ac027002a054a222c80d102e471c3e595010582484a206c2391e7d0db611d901486af54f4aa6432f8d4a51ba18acf7b04763eb2189c6b509890b963a8938c857310c4b1042b38ace58ca145c5a10889094601c840c849f161c6a741e5813a596a0e9c281244106be35095c683330ffc55140ed802e0a2407280ec830f1674a9841558a1206ba069c619247d032e29b869e810309ac17240238312515a00ec217003a034c13481550c7a217a00ec155004611ac069801d042a005423180812a91008e0aa82b70332032c2b78023084e3aac0aa88df01ca24ac49689372d1224ec106852308e218f43d7815e82ab237c06980e5042a085c0e98155049a089c827415583a6061c0aa82b511be034c0728219042a085c113904f20aa0d5c160891f26b623943aa894083a7032c0aa82b511be039410c821503a612141ad81e5049a210449941e581a626820e9c155056a237c06980e5042a085c490824d290d061e0aa82b511be034c072893f049a26820aad17501a70554069893082c3434c0178f9c81a70584310815501a603942b1856f030e09342fe8111042e568c4aa418782c218840aa80d30432085c0cc92dd0ac615bc2fe89690bba0444135895482c3034c08880d3022a05840aa898d127d058615d80d282bf07340e591991f824c1438e4155856a034e0aa819901a61d7406580e5003a005415b815f119a0dbc467914500fa234411388d70fc1057e065819901a61d7410584152a160adc0aa80e5042a085c0b081d3044e057c3d78f7682bf250449b8535030e039406b838f003a005403e815f11d1074e10c821503a6250449084851266130c47441d386de0394126801d042a085c00a807d03a6) (q (ReplayFast.packedGroup 6 0xd74a4d82dcad9724848ce56c9958a0ce461856c7952e131c64f4f6b807200f47b556c5801634d2b61c73f0e6e1b22b60d4f92c8251f2b5fc4b5095e059c47c56218eb65882b5ecb19162a12f451f56bb8abe17ea596c5b10b662cb2b5cc7c7100e0e0ab5bcc5f0b5e3172b5ac58d0e1a2a8c2fe561d8ab6587230dc56b0c354b0600992c0ad672de42d78b7aa00f5acc17a82e3200d5ace86182e92045037606e8798ad634364174903aad5f2d345a484bd14912b3e5678b4f06f22cfa4cac1e9038901ee00c807a92170bd44ca42e785ce242a8e8c5a123a125ae2c2896a8a07143428156ad8cb6241aa1bc755286d067e32d819e803f1d8400f492d869624b2933c04124cd56f633195bc851701a414556ab89c2157421480210abe126a2f9c5f30bda5aa600e8572ad4f168c39e56398ea21ffa990c755264151ae2c19638a3fb47f459052af87364aba6ffc6b11bfd1c7e00e871e8a234f9c2888b18a4f70bd417b901886630cc493d8164865b51ac10a832cad4b1594b51c01924995a263328e25246d5a062709526acff0fcc87b567d9e3610f479345118a2233ba167c2cf06c959be16a849305ad593eb278ebd085e3b12b27c43d08623d3a609cbbd044e304ab1bc0a304cd4f9e2a193e72ccd58ce09788b8804b1d4c01285448dd71bac39e562d9d562e5ab10c77d27ca1c1c39e561f814a1092b0cce872499583632c830aac032c849f5539ba7362d32af1cb55044e2ce29f5d5e327d557ee6f28ee2abd71b8439e55e3abd6578c2608b92abd757ac52d54bf94be142c52853f9844e52fc9fc47af8f5e4a22af6c149029600aaaf5ca570972293aaf1d3eb0972131c52b55dda6823caa84ed09d2bb7090caecc2411e6941868308243046e41baa6bcf3507e23cb29f5ca4f16ce12f45b1499980722662189c31329ae4faa70dce1b044552fea5f93128f5f1ebc35194e2abab58d43644917922e12125b9ca5116e612f45bb5061a0c208ec87855d19d6e09b477b4f9584ee09ac7ca55cd83de02a40b255c98fc22702ae3d5492acb5594a9e82712ad556f61b0813105b9427678c824521e1424e7d2826d21253ede1b581911f3a0d9a7dad09d04da3eda484cfb11f7a24247da531ba63607eaadcc58d2ac550ce06f9432aa3b547418555af9e46562e1229110ab0b494cab743c38afa0f0c2da4aad955a2abc2808ab4aaf71d1c0a7556f844e4c4a58bcc9f12a32c5c4a855638cae1a22aacc09d1d3d4db62b5936caa07540c5db49af935e57942b946ada12e09b47d64083808e020a2d3c6ad0b4d4dc63569370a0c7418c11d90feaaa7414411d90a2aa4b09e4137909e9e0354947805551a12609bc8794f599eb2328aaa6c275213d551e13782791ded54de16f868ca143428413b967eaa63156c2b38688aa4b09ac79b5523864a05ba84cd09904d643caa81c227181d53ee2e68260a9ef59c466f54cf8b9a1cf2a65ceb504f63c9a8cbcc0514d613245fa4dbba32e36ea9e4c35d279152eead19536a32f10dc8cb5407a1e63e9421e90e894df53641ef8a6f280d52a624294d91641527eac2827b04de3e2aa47d549291b09e4ab85489933a08ba99bc26104be159499b54878eba1c5aa40c657134e0c2aa3cc663060d51ce352816ea8e3080c4e841b383660fe40da546b8d560cc2a31c4c91801515e253873ca873028c13254378eae1d3c684542f8cae1a3aa06c09d08bd14160248504a4fb49f48fb540989621aca9f2c77d0d914f5655185faa79307ec0968f9c9a3b163468e8690a78b163494585faa783195c9e4531b80324c6a9dfc9ab25654ef6465853aa7733a5c55853af8ece38aa97ec3cf25f94e9e32b868f0ab61aca9d2ce8704591eb64ce87aca747520416c539f8d561cf24aac955193d4dfe9bf957b07f6540a9c6c6a70692538a9c4c75b13514e1ea6f9182a7032674119537f9f7e3f1c1fa8eb8a45f0c8c39e46a9a45e1aa209bc13700551bae37586ad0ae54dce2b58264a6e30f542d3536d8abe180281ec4a903f5287650e8501144940a61e784069edb04bc9594ed3a87240f267acf6b1ee610bc7b64ced99da33d42878b1c9da3232c1f14a29945240bc76c83ef206928a651483fb07da3b4a514ced107ea40a2355c6af0d5615ca4b8ca2912e14d860c984f8a6b71d6c14480e50d8a065c00b45cb8b961cf29a4d1ad0d9d4cd62b586b2a64b1b14363873ca63b17142b9531b804205ba97ec53108f14ba64d3919e9f1b01a47c652db813e03ca87ad0f50d821af489e511da5b6448c1f8911ca5b70fac1fb912892371d8c48d86cca47f02d405989ca9323264491f911ca1eb43d435c90f0a58b2a8c4e18600a5771acc4e15289a5121cfca715073813641cc12f52a39dca05dc7f552938b4657ea947c9a706522a8c2b942cb8d6205b44d682ca88d711aca4652898d0649be3ad8716a4c308cc3f0816503f51b2e39f87370d95497e0e081bb03f5495636992310a4936de0258db6a47f44a41fd8f2ca44343d417d900ca4331c3432b520788be11e2901c04b019d477618d9462a3b726b406751d3933a08d28e5c09d019d45d6a3786cf0b1a1df2897c1290055434e086810303f542364df89f10276273a82cc0a90055414e096816e817300e405c504fac021332826c85509993f46352921a9f3b269c16c44ef89de07ca1b1c36304cd) (ReplayFast.packedGroup 6 0x64aab0cff91ed209d48124f3b87fa3ceaa4fcf8d08bd4bee75a82451f5947de30e918701e256da0c9c19323ee1d9cb9b86d0a52f13bc0fd51f7832647a2673d2fb14ba0cec5254aedaa2249b41534a45aa1653524c0c61d04610c9e15d80d0846303c415341938462064c66f4235852a076416482612d4a097a0c9c193046a3b8c4c0863d064d260614a967103b10c9e4c0949e846b064c11a8561267908d611a9721009646b41864235846a064c1589670846b3b8c118877f2ac108c6b988193846a064cb3d80be8327064cb908301046247dc8c98cde8463064c771972106025c9cb9081931dc61dfc0ec909d0602291494a868306ce4c14203897d07020ddcae78aec83275c841868ee3252e007436782352e420c1c66f8b212e6659c40359627046251ec14d81930092339a0c9d5070326082c19352979dc65c8494b830caba34ad40f392aca52f1dfc36792972ac3101c56d529783b25c8418386cf009a337cab0973303ee50f439b93e283b30a540ec528f8e7a232c3594eb1ae82101a700c01903363a1a1d0c5c50ece0e54b7383a10d85339e12088c19d6209dcae846adadbe17fa11ac235252d19e60888db6846b19e400e82352e421ab41828ee311825d2c56d48c18b1a101c97f85ff04621694386928e8d5b1634a88974c8cf308d4186972085972a3c2d78a90846b427433c8ee319ce0074b90974f046a1ab402494d5036e06f456d8cdf1d0e0b2c97f42358b8a074c70088c1052a00642ad82c904695d3e771858f1c025d369d486ac99cf339cb9057498222258ab93d3052eb9380614a8e012ad20af2673d09d2e9a19e613c86788d5b1ab41229726821b04b416e4103820604343a34b29aa2a4f8c2934a45ae425d24673974f16522b0c56285af067629d41648a81148a5d5c1208f5a96530d140bd83391a0e30c41648c4d1652342c2ed82431eb55d3e67392978cf209e484e4ce7ae925c8467392972cf62b0c562833b0d7a16bc53a975f05922a04a628a45aa1642741ba8a44acf705ec0bc974ea52f4a5c5618ac506761af42d78a752ebe0c04b3d575f84823d7294bc345067230c41648c4d1652342c1bb909c9653542c594909c99cf4a5c5619749158a16bc771909d04d609dc84b8ce71f595d6e0388203262159ee8fb8cdea52f5d6cb3d858d213a09aca889296aebb2b6c66f840723ee1dfabadd721061a59eeb3d85fea09b204c35c904cacf73b8cba497212a9e2b6c66f84072e6608c425385cb2cf55d6619d8a74aeaf2b0c2ed8ac6aeab342c2618cfcaea7382425a57518e0e1c343758cdeae935d24b90909d0702573c58c574f84863b62ba6c6cf2e971a0c2ff5749ae421b3c3418cee8cf3445c1228f268ce719e42a88672ae8f03ec9a1d34323c55d161588de4ae87086c6025721ae4247a410d8a6d2e42086ca318c04a5c74b8c203574188ca0f9ab9fce4b23195cf604d973b85324eaab9cca4900e22752b9bc6a52b4d5c863b397210d9e4a548c98ee30efe4e04203800f235926061208980ae6b1dfc70495c4ae6747943bf84af0962168c7045721a34e5c8410d8be8ae435c848d3498787f2261ab90c21b2e415cc63b18ee3252a464c1589488ae435c8460055e5ace208b46f2822f02d657925accb5914ba0d04524572f9e3209e4793572d82620daa59eca4906722cf2b95c12d05b55ca60f0816301a15c9e78c82771d695c96976852eab2b5654ac857238d860b742af94a0a5db4bb40e6571382125c3285fc2e9217d1bbe36386570ddd2ab655684bd2e255486a90913aad7715acb5d5721898e29b2b8fc90728f55c7650d89bf0986288ab8dc15b183d5c6696195a3808a06fc0dc8d4eab2f565c58c50a1ab464282b10c23b22691bbe3779324820b04147d4507d847641f22ced6d70b3a5882b6ac5f12da922ae10288ab24f1496e677925b19c15c5e3ac875119dd5c567b58222ae2733842808cd8932b07bc4ca57118b86146ab87c19309f55c360218921019d5c2e5fe8c01097a29b2b72c2f510794bde2ad92f6a6e30b6c696872ea5f70d1419c8b56a21300fc97d5079a6e203527d4c74702a53b4e3b2875f0d1925b6884896d20f210b47d444bf897e5b925b4cb6b0b5e2da267accf51da610dc21e902a93eb163455187070bf526d64fa89b5097a27cab84c5c708455c1e2ec8cee91ef311c2b588f689df13bcb194bf597ea131c53556b7a85604b6098812d03f554fea9f96b6ae0b156c2b396f30d215c0e2e38428ae0327c4601820317ca27c4b478bac995749ac91a4a9f953e32ac2618cbaadff16c468856fd85e6136ab7dca8717d204ec57955eb8b1a19ec00e85d52c41172e3b095ea8b8f171c2e556f9a516592ab7bc20925e95bd63fc964aade71c24b6156f193524e02b77c1af0db65882b76cb5d2dd72ddc2638a50add317342e49324867f0cfc05f542585f65092b73c6a71545525e2ad9496935f17fc3ad96b50d9118c631889aeadcb2d8c52784c316d541e68848fa6a0eb41d487f83eb22091b362fb86cca0eb0fc41fb90f69ed701047b5505d9ef200bc82e4f7fa0ea41e421a8f7eadc757149f5547588a651d46d156e18eca1b22b6fc75b0e315b762019206adb739f466f56d9ac8253e2b6bc1af11915b562fb9620ada74f4c21384250dd24c92b68c21113855b3e9e98e9f0e795b3629081cca937)))) (q (q (ReplayFast.packedGroup 6 0xaa41a3834d20a202fc74087db099601dc5ea8a232a72309a3edcbbb140631dc3ed8c10a1bb43741a9953d1df1437686e8f08a0ef3b9c11d8f3ea0a301e41f4834d068e0aa41c982b507220b7c07c8281050a09a42038de5267241dca318461081a3d0e1a382fd1e86006cb914f43868e0bf4b9180212ed910369c78f4319125e5cb5c840d20a1518eab69724a673101c499830b025613bc99c845b237a11e4a31851f0c36126aa2bd2c709c6515cbc8556d88f2519c1e983cf08b6270283bc01d0bee17c438595810dd6337c2f8958108c2546483b5463880e546423c83cf19bd41de2f885f7003a232c37588c907ce256cbc3506b8162249282cc0a90ae9415e23c83d308b6114c82c5051a0ae41ac83b956d20a140f6a318a6c906b301457189f1175a300c41a8bf089df13bc3a284a7277d13be5519581277e13bc81e579d803a17dc06a8718af37198c9f1436183f60d84b955799834a3f6abcbc58b0b1215fc8ac50798e8241e2bcac06d08ed01e62988078af270b5467f82d7025a1174696579193564ae2bc7c2fd02a11406603850117fd565e5ff84ff17e1447e21a843b223d2c5e6008ae30a1a2fc24a8c9512b2e2c5abc6ca8700e2280abc5c7392f015e261fc938eaeff1dfc25a87390c611986a8a947b06ce0d943308e24adbf16bc3155667a2a63f6c218916c8a231444b3352fd8dc633fa83fc98108f101e607c8079069a4bf27a1cf43047241fa97ec2b525f90f461e88406a5fb2b6c97e8cdeadaf379411793a50b3e168c0f781f109de12dab2ad6d717e156f6972822c87a30f4423c52fda5fa101a870cdff19bd2ab6870947a80f301e41a782b515b6337cacf847880f30aa415a85d3069601e455650c18bee356e2f893e4955b2f946008bad180627c411387591ab501e61a5839305020a1419b86c92d863a4c35086a52dbe3edc16b889b218201e448e815080f3496c5568078a1c3545491b50c1a1c24302a49c22f274a56f44ce4bf985c60bdc5fbc48321c9268e1c7965481f303e42c689a307220e4c5f1854b29161c4ca494be38d8a14c4551884a975702c407d49ef93de2fe45fb8bab17c61d4406b8df8aeef5ddc16b8d2d19fd5dde1b58fb703e234b4adb56b984761ae40139056aceb4e3cac695952b22563cb5c825081f30ad4960977f05520e4c4d1806f050a5ddcb21834b118e14c4201846109fa2c8407c9675180903e61a5833711360c6c07c5675817e130c5fe40f9913602fc9b896751c1e5c7458a80b101f20bdc7c44b15962a2c72bbcc61b2ef214b2bbbd77f07d20aa41c982b50722268c14282690a621184b8c9415258201bcb8082df069a5e1ca8e9776ae030d3c5409701017d5c8eb918e0f2a2a14b2bc3cd2d29015e164038388a0ab5e1480390552f0d5e1680382f52f094156174823b20a95e1e11d8feaaf0b0b8cbc1c23b1fcd438617b82e321c1268e4d183e92efd5e0639f87450dd53dde2e18f769347268cbbfc2b50109268e4d184032efb2c841a58cdeaef3545416d49a393464c5aae6c9810efe461a4d1c115080600741c895cd008a268c49092c3118e07c4ae7818f08f25a0c22f8745233a337aae6c2a9282a0454201801d2b9a0d3423c97790b1a525433f85d50be25d42bbcc34d05be0e441408285061624ccbbc81c503de5dee2588cde926724cca1e577984d20aa41429777ac1a4e3caca55cdab9a0d3ab6bcbad15c6300c600802913e1583658e8b1b15d62b7c3ed89ceab9b0aa41c98391022a007414292c108f257343648a810d465b5c9769247980e2eb45718c0313e2491c5f855cd8d8a5bd455195ea9883232c2b94abfa8f6583424d4ab78b5e453a540ce931f3a226a03ccc2319b6310403c8ce294eb29d455b8ac7150201e455f5171886210f48b8529782da1ac494b93faaaf306f48ed5147838206ec6594f91ab9a17926ebc22f133a1b8c117822d274a267400c801b1f210d0e5a18b7b068629421facdd72af2451c1fa9158aeeb2c640578a1e92e717341af89730d8513ee37284faaee727940588ad89207081c4815771883a149abb7c05303f614ec075802a9b97372c2f3529b82521cba3bbc777253553961ef83e10aca539291fd23f1d860fdc75c523f87f20ff47e34777a47e1ddabb6c0f302595dae22b81faaed359042924b35a4862cd407f4f01aa8e3c02bb3c5c7247901b60b5806ca8f351e4a4854a38b76528aa06c09728195d5e0e188bc80db03bc03654cfa99e125ab3ed67d1d6952de2dd94b6ab9b48041d6555183ea57322f9d2190e0e232c2f95113aeae554421d843d222555467d784391f5527160ff89c49363081c10089b0a133426413c9550957b2af456384bb15995d9687f82451e355d867718193055a5d94af297611c095d963b19763a3ce4a544d49488aec33b8c0c98407055a3792bafd4b92305462e16e943d23155d764d680ccaeaf440487e843f1f4d528e2c294a304455d4e79482fb1d990b8617982e11e2d59feba980cca9230c1ca48830c930f261cb3f8f1aaea7027412d85d0ae9f2c84ba94e01803638025d1c5b117455d362369262ae972de4bad8b6eae831c4c2ff573788de5a92b98c1112cf55c9e13b8ec4ae435c8405a80b3139d5c8658080af14155a9623680d11edb54642ff44ab89563db258ac4c3162959ee0e180d0ab6f04b416c4193a506) (q (ReplayFast.packedGroup 6 0xbcc89c461fa506187a355c9f324f6488230fc32d01a60a1410592ec81a70cb42fb861f004e57848da800f0ec20a140e6870b0a46082c8b7899505024dec15485f70be200741a786ab273e556c19a937101a6337a464d03d1809187ea85832d91920a0430f832d0b1e29ac30d85f9294238fcaf083931f6e588c44d82a92ca938fe196858f14d65284b2f94970552187c202920726023b8a535c32d0b1e0aa430f87610be23bac95a81e9003a0e7e71f8cde865b0e7c1969497004e2324154922d2606415a1cfc32d0c36009c46482810552187c58b806f258229ac1cf94f705b129ae30d82db113629aa82bd24d1dc50cb601388c905020aa430f87610be217dc95a81e703d24ab482b801d1c7e2c5c96091fd065a5a1439751fd85aa445271fd5e51c7d445644d8470a0af0544464c61f11923bac30d8347292e0e4c013858f0bf25284af094090615232618692c311920c3415494971dc6256c9264f43aeca10ec97d4b17abf6101a464c5f7061a4c2c95a81e90502574418682a911921cfca3c833325aa2c566f2840691934ad40f481e7050257442fb87610552187c00e8b1511925244357899d06652c5638c8307134e34b42b38665003a115427d852694d72c5c5718c01180627c4a738bf09473445487749f385e20bbc17990269373007482b84068c3f187c3b69283004e578414082850b1e17e4a508aa3162a0d3c7db95e906461ac444d8c0523862494aa48a6b13e6130c4dc8a38962b1db49418213050a0a0415495e1061614c42308f429267101c23083e6906b0364b6a461f8ba600743af85f10bee4a0c298802712660aa4230870b080a2c54355861f106a3234aa44b15962a4a0a71fc63120f238fc37551dd825a0b52775cb150be2009c2c782a919be47f459091dd122d2c561a78933abc2009c1a38b1512652ca602385591ea608ec7754b158ec20c2c2c78213236a004c97087190a3a0a0402382a91bae0a142f8801d08c25e1cb5c92ad03de2c5449296772c1a02c4b8e4933abc224cc3b0979d0ace007c1a380270b1e51dc1854933868e5784594830b050224ca594c0270b1e46d4af0830b0e160d1c3b085f10026149c14082a91652241c361865f19be38fc25753dfa7be5472b70d331004d5b560ff80b124e55ae6009804d2299588eaf482d6a813597c1409408a8ef51dc16e54098b820ffc90381f103ea0dac551943d28113ede2e091d71f6e57a618f8aa2abc3553c0134dfd80be37f2903d20708f92fb63bf918717d957261ff8b2097c300741ff8be108f15686150822c943b287450f520787fe481a5f9d4f10ace53fa535cc0517e6130c5355127a0360bec893558180c2100c52044ef825e13baab6c20d038931de63a85af18ed518e00e94b910812c563af849b28c528fe58a8a3eaa7b1d446fc551d9972141c682480f8eaa203a988c14b0aea1252895c0712621448689084312255515e0a595c8a86f26aca2b54198a8e2a8c2fc53398c36525c2c696232942117a973c0c3019200aa03cc7070e1a19fc03c52e38092460c416812706c9040e8c181032ebd07ae0f881eb03892b9622d8406939325e420349b9816226e41bc89c893e72b9405889f2a48f0c7418f836186c207cc0fd4c8da182491a636ca09152631b4bad8c8c90bb1a6442e524785ee48667ae82392111430617b8ef3848a08ec77948e5ae662392828d38f22453b2623092e298e308ec7644bed9bca08b42cf806308bd2f86471845e9217242c514402380465472511d4370ea61d64686461f8c3e1cf2471c0eb11c525e655195810e792576a0c867282d317540b4459d8e7625e20d9c12d0d8503e639c895c804f009c0d98a2301f25bd4363801d0e2616745d4d5a108ed167639296d481f3288c01381b301f25bd4203858d003a17c42ce4a23869a06ca4bbd2e72a3d06ce01385a70a62009c2c681b30d1e1a342f880f9056a0aa490c905108f906ce01385a70a6206ca2d3c71329290f46a4a87130a6106ce923802701f2007415a94950cfe0f44464416987b2169a03cc99d1191009e15480f9175225dc03c933917da506c74996c3292e1ad40b48a2305020a1413482b508fa11dc1c883932dc23edc3529793004e2f840d9845b1f1a0fd624a8150804f57a401383e5001e006c0a99700804f0fd4af08c89004d2fb600e85f70be21c449f24be185ee0fd25d4c2a907260ad41c8897702d2288c03c8281066e11f499c8ba917c25b0c74996e11f6e1a94bc9889b02a2147c6384be1872600748604ba9975229a45f689ed276e2f825fccbf92a9154e628d976aa8c75e0425949778552518c0b48a2300f203e4140846f0a8e11842a48407069e5b0c36497772192003c00d81532e02226c4bb80bea8c701e499c816901f2007414284071d265b541c882b528c54ce60b48a23069d05a6154816914460a041a5953d1c09491e15a847c955b0a6c1908495837e06e40fd416985520d2c1f48a2300f203e4140828504d24ce420395391bca11bc230854902d110362428aad23c905a6a4b861b248e147ca9e83e7092a003c00d806502d2054c4d2972b11361032a9ecdff0cc24792923d4970a5a0544a8a8dff07ce006cbbc889b248d54e6292951521c14ce607c801d0bee17c438587110d561cf4828d581080d391e17a82f72065309e0088e468c3f267430f4a23856a) (ReplayFast.packedGroup 6 0xe7a535ceb7047e3df2357c09701e50e7e535839f0e2614c403c863d057a2c0c1a7858d08f25444b5a83231301065e3578196960729ac1cf87130a6201e431e858d057a0d1c33f8b03165325bc7ca907e960701e4b0e4a6b80f218f4a62839e93df300cbad8bfa92a314cc29b853919951d0e00b877d032d18ee8cd84b2826f1f8409b461ba3ca47122f7d531288213ea281c5030e850e86117859f250e5a9a04fc2672c6e027c98d42a185424b6a0e7cecf02af0914811407980f20adc1c98027074217bc982858f05520a1400e91b5292a003c02387130be2073429881570cfe11e42ea975082af52543898b03003a1a3c0e785670cb24934776895102ae07bc6e945ef869a1b145f196f5154657ac23c43a180f20adc013858f0726007400f8d5b056e007c03c83930d921a9430d8281069a009c2c794a10bf23edcb11834b0552525c11785d32a9e46d400993bf113627bc05f8c03180e2eb44f8820305ca01c45944169ac4241b2069cfef04723b5203cc63d074217bc06994950be201e4941858d292a19fc66f801d0ae605a423c43a18c7a034c31d85ef05520c14341964b0b821634a5083a100264b048da8b168c77034c2f793050552573c9618b168c6b09041218f568bdf1b3c1cfc63d003d034e069858d003a17bc31a96f90be21c3495a82a9250607a41cf46358c7617d431a93c08bdf034c2c6801d0bde5bd42f8877d25f117be2f7917481a718f40694a3994720bbc53540d38d9e034a51fca3f096144e68dc91bd02ae5a0a897c4ff0a1633a2895d73f0d551b362f887110d9925663a889588c5309ac31450efa8ba518a281c50327bd01e610a8078a127028ca4d506b880651d2173c27305cd416603195a09447150c51150578eca36d281ec28529a9172606396f6854b17241524fb589fa3f0210cc219225d3e5610b931c9f2708549304f8f8e724e9a1d2c53707493dde0ff930e8a7f079c29f48e7813a239a470d15f11c118a6171862890bf163442f47af803a1eba7a8c50118012b6606c93d08a132e845cb850915b1392eb9d8cac92e73a144b9465f8cbe301251fc1ef03ea41624b9c59d2549242616a81ab03523d9a483c08f285a4a6412a483786f60dfc5c844ad968e2b8c1c08c0687a70b64b9682d685ab403487781a71f49097609488ad2f360b520a5c2772125007e12e801f029658741e980d1106e590c961895b046612b241bc14b07a6034412e954f003e4b0c23c8193080e0d1c1e7877f12e22e549fa80b312490f4e00e814b0bfe587412e8761003e082c8a292df057a08c41e9951908f11cd613b8f8f04d610b47c943d38e6a461c1e783d328ad08c6a7c8230906702c44ef43618b8a06549a6425d84ba052c2ff95190426007cb218aad0ebe0d84b0e894f061651ec419858f07fe252c8da951115465ae495686b303de12c2419c30b01a20b7c37883e92f2e20cc96092bf05ba0d4441b835d1a9e00b448397212b1a3e241d78813111a552c33986b91fad241e0689674906f0d4406882df0de259d4b909593121120ce068840724ba12b62568797ae422492256c0d116e22b5483589de888712b40fd425d803e0d840a58907068e17fc3b095110b1e0c2c15f8337129e174c15e839105320a5c4b98cad036628fc38c869504ba0d7403796dd09fa48140fd81c5081205648f48f592e42110c41988370fe61e5c18b80fb13ed38fe23c91870579241e23c801f0616052c1b083472c3a253c15e83912b9a03c40968907046132b64b9873c86c30c3400fc361003e054251fc40708f211641e7928e86c30d8400f8a3f180a118457189f114da300c5fd81ff225528fe0a585ff06c22ab400f80d111361aaca3d834f017e479451f971d2cee02c409d8f7505ee3da21b0c14b0bfe253c464889b0d5611e41a7831d063e1d8415e83910c3a03c41b04bff8b8a4d347a895b7032926c610289b082630b6416b813125592ab63af851d28390a961528f508667565c600401f82960ccc00f861f809246240a9401f82960ccc8c4894f0bfe542c3b0834f25be007c44d9519180a02ac6008bf117fe13fc05f8c0113e21d5c8d5401f8ec2542c16d831d2bd21b8c00f93d724bd0cce0a585ff2a32052c2ff87610416105430f894f155a466c07c92c7066611e2556c5ff2a160d3c3b082bd129e1c2c5568c271c7e4f6c656907e9c7f392caf4831d27ae12524dccf951f69197e52484c91699187e32f834f0c3d197e4ca81eb039a052c4a785ff0c3e082c70781c52e560af40c58cad26ae0c8c14e89c28c3f052c196d50b0bfd052e142814b2bc20cb44ca80d3039a383c10583470616008ca1e861b0cbe148c3b082a92f0e0ccea648cde82974a0c196950b029508c6a8f96830c3a08c20a5c61f01a60cb4aa7814902960074a4b861b03ee0aa439c873705020a149f194911372554419992e5249926e610585c32332353c4dc42319c7e08c230fc30d01a70cb4069861f004e163c2fc85c50b824f8c10595e10c363ddc3b68aa32c460a141a791b506461ac444d916f2566011c4928b292e3a01c45364f77865a034c30f820b2bc20a14976461f8c3e034c30d9497065a0a04142928303ee082c15487390e6e1cec9f18e4b257a08bc7718f772b4624727bbc525232a072c7bb96dc9e873d0cad74eeb9d0e08ca71fc01904652b0627f8ac094d7))) (q (ReplayFast.packedGroup 6 0x10362378465219247a21f0c40d008a012415783f51bca0ad41c9804d0026004400790dd097e0d2c1f093eb2d5e4af47588dd116e611942b28f9d084e321a1f0c46f07c112fe45684bea1bb011402482af056a00440078347069a4994456c46f172910360228049055e0ad4008800f081a1a94358958724c91036206846f056a22b41a691e8915b0134022840d020e012415783f51bca552449283cf07d20ad41c9802d041e0aec07a9587069626bc696955d2ae2555c1ab808f241e437421e8e8a881b011402482af07ea379415a8011001e22b49328347081922b602482b507260d34456951f200922b61a683f5056a0e4c007820f03de3b8436491a726365c1429843f5856a0e4c0228049055e004c008800f041e0fd40f781f529ce54741a6834b045a22b40b790cb2ca61a94ae3951f8d92505c8d38c5702a154761fa94e7009201140f782b5055e0044007926516420c8418e84bf2196571aa7bd0a123d10fd6a7382b5008a01241578011001e0fd49328b21097e53dca7ec9252a92571c13e93dd2ae153de15a8049055e004400782bb2a1a4934b0e90a0a4cb08b4aa4926524c50fd6a7382b5008a01241578011001e0d341a595c5045a552493293eb0a62041c1fa54e7808a013420354d7ad8e3152a64d66d165d095e2dd8256a97f294c525899b148d3f2e7e586fb1f613a2e01d8e8b26cd493e9279354a93702140c95475825e23e26cfc51f280533fe39e831f19fd11d615d847485db0bb46cf412d825a470c1cf808495db016c07943d180c24f0a096c3d128ea04b42c694bf0e1a1c1ca4d839f286a46d439e800f252618f415e847901e22bb2a5fd4750505526ea4d83d1825a18f41a683d091cb0fe4472549b8c7a11f2a3ac12d28ea01e4b1a5491aa3225baa3cd51908f9518e4a595bb1546003c949412d8c7a04b47c6c0792dc104b631e812c91cb0fac7a3412d825a0d3400f4231864608ba096c47d11ca17fcb0e84770ebe0d1c1098531057a2ab4385861d01e208c439e845f2b9a3e340fd812d06152396472828511ca4ea41cf863d1edb03444e1cf6d08f9239631e88e52a9e0e7a472c47d28c65414298863d057a17fc4a7961d003e4a9caa7965d0c3a2ab44e192c711ca498c91f8777124948fea0d8277247d51deae682bca8eb18f401354638c7a57820d6c1ff016206b2a2bce872525511e57880df15b951063bf93a503de57128e8d54d227529ae13a8a6aa073455c1fc8f5a945328a4b62890a995b40e48e88caca83b245c55d5409848a31029f6c5b11a19392e72590caa323098c12f85cd23214f7e2e68262a7af328c2658a96a5fb1d6c43e92fd24dd4f568f492f92b4d4f06839818d28454bb61eb92eca74f01a40b74df1acf237c29b9c31b2b6d4dc64ca87dd132a26928b8c31d22e207ea9abc2052c5d2d265a08a4909822d2298ed3f3197a176c65d531b88de53f2987ceff1e9a3b646a58f5ca6030fcc8b252f98d4a1202976c57501c54b960d28fc8a5b731040bb8cf49d673acc0178f14a57b0aec23284072c3a0f9a359c4a70b42197435952bb9806301c2ec8bf0a5334f6cbb4528f9ea23bb293dc94f2c3a4aea1f0c46907c14776371897b8ebe1c5a456d1dd115a198c2b5826306d506d60da824512f5499675d93dd2ac949863af93eca4bb232c1f2522f814607ea485c90b2835321e6438db905c64172643c2391883593c6204c85990e16bc6424949acce511c4a446cd8486090479f44f188be07ce05284f103e50d8e38986cc8147028c0f985cd06c52cb604895f095f72cb457e85af15f531deabb8c76a443036c92651fd8b164992035c21500d600aa1dcc5910771471605284268c6b18d4ad744f189e210a206dc55b01b504b6096835d0d85466e14e922ea2e3028c1ae93732e55457ebc584b6a1af196c0984d2d825a34b2828d00720a142961358279214934b6adb8d2d1f392e8e11b907a96d32da42d98ba289d313a4b0f50939d762d726ddd171086e452a4bcc4a712f136e66dd8db89217242c91f49f58e7e1cdc4fa507fa6fe09dc4c84ad795ae4192338c57b0ce141b665b9321192d3d168b382eb21ad3aee85081d9291d19c635c86708ab30fc41fe8f450ab23aea81cc1fb025a424a56bc2372109142656b85089fdf535c1fe83f322511bce31186f2938b07f44e24f89ab464c0a7c0d231063e59027bfc26f21353d2e10189a29e7b55c41ab82732a913c467768925087e55c2535ca6b1f71374e823843d1ee1356e78a84391e21332e21c842f207131067a08f3d086e3ae2354cb210d512d2e2be83a8949b29345254b3fa97e296a594cf7f085a10ec7c049b5968a2d0c5978b4b1e962cfa3cbc0d1009255e21cfc797136a0e7c03c81af0e0e1b14363858d003a2a8c99296ef0d3a0af2581caa3188126d603c839f0f2e1b14363858d069a34749ea496f88da17fa3cbc39f19961204351875b1c5625bc58186f100f21ad419b83e90f2e01bc49092c1118e481454080bf168e2fc45f289f102b602cc7c4958d01f6560c9a1479780f20e7c66584810d461d6c715896f16061a944da95192e6e24cc0a8801b15021e5c5a349b58c7a11e45728079073e332c24086a30eb638ac4b78b030d4a3a4c0d782bd07222554ad38b29054e56dc2ae8bf9136a02cc49280d127b6125a665c63d17c701e42ff4b03869a) (q (ReplayFast.packedGroup 6 0x42b23b2c5370a6a329a385c0ed05791ba6acc83b08dcf11bc03c4125824a434a359d42d111659a2356c5210dc21d8438c421183ea527a073c3912b6d038e073858f009e08441cf812d01c618f42c6855f0ba617fc23e84770ec2084c30e80f10a76054444d8bf1180627c45718be903fe02c49c144ab90662dc21f2c4b509621ce439f84f911710846108804f29350f5e25581fa86c341941218ad6842318f42c686cf009e007a08bc6070c122f2a073c63d057a013e08a81170c7a157c2ad820f03260d341a382af045e0f5c02784690bfe08443b0811107ca039c4748361195a15c21f2d5c70625013e31e8117055e3a141eb855b022a064c1a3822f069a083c07a80e30b1e16342b1855f0aba15dc2ff84730ec214c45568111020e1c2c93d96330846013c1f28a3f1da20064a7e926287cb0d849ee82fd195a02244858c5515e62d8405a892487af045c157811503260d1c1a6820f0c7a163c2af8465080e17fc7428761020e0f5c656836087af163c08b8115032618f42ff8111009e041c15784651d0a101c2ad8347045e0d3410780e30ac60f9438596d124f60a2c35983d703f61ab4b88970e809f0f8402746ad81c6045c08a81930ab60d1c157822f02220f94237852687cb552449295c71dda06ac56a4117822a045a196c6ad17fd045e31e832d0bfe1c443858209055e0f941a786e7022e3812373cb2112f24792356d17106c1045e2c6832d0c7a17fc388820907ca0d3c0718107022e186c157870b0b1e11bc4e486b1063e44521f2c0e304121634196863d0bfe1c4408381170c360abc088858f0abe156c7499193135e14ec1178bff0d4a226c1f280190d5a11bca7e96ae8d5b189c91f8b4887cb1634196863d0bfe1c4410482af022e157c8c98bff0222156c11781071d2614ec071861b113626bc35280f50b1e15dc95e83e50c4e506c514937e8c4f571c5a0461b87c21d2a196c209065a1634b61863d0d590cb62988adb0b1e16342af863d041e0d3c1c982af020e04542ad8465080e17fc4b98de509de03e429d861a841304540c940e3865a082431e858d0abe174c088862709fa17fca8c82af0ec2041c08a80e30372063405f86e72e56226c6008c0326ae2eb2373d1450045038ea859519041236bc1f0874701c6054c1a68cde8c4f0cb42ad811503260abc9b48531072607342069145069a08bc4a4432d8c7a163c196839f13850cb631e832c8a77491cadb44e58abe156c6c6449397d62fbc5a08be714d227b43a9850b25dd11d638995b8873b0e744ba44418212247a159c9a928e5005e22094d5002d061e257853b0e79005e159801708820fa493191a70eca55045d4854908ea189c24995c5200a13940c381af0a59189eb1a840089271a943b283e9175215243a081ef1dc212bc0b38477092614b40d7849a8927152477e84e10bfe04547088c4107e60fe48a084371f7d11d6aa083e924c6469c00b82b30eca2ea42a486a508ea07d439e853b092612ba29dc4e32c65124e0b581ef0a921d941f484a90a763e64373855b0ace124a23ad54107d2498c8d38441002e0acc3b28ba90a92571480284e50c4e14b2159c01708820fa493191a72a820aec06882b30eca11d431b86268dcf3f44b7988ca8c4f1a94b79873c88eb1d94352854b03d2571449e86370e7a1b8420097090e0e3f02159c4410576034400e801707d2498c8d387652a821a94159854b03d25714802893d0c4e18dc23a4627927a5704b8495bf0c023f0223ac7650e7a26ac15d84eb0dd23f04477812d22e90aceaa083e924c6469c22080170eca1a9429682b308ea40142578fd102d6156c7cc849388020d3434844758eca1a9427186370e79005e22083e924c6469caa08ad50eca1a9452a81fd08ea124c39e801d0d4a1b8436e86df1cfa0f6400b8480892700743528725090111d656a846913be119c5c880b1171a17649c1444187d2498c8d387652a821a94a8c820d2816367c27e8a55172211043a0849308ce11a45c685ff0bb211d43738e7d07b2116cb1991e5010a5cd4ab844758e821d9423a8657080111d63b28d9f2a324a1423a44938e821d946cf820d2a321a941f48493250e486c4d59633275a39f2249c6a50eca367c1f495c12a321b9c23ac4012b9e1a42220cb910eca1a9423a873d07d21a94ae092eb16fe2e24498860508822e3434e860f0926486c92084008883189c1fb844088eb2e443b286a508ce11a45c689df0bb21d4410180730e7a181430e862d166e226406b950888e711d423948cf81ae18244674cab8bb232ac9c948ad869659c237ac5d90c5a22643ca9392888317643a8862d2a2e1102291c5c3280110361f0820f1d623ea20c5c11501c70f8400e88ad0dea0ad4157820f01c603040c581cb03f605b49d2840d0a452fd65fa8be6990f31046dc823904ee09e47c3452382da03041a782fd190e0aec56d92630a4617fc75d4c8788de4a644a4d1e92b8e4d3475d40e387c2007445686f5056a0e4c157820f0576180c2ba849503f606dc6438153068e5b5c07192ed00da53f45b4893d24ae25245b848ad841e22b2758d19502a1321e1f0820f069a054c456c1070e8d17361f0820f1f5110361a6815287eb54640a843e1856a011402482af00220fd46f294fd055e0fd415a83930022003c1f082632756173439e840d24ba3b4435284690625) (ReplayFast.packedGroup 6 0x229e3af88a6889f1d146c6444b8806368a20fc10b0895018e031844e84231d1410842cf81d6107a0c8c191059d271610089c48543018c1504fab8576242271dc1bd1c752a0616f8a809f2359fc06845bf8b7e3eda62ec2152efd30deb399338981f160c7c84be78b2250ba542c56b2c4517ce3ae85f292df0904ac546e78dce25ba453c6e1269509760c681c90dda0972226c0d90306102c0d687a91072216c226872b114d24de3aa8751191d2426140869981c6559a16ac90905aa3eac0d290128a0b0ad403c432d8e0e1d0a118c0270bfd038615a820f05762d742ff894f2c3a55a4157850517ce08c49ee80e1065908c6118837b06de2bbc9bd8c368a0b0aec62e82af176e1824ab48337150a248c1a38c5f2a7e303ca81822f0d32056c837826b29d108c6134961d0bfe24dc819820f2ad20abc08495492c3208c411785052d6a0d1c18d889b17cd40ce1348f6c926f24dc04289ff118124de134961d0bfe55a4157959d2a7e40cc1a5822f126d40cea81834b2a7d23f607f926b11f9409e5bf85db198d406613f92f09dbb4a548f385d0825f5144270856b0f06126c087812e9b47114c6d1407d80fa045476e4417850a105a7f9c5ff08fa54643bb407d80fa3b767ba8edc9f47010cae5407d80fa02127bac24520913d2607185fc80fb40cc82483a7022a01f4825839f0486406203ecf492092090c80c811507d24124960902700fa003c0218f75087a3e8c11d9341016e3fcc16f8bf280fb0454824807d00be08ec7f95033880a40ca131c2b104c542f602191ca9e9309e481344178c7a17fc088903d082e546423e839f2a15311e2e184e1188e3f54010849b1172157c388863928753b1e7a48ec708be1cfcb1850ad87b2594a03fc07f28be016c02e925e80cf5174031806724bd28f6941847c87cb00ac0298575147a0f92560c5bb0dfe35ca26ac4d50a162b02852cae508f9424620295ac923f4ea41cf473ba5861c2e0228115010a01f439d807b0e151cee39d808500f20a1c0de81b7123d1cee83881151242424413f93690552099a385c045022a248496092d520e21c2c9b4909104c91c2e0fb85610e761c2a848c56b0aba542c0b18688a0e30454ad15065aa3258b20fcc03b03f1417e3548498a063125ca1c81c484bb063412e8364a05b090c831444388861cf2815cf2905d63c12805d2e520613efe11d8f7c9f0f1a948d686c88a77269c29d4f7d9f0e09ec13c8f7c9f0f41c413b8f869f4709dc17193409f3300e4136947e9e2f170c4a54eb18d563012626cc3105923132742c7450e7e1ce400780130565391e39f8739133a08c26c6c739063e3e72665c239211519d6323867498ff4a548f396f0901709fc14a880b046a07647d98c7f0ff24e249cb4cad852a09fc474483b9e8e090488245078a0e20ea653c945228e03425fbc35128f92fae0d28ad497971634ad492a5264a4f1205bc0b720be08ec872446b87fe4d1220bc63d050a40f42ff804b082e11ac8c494352a322f82241c0271ed9112e021844a8227017c8fc40b7a1ca02dc2414105813a4d6205bc57f016e0a54848828900be04141378d311f46212401781130fae471c8fa8815110a011ca5e96ff21a9041608290e6933301e404241138072044a2fdc7d11091044e1f4857f109200bc3eb8815075a101486a40b7a1ca02dc1348d8d1e2e017c6988fa3020a439c017811527e24b5404290d507d232b2082cbcb048642f205bc1050bf6332c7d1803921ca15fc6c68f17282a044c9d78b59217a02dc5e59091218e226c8738dab005e0de43e240b79b1a3c5c02f81052016332c7d18ca721ca15fca8690c7113624840d280f5016d04160828bf68227332c5f58fa2820b17ec02292d5022604122fdc30b05be332c7d18ca721ca363478b805f26664b54116855b0aca03d415d8347059255a42fd8e4721ce00bc4cc4e4784f609b4873934d2121363612290e4999743946988482995b226c9a04ca78122023c86d8edf21212ffe27094f88e0b05dc1fc870497d709dc8634bcba62e04543e9d1c3073d1e1e916805b001e14fc0de89a086f3023c3e98787110e540405e83792cd12b5e375925c945348dc9fd966e928f309c96748df88a6101a401d1c7100518c625985f7803a237c4ca45f1822a11f22e4d51919bd12062fa8259004e542a12cc2592a9e09649988079018e17c42fb85f5003a546496c899510961c441ff863127ca337a12cc48104b2164451442ab8db64ffa12cc481128e07341438591236a004400e81eb2c6a1aec56b8013008e003c1ff8995039a1c3c1438bcb2d9a490435d8709003a546425885c90e7a0964155951904ce15949268cdf0d8a3b8a12cc1cd0e121c3c39e8287003a546412c877d19bd172634e86db08f217249ff4bcb8cb6195c9ed829927fd2b5e2c883ff08be461c2ea93ff0cb64f6a4a3d3050903546491d8a3f15ae4c2cad6855f258e0ffc24084af19bd0aae155894695af21f451f8ad7050e1d8410582a90146071256bd3450186032451f801d2a320ffc8ce848119bd251e8c38946947f1ce4b494a29819246d24e4ce47224d25d615d897492f30214bb04975838206ec48f9760906720cc35f4973aa7e401a402c389007a201411149498c120e92498c0bf19423244651975b1415242eaef8ccb205a10cc8154833a14a42c41358279085a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16e4af786fb0f8e22343e4879d1e7e393c7268177028246cc339819d0c8a190c35b80d104fe47341d290a281030204006842f07160334024902f00863cfc2dc8241047243fc83d912305fe202c868952b21450206088838b001a10bc040848b84f2448a040c00d085e0e2c066802d009240bc09380431e7e16142dc82230f921e7424590d1023e05dc09e819d08d6428c04a80812245122e066802d0b0a0034217838b00260124817812704461f048e380431e7e196caa283512522428c24590ff02ea09fc524448b8716003421780cd0026010c79f94f1047241ea235c27f01a10336006842f07160b7406682df1b1240bc093c2f522450336006842f0716049c16e80cd08d606ec0e089a1241111ae085945d2411049e137856321450336006842f071611ac066814f205d0336235800d085e0e2c093915905ba161479f803304461f1444387c90f3a1f0440c8771238e05dc2f08121229e044438285b9019a52e4044809901365274920848b2146127c271854904aa5d74144816d09521eb48a1907b07e648aa235c585001a10bc1c58f3f0066088c3e4879d05ba070c817819d0c51049e006842f07160b74235902f05f6049c79f85e3033a448c93b87c90f3a18a60bb81408bc75354088800d085e0e2c235902f04d20b740938f3f112e1f048e380cd0112026c851825706a21f1444387c90f3a206417d858509161524bae867523fe453c08f90d1093250f42548b20891716e429785270de2135c2f1841b0c4223ca093c10b205e199c24586470c92453c86881270e9252cc06890a3011209a444b87c1238e095c1a8943d246e0d1c1864127826a00740dd81c1024e2684891802b04f21bec9678b90891700f4a5a912288d7368c16e44498942122a1c5c2dd2886161400685b907164fa47ae934507fe08e48448241223204440339293077a46142ad846b08925d3c7ba92b922f515de092922488d7510c7ae804b047204444a09089216a019ca7f913d012a020405b4449a8863d7402582391282422485a913d00ce53fc31480b687174fa4088800d05ba1994235880311d6225c3e288870f8e22343e0877105f615dc02594430b7225bc37d91b32bde19cc2aa86450c861adc1c581770986132c7a3894124560f14a19930e87170bec44b87c7111a19cc35b88070f921e743e08771000205040ce80cd013611241c58d411a7e23ec98744499cce39947a690a8874b18246a5438b87e60f2c1e48449074a0e2c1c2496f912e1f243ce82fb00963cd489891ff236a09044a0811f21e255243308d93218523ae134826f04f204446db909e900700f42c28675091648a425091288f6f177caa5448b85f6161409086470cea122c44b88430bbe1eda332c46b05ba15dc33293e91db1199616e8577206a012c00680550cca0464019839b022225047fd9023012a519493b466585ba46142ad83bd0aee40d43328b2104723fc4119811100cd19961f9805500660034959903f0c8e128440187c12452408a2bbc04b1b450b760068433085e454c9f48f57001a10cc217915305ba10dc7ed811104724214235916304824444332857722ed1996025812b236a156c2af8dc725721e5c590864f28ba08ca2bbc00d086610bc8a982dd260a45f4323803300aa0fcc25088030f8248a489a42dd801a10bc2199153086e3f6c0259043268a4fa48da83e907fe3d5c2c8916302ee45f417d803122ee00342198585086e3f6c17d8f57022200f46dd8d4321be04d4332842f22a6012c2e9896f1dda0c6c16e894111d60d448588577215d3d3647d8d4a9b77003421986fb2269350e08f86492a69200e3b88843078e102c2434577a522200c1c241278a4251ea06ed25123ca0b62018c121006205dc25080dd0285003600681271fa6174c6dd910b27d224ea006c1271fa610fc8b685d31b760034ad6804d260a4c2c9f483e907fe45cc2ad85770abe3d34896915d0df649dc17b87c10f8e1dc4446954b22d246f495c81b9037e127cae4922b1dd6420a006c5d3024e3f4c6dd903b0b0a09ec9f48f4d02ee0034b1a9173112e0bec3e4879d02820694896400da07600348b493e91e9a00dc1f483ff04724574841839900aa3edc85582951a8645cc8d68659001e004c95995c90459350e0bb889705f6350a006d3e907663d341ff800c9f6f092c0478fb7026a0c6c332971e9f6f40ec86c96b1023e4d7a006c00d22b91c162a3870f0a5d0f9631b847c824f0f948a5843922da044438280d122963e3c81d803f0b06049c1d788170f9609a481d914b2dca44b2382c11107ca452c21c916d1f1e40ec0ce8705225935b61fc81771ad91c162c182f504f21c149c78f4d00ff0fa403f4f8f8092368e0e1814f824a053a093c3e907f2530c7a64125824e0494a5c4563822225021f2c04b268a46d49f483ff0ab6157c2b185911e9a45cc0888fb707ca05dc11c90831b460344a5c945d1f1d368e0bb8da287cb45cc8b686f90ba640ec8dd81b7037a1c7489682f704f249dc6038b910f8e0524061888d156a0f9433984c319c13ede0888fb72076070c8dc97569f6f04440bb8da302ee08e4841806701a252e47c7c269251a45a49598b210465368e17d819d028244b43cd87c724ed19d63e3888d0f9200f417d8647271619d2155c7451f1d085e10b82aa9b1b160cb4c453f83e214fa486c3f31219) (ReplayFast.packedGroup 6 0x54fc2ee83c1009e15c405a82af0b5e2ef42838c8509221db416e85ff2ad214743708347155a522460985232c6a2ca47c142dd85ba3eba248c2b5022a0cdc0c940e1894a044408a804f055e0ad4248856b18a62d745db8c5f26420384447456b800217742048b6b16be2cc4927932089230f042528111020e013c15782b5041e18ac4498899111e1fcc41f925318aa15ac5b58b5f149e2cc426192151a724cec9898b6316a22d941df822502da4fec248968d090a07ec7128a288ad702d47f08fab1f7209ac7cb43c198aa1294108804f055e0ad41e0951915e22b5457e8add1476511c2ee87552dbe37e4ada889915d2089441f84c31a724d5499d8af515ee10241df93fb2d1a1214b448e68878312940888115009e0abc15a82bb0bfe371449b856b15aa2bec56e9447078208e4ada456b894a24dc15d82b5022208446e285ff0eda013c157856b0ae2181c3168899107e172c2d78bbc8b9734e46cf8c848ae316bc635456b8c56226441f8c570ad62d7c7518b308ad744ec26bc2771fc1129615d84a51d022a3a252c2bb091e3a04564448f899602fa245c0771d86122c7ad82719e6a3eac1388efe891709f479a40e1a4a60382108c04f08e50386989936b044a09cc535404f809e11a44bf82b5055e038415d82110bfe123c08a819309160d2c1c98111041e510435290a111d25754643448f856a11a48d343e1841e1d1c1f0818b2d410846108848b88d22b6a108c20f256a013c0888115055e0ad415d834d069608447d5961d129e04c411789af0c4e1b145fc4211841e4ad43b0804f003a11a408382110d8a1c9434085cb0c3258cc856897e8423083c95a834b069a1d840278469020e044415782b5219a4bf410890a116824fac44d818b0c35084647487dd29f64cbc108873c881b0d340f043c19eb638c476188e904fa47421d2c5b10bba3d6a027c469056a469c08a82b5009e11a40838111055e083c1d28abb0326428416e8ebb22e2245a1d2c115056a064c027811107170d2c75d404f88d2044408a82b5057658744a785ff29061d840278573154606e4998923e83730c4c35293ea81c3038415a84692dda044408a829305ba06e45fa42dd868e3aea149c115056a064a070c2b5055e11a4b768111022a083c15d8fab0bfe03843b092b52b8e3794a31907e83730ad415784692dda041c0888115041e428416e82b5055e23a41c981070222083c29d85710526186c2068c270372432a16ed0a10e824cbc30a8d9722e23aea149c39308d2041c0888115056a083c15d84590a76226c4b9834b0d8a26bcb63909283d7073427e8daf031e07ac9b892f522de0aec23995190bfe42844da889b24821fe469e86ee82870b7c1078fa9113504f63048292824f056c11380d700e21a4c3c8878d0fe6494c18c8731052504763aa94aa823722348d940cd8636067a049c00d087e00040668591260a024c08d9163289246b47a3800f002605dc47c9161024208e412087d52102441416f82e917e600ba08dc1990001033600680010332000421f811b019a024c08e806f22c64c2cb559161024e484c11c883b05be3d142729080824f191c3e3888d236644a208ec19921223d1a066c43f0002033408e85810cea53d208ec1991e8e458c8b096ab28910336066843f000205dc0cc916322c21384a3d8a73023e00ba08dc19922cd03366af8001033244a2049c19920690206b5591b50022004c47b40318b0a213442187cb113a1edc111400d800200347b8803101024c140668fe2810306647e6858527d2020402a8ec2810306647e6808108124fa498595ad1d8615741f4803304461f048e38771078e48ac1e584470aa617ac2138f970112051c12a4081893e12847eb87b32571003600093e91d8600f42c285d304823eb400688230f96249404982691dbe52ea006c585000206647e693e91d8601541f98177007a174c00685950aaa166c7c28081078e127c2508fd709323e7c174811f02361f9c162830f02861e6c3e3822f04460a54a5d411b8f321782040c1991f9a166c7c293e91d8609047d6803d0812111c1e085eb2976051c04087c10127225c1118fe305be0ba42c88f9f236a196c00994f0810317ac7cb81991f9a166c7c285550b2a154c8e3884304aa002c0448427084a15742b584d7236a0ed4247800f00263f5c11995c9256500361f9817700aa00f41cc85851af235ec2e9800d0796111c24f84a1094a17ac7eb94bb1f2e12642dd8f9f05d2047c11187810f821f2406c80930f3a4f440ff813c801b015443c4001801a10dc0408001006309e47dc4001801a10bc21b80811f8e0b742c285b9073600047b895ad260a4c2c9f483ff1fc6156c2af8ec31f9a00cc1208fad00621f043e391c70fce2234066811b1f3e192443b859b1f0a3ee437d8e9b2a963e5c7eb92b92b920a54117411b82520bf4a788924819b0bdc7dc4031a4523ee2000c0011fc646b4b1a93e9001e004c1f483ff1d863f34120956b1f5a03347eb803105be0ba45f98f9e819b58d4a4e92412b92138c1c99380800335e46bd82fb112e19d43e087c91fae20643ce885702364fa4761817723fe0004005811d023e3e7c24c947b093e135c20d8447019a133c3c0820715b103361f483f3127a3f32040c111019a00b4006842f071601248178127091602048ac80432246161411187c5110e)) (q (ReplayFast.packedGroup 6 0x111c7fc81eb085e1de23d6cfeb0476408a3cdc26f29791e66528807716b91e0607182928eab408c3aa824320191d560ab8ecf0f02470c3aa478182ae4c5c767476d822a26623aac39f022a073a3a4c5c31e911cd602782bc855f26e439a82af122512aeb9084ab15a91c165128a210bb2282a35bc04b2eb91a4e93e806a8cef00048ab46658b86212a321c5bb181d18a6384870f13390db61b68fe88c4f09e41358ffc8c370d2c1164117822e54ca262c4c5204a3dcc0d590448c2b0e446a745e3811e07e22e6c9ff00ea01dc4de42ed8df609cc17644ef886e13ba2e5d6d9255115c6229924a8ad710dc90842ed86a60bb2283cd5b1e110bb696582ec89df09f42dc809124ea222cb3544c5898a06a40d28fdc898b3eec0d39136897f43140d28fa0894b12940d481a71f711296bcc9134891f06947ee86fb1fbd122e0ae971a87c3082c0e243df8df6160433b43a588da47a21c5c06124150c3e1f494af22390abe88f91208527170ca874291822a09c68f8906a84230fa4042420f822a24820f5c5d32ac209cc13e8f6283b30e3ca188d1e82870c849d2411784f23dfa083c37f15a9038672f87de809f0abc15a820f05760454083804f08de11940708117290617fcabe876103b20a4c29d85cd057658742ff80e30bfa035455190cf0285076602782af022a044408b81d91f56101c6f295c683b3013c15a82bb022e17fc3b082af08ca55f4b0e80e129063eac2378107022204542c7894b0326173406a8aa30b7e2a1472390cf2b8e050e25f96af264a06d208bc04f08de044408a82b5022e0ffc0c981432efa3aea0a1c143056a2dc20a1c111020e038415a8115009e045c0c983930b9a0ffc232846f055e083c0a181d90696569c8678f87096a51043648011132a55c449296d3234a034e21b80d283b3064c1a795c9097d050e08880e1056a04540278117032611bc1c58ebb2b92131208bc29301c2013c237811702860d2c8cb804f08de0ad408b829302860d2c10d929c82870a4c08b8111020e03841c985cd009e119408a82af056a083c15d8d2d2b7a3aec82a8b42822f044408380e1052617340278465022a0abc15a820f080e3794ab89549124a10f421f827d2b2a3fb456a82f525ea07140c789b481c3013c232846f055e0aec08b821101c2334c5ec8ac305260d1c9fc8c2e81c3045415a81430422045c35a81d9009e119423782af04e203842ee8bc303d641b2070c117055e013c237846503b2084413896df111e03845e84271983230745d886072642037c44c888f107e494c69c8291185a092c12695151819084608b818b899202fa08bc1d9009e119423782af041e0aec08b840d154229945548ac51592177406f87591bf229e41648347256a2a0c4598acc822f0764027846508de044415782bb03160c3c16483472ad209c41d28a23040a0f7c2a2886b10e2494c44a811717ba335ca8d8c4e822f045c108854119790e966838bdb1a1622cc6264271868e07820c5c04f08ca11bc15782b50576062c1388b9d081a341c5ed8c3119aa342c06f953c84e3062c0ec804f08ca11bc157820f057619a4ab48cb71a0e2f6c6188cd5066e17740ad822701be4c4c6fc87df0e46397a0c5c04f08de044413883a507be55a427e818b1946143458e418b809e11bc08881cd0316337a1efc4fd19da24741e0d12f12a50e96ae7892327cd09c60ec804f08ca0abc15d840d040a09c41088bdd1866335c0ad8339044e4c4c3ef87e30fe621cc18c87230a8909c665d8bc71932306c93c80df2656347a108c5dd022e4c7a0f5c0e1111d0766027846f056a10348f44143868e064a070d2530fe24852027c21101c2078408385cd028609c4157820f01c21d9c15d804f020e0d2c6968111022a0ad444d83a507164cc40ec8fab03d638720ecc34b0ece0abc15a820f057607641178dd72b610e965a48401273507661a58111022a0abc15a83df03b10b7616e972727390b7613c827b1d6d076656a94c9259229220a1c271055e083c07087670576013c083834b1a5a044408a82b502863eac0ec8ebb17f22d020a1c271055e083c07087670576013c083834b1a5a044408a82b505ba08bc116800f02862d04b0e838a85bb2fe43134271856a0aec16e8bcb01c20abc1a58115045608bcab88dc5078209c216ec20f055e0444070876706960b7415a804f074a0f041f08b5f1662469c5a88efd1336398c5ae43e1856a044408a83df87163eacae343c181c20ad415d85b107fa0f0400b8b7887830ad4088811507163eac46043a581c2083c15781110ece0d2c16e81070b9a0aec0278d2d04e2401c15a80e1022204545a086271f560e2a138c2b501c20abc10787670576013c083834b1a5a09c4aa0801707c2401c5a142dda91208b46eb96f3290a0732138c0e10ece013c0838111022a0abc15a820f057609c47d5961d266238741ef84ef1fa109c60708111022a0ad41c581e084231034070c04f0222045410884a501c20b741e08507091e122c2ee862b04e201dc2b58aa884e33b0c13883a48917044408a848b154115ae44c883f07e64cea247c48f01c1141e0888115055e0ad428382bb14ca2f1c03b8ec3074a02d42ff951915c1141e15784918996298a1e0c2b524c50b7607085b10949038625280e105760ad45b485af2e860aec07084a5056a2da408881150422) (q (ReplayFast.packedGroup 6 0x93c40684db10320bdcafc8e268d5b0a1408886ac906314d429995191d56338a404c5350a664192356c63d0d5a02ac2e9903d0bfe1ccc29a81d703c61c9c29995191d56340c9398a2c8d5b18f4a3085ff0d5a0342248c3ed28a5107e31e849084af18f4484421190624c5c1088ea9083e3a0c12b8d49022a01e43c0441f9d4a20246c083e904223aa41228d490806107c7378deb28a647042de4873a3de16f2404c3e904223aa44048e55238620c612b8d489013162c15c48018a7214cc15d846d08c601e45c147a780761c8e2c194ec87df14e429b805507de0f1a2cdc42f2bfd095e1228ea484233a941228d49022a35241088d8104f6095c72a843d1c723a942cd96e5047601f46b18dce8b371f043e48819102a57e46888e8307d20fb41388e6e84af3a942028dfd0476373a108c21127d23952108c10b0e46166c741809d042210e474e9757025e38e403e8e912dca1f0442195f68423166c741809d20d639bc021810b23961c8c13f8e391bd608442dd80410b0a14e429b83ad268235cc4068373238e1dc412b8007078d166e021810b0a7214d429b85b9085e104c41388191036203468883e92b9647e4737805100be0f342cd8dce8e4709e471c470188ca01e2318d18901a2367c45c45ab855a32ca070c0e1117d14364aa832f1eb113fe236808489bb44ec6df90b28973131c25c8aaa86c70d8c34180f929c5124608882851ed911fe91e8565247a4cd4bb3444d998a34e46724415807a4784111440188020fdc472440188020fcc1f88f3e88033cec8a142c190e62252039c07314c61244160833f06722eb49c68bae858312443b38073066e07dc5eb833714c6124456f833f06722eb45d782c9176a4a0c5e8880102fb0afc496407380e62f44531817d098e2eea0bec17d178106b61bd810e82fb01cc5e884910ece298c02789eb035a2b7cae7820b175a05f45eb950b069610545d78bcf00e2056c27f840117a60adc59b80b3235203ec39187910fe60c5c15f82c127b62ed2200c07317a212443b3820b009e05f45eb8415179e13fc531950b06962ebc0ad89eb00e2236c56988ab097a03640558139179a2f244ca963c82fb01cc5e8804f13d6298c10184910ea6142c2a2886f10e21e8c3c98071235612f492180ff01562f345e481dd2c7a05f409c8994835b01cc5e88a630922013c4f5850d016206b45d6968b17ae1d4c8d541ad809e27ac0398bd114c606b40388baa835b298c02789eb0a1a080c3c787930f5621c42d59279035a2cda039ca630922013c4f5821300e610045eb86692a322eb456f8bc1027614c477e84fd089a2f3a200c073009e27ac06c8a6308022eec3d9878f0f5620c42488a63009e27ac29884fd088e2f0423b82b7166e468c2058bcf0ad22b7c2d595051759100602789eb01b2298c2368bc117a61d446554073979201cc5e041ad856e2f4a039c04f13d611845dd8a6300e6119c5e981ad17ae10042608bcc835b14c427e821314c6124402789eb0cd2546477e8bad15be2f3c09d8bab03061e3c3d581ac880314c427e804f13d6298c03984910ea2176423f8adf17561e5444c932d080111fe2ec853109fa12442b48bcf0dae1004404847e88031d4445d87010cce100223fc4910d4a013c4f58a6300e6080c3d387950f6603ec0ed81dd016613740be8b3708fe04e431848c1a30a101a248c8c1092224642368bd091832f4c53188c112322f42460c491118211845e448c1809e27acbad8bd489232f542488bba91670cc458048a98e7a1b84b8448799806376c67841678d4a187492483cf230e059c54d9652862b21e418a4895a0c640b45d14237846e090c843488b856e28f243cc23704863e12439c8731d5e10f418a4873846e090c7c2843d210d21ae5288b7b2e96276a420cf6104763dc241fc297277520ee14e959a901725fc55784c119b5200e20281928feb06dcaf681bd00a51f76178902e8fab0dc408747b7980a27bc4f847b384064d1a3d6c13125b91d5616b942b0dc6006c39e86db23a51bbea4280f31f511a2e2e28fab00f21802335c9212965186e09d810e8c07082c06486028acf19fc343857286632a5c09d8bf085a7004c16983308833114ca7242c38fc21fd20f5c2f5007a53820e7c2e31af9055e377868c821f043c0e741558096472a087c06327d2406a031c1571d9e1eb402f8755204a018c13d826f1ed204047fc4063a04607ac80e83ed02ae3b3c3d6804100be1d548128583009e018c2b2810f075a4d0440688171022090c40c878b110e403416182951242040413394151ed20c6cb2088a902aa10a480f41558b7236346a380b90122189420c815526cd0b0e81181eb203a0fb4031810f048640343aa90250b0601041d6880d238e4d0416f85670ab6165c0ab8ecf0f5a0e5c7fc85bb1ae61bc43c2866b00fa1a2c6988ff902ae3b3c3d6805f0eaa40947b488490512186a087c1571d9e1eb43aa9025087a34c47b44063a04607ac80e859707da055c76787ad0082017c0278755204a0074999806305120a547fc8779203e0b0c21c843d20423da4021809d108243bc0878f9285871d5481285bb0082408c0ab8ecf0f5a017c2c18397075a4d044068243238e1e14806825329fe0b0c7ff47798b0610bca4c88ae83d7055c76787ad009e1d5481285a51bca100c22595cb29b2589c144901f0086) (ReplayFast.packedGroup 6 0x14dc299827b0172484c8d885e50cde4df426648638a6e14cc65440598a7214dc02c4853886e10f47204711a8423972041c0370422020c7358ea10d5b14dc29983f10e21020e01b86ad1ca6214c0418d4490a700dc35ec2451d410a4e1fc9610828300dc0a082931ca61ab601d80370422163e1278ea0852700dc356414187d2084429c85370a6605041ff84050d7a0a4c35c84cd109e214c3b8881910c6514c76087490b1d0a4e29c85371cce350402a83c7103e207443288291d820a4c3a4c43f2c151af629c85370d7a207c3a488eb1ccd1d2629b85330d72514c26696031cb91af629b85330eea2154b0784cd0d723a2233acd37048a3a222c7ce5901023982149c293048a3a52149c081048a39ea0a0c2110b0219d413483e90a7214d429b85330b1e393c01d8141052610f439182b91cce20344088e7b0ee2221c1e2855322aa3a5427087490ce1163e108858f04220fa429b8533048a34ac20187111c7919d635e80370cea394c356c4051d4209146a246758d7a0fa410885390a6e19d444f8e4f080a399c6a08055078e207c40e877510523b0473d960f1d120204356843f1d2922ae29b85332bfa36a244fc3ff1c9d19d633a83ff04221af435c83e90a7214d429b8533099a213c40c88431d82583c7208e4508a651643568dd9087e09d472484e1170119d610886bd0d720fa429c85370a6619d471e84cd109e20644218ec12c1e396472e80810d5a10fc73046758d720fa429b85330ce91af6108803b049e1af23a4c461195d1af601b86ad087a3a82356c5330ce2118464f46718a723242149c14107d208442c382b9007600dc29c8535131619c44098ea11cf6219421e960b08a60a4c74a46718422163e01d824e8527138464a414187d2084401d9611049e3a2201bc2110d5a050401b82930b1e18f41f48671073e357429b853301c61a642fe8d550d7a170c2668d6f109e20642de46718a7214cc23784651985163e0a080370b1e1d24300c5390a660aec400846308da325c0598a188b1f084414986010b0e00dc1f482b90076389c4c588170f960942149c58f006e0fa40a086ad04220ffc3388293115519c61ff858f07d214e429a85370a6623946b48e6701221ae4266884f10a2206444f85bd083637742ab868b0de219c2472c58f289214e429b88e528a623ae1e380551a81239640f881d10aa20a42de88e51bce18f434c48e58a6e14cc35c84cc915714dc2998e7b1cb21c4635c8675a09e514a323cdd90b7a3902300c6ad1aca00dc0a082110a72393c35c860108de1184a48839f0d9e2e1458880b51931180601b81410a6618041cf86cf173e28c40598cb68c0300dc0a085390a660aec23285ff12a24be466a457b822a345201bc57b26621ab410880370c02161c1e88d75085a35ec29b85330d720fdc2668d6b1695180629a85331aca392421a95f91056219428a81ab1c3d00de0a082110d5a4cc42bd80e30cea00dc32387111aca1804423c3f11c9d18063008dd90b7a209c40d8831a8a6393a300cfab0b8a1ddc41886008e23191c071858711560fac38885bd11e63552388c5390a6e209c40c881b101a13641e346479c7a22ac6b4403782821c4407186330af600dc99886ad04222394a1b86471c8a583c42388290b7a23cc6ec464782821c44071863304221ab499880370af62394a1b92c50b4222ac6b8960f0c8e211c378882926da16f47ca8d5491cb36544558d4c8e2318e438885fe8c6718cc936464784221ab4323960f108622743388d7a8f030184958457b8cea08443568d6f2662390401d824f1cf500de998867502821ab410888e511d600dc2bd8e41049f14dc299824e8af7084435681410cea4cc4472857b11d60f4447b87c70f0123de47588e50af60f4404885390a6a223447b882f0836155c70f82f9288923de2bd83d110b123ce31e951091d723946b2803f0af623ac40994b091d718f444685ff0de2358417c86b90ce523966bd8e7b1c9e22ae2c383d090eb1ae41fb84cc90e7583c42688598f961e061288e1e8ceb05043c044d18a7214d42998b8108ce2e5a1e8c4312bf220946a9427187da0fec73082711a750bce1f6898b0503485ca29424f87ee41344c54141856a01e413486ad04220a0499881411aaa35946b0863d05ee21d423b87c110324e3c2de83eb1ade114c6b4414184220ad403c933104d2050470f863d004e381c179938f07ee38ba0a0c211056a1ab41278079266200e42c4828104d20bdc12887c9102a0f4431e847708fa009c18684d110e6354c7098d9d0d7a0502268c54905ee170c28d8453038a13446ca88e51b3113460d28ae287a309443e488150f82210c17b8039050201e4134960f09a24e3c62883f707d635041e88e6689a321cc6238e44828314dc29981a502f2134442c81408bc7162433a424f80f21ab410888eb26620a041278d65007221ca127c269050218f4013824f0bc622ac0d58d6f05ee579a127cd751cee10c412748eb80f209a43568211266218f423b802708a623ac51c8e4911ca3982475c63d004e0a0413485e3115606ac6b28d6905ee23961f5938e9157387c6b08e0708765bf22f1c8ab1c3e35846ea85870876178a455c5350a661bf428b88670f9621d617b8251107a359226dc7cb10cd093e01c8873049e39dc6f184db1c5921ce6ec8e411c3e136e4398874849f)))) (q (q (ReplayFast.packedGroup 6 0xfe40bb8055899e21544099266806b00c4b1a944b07fe345401b8d688063020c018803527d235ec1228d14806b00d4018804b04224fa41db83ff0e92015403fc037048a399a01bc5370a6605dc1f98881018d00d601893e900fe1dc4ad683e907fe00d4b128d40806b00c403f87712b5a0ffc1f480370422031c73580351ccd031e29c8537030900d629b85330d7200d43e48857099901fe3e0803127d200dc10895ad07fe015401a86bc80ab35043568d2e806b49dc1228e2e8063075409a8031006e084402a8035018e0a4c1d8807f079a39fc21682f2879b012401b82110a6a14cc8e58e5b04d2067471986fd05ee145c26d883c876300c402a81d5006a031c09a8293009200dc1088e9905ce39dc8e582691c5a0bdcbc442f38422161c1d8881310ca00dc29a853300fe144c37e8e32852700c402a81d5006a08441e880370422369403f8dac80ab04d40188083006e084429a85331aca394c72486f905e6390402a87c110c2145c0ce8e5b01a23654134889680ab020c6b28211006e394c0188e4905e6390437c81350a6a14cc1498517033a396c0688d9500aa09a42bd88a48527084401b8e5303aa219c3e5961480ab08443b880371ca600c472482f31c821be40ea85390a6a14cc6ca80551c7a114c6618cc1114e331a02ac5390a6e01541e6855505f647520eac135003a00c40418037042214d429982931aca394c7248d2b0df20bcc72090bd21de09a40ce81d50a2e36542bd886685e710ccafa41d58a6a14cc0ce81b7037a145c4d088611032210c0f6960f03aa3912176c05d00b638ea149c293026a0074018803704220bb474c8d3b05e6369402082e71cee027472d81b7037a1c74716869f0df60bdc0a48c0685e700dc0188e99042200fc1738e77013a41ac73082f31d2915ee3e5889685db00dc10882ed0082163a176c211008201fa149c0310082031a09ac1350222020c2bd41358062020c09a829280ff161c03f4135806a04d2149c1111ac904d608880c78422161c04180371afe35d403fc4390dd2582a018c533006201fc09a8d95018e042c6958177155e14e42348aa4818f031c01880d104d2084403f81351b2a14dc29988970f821f2440c885703da52cc6958177099e093e1fe8e4e83db027404d8646826b04d47388030826b084401b807f1ca616040188e452c1e210c44e81351b2a387c37d954b05be362209ac21100fe3914b078843113a00dc7298d671c3d031e03f8211006e394c2c080310a6a070c6ca8e1f0df60be40638e450f725982063c07f042200c470f81c31b2a00dc72982f9033a093c0f68dd905da37cc06480c3018e00740dd81c1025e04d4720802b0b7a019c02988271b7a38f440d805883db0be437d85390a6a00f491481ed0f821f243e38e4510321e744468bff028a46cc720800b29e5093e108803700fe394c70f86fb049e09cc1498dd8849f093ca8c8b90852700c40888211006e01fc7298e1f0df6070c6ca819d01365cec13c81ed049e39142a38630849f14d42998b970a422e820a6c27f29a901fe03f8031042205341278049038639c46c482df05264c9c13497891a6e19843c0938e852734cc73980350525093e1278711806a00fc68c424f8422093c3c0898b1026215445587111a311e061fc8d408e23084401f824f1a8105361088037029a00d41fc83d105ce5844b0b414d806e351402082e680ff00c4085807f0062042c0218711038659ec092814d04d20b7c9c747118e2200dc6d687811b3a166c4128a988f030844018809d20d61d266cc86ad1b511c461088031006e00fcb08824f1d423a24173812f1cf500c604182111aca00c46a6803f049e35ea1e8c5370a6631440bb83f91b050b9e2cd88251c5100c604180371afe00c46b883d11ade16e4217859b1032221417340318082020c01b8d7f04225824b07803105ee3582330d60f108a214429b853310e90f460418d610a6a14cc2708bff048e536c7ea8d550cc235644d583530a8e3122173c083006e35fc10894c11ac1050608490ee810708440a080830b020b9c01d843d2c120f4438888591ce51c4617382110106160421e83d10282207c3a487111b3a31542c083d107f20fac69987811cb11d2601d8581087a0ec440988650e92205c3e582511c59207e1088083103e0b9a388c5350e21207e01d8581087a0ec447288168e23138464e42e78e220b9c41580830282084440f95ad10e636943a488670f96094408748738422020c41582e702821c4440f95ad113e21cc0cc8e610d5a3a52439c08310e60842472c7cb29e9227e73b8d9d10e71d2426d94f4903f14dc29995ad010236749d094f51cf634cc3e488570d720ff4266471185ce20ac041814104221c44739960f109a1f2cad694f51b391c461738083028208440cc881f0a6e4e841d98e890e2234da40fc823103e1f2c3ba960f29ea56b46d048598a7214dc64d8c551922114cb2993d685cf20ac72080830282084442c843f1c9221cc72284e105ce51ec6f942e784220504041882b1c8221644398e45087e39245ff8dd905ce387a439c0392c1e00c417b8e1e90b321644398e4490b3227c724960b10b2219a44fc7330a6a075c0f187270a6613843388caf18b211a42338a0d26fa32c2415c211010614e4760882b1032221442a882f0f961e2c21b85b90b021ccc0eb81e30e4e) (q (ReplayFast.packedGroup 6 0xc403f83a71a260c0432d91cf121e003c0088045047a1a9c1fd86910dc61d6c9c485c708aa109a1fdc0310b1a3a841fd8d44847b0fa418093d901b616346cd8e10818f0fa4018807f074e031c00a843d047910669fd8cf687e314e429a853723ca332211ec0311a26473c11e83ef87de004448743ef8602196c8e792b90d6205b41f7845309690fbe239824f884e3b4c2e3423d8a7214d4a078765192a04d622993fa818f0fa418091cf29ba4724022840123ca106205cc0072c0d01fe05c807f00620fa4b1a40b99c9e031c724807f07d200541fe83f11a5638f409a80390172394c1f7823d0836390211ec45326b211cc8f882bb24c208c205cc3e90a2602e209ac07f07e238f41fe8d2b018e0fa400a85391c1a04d44308819049e394c7608e411b8208f46de424fab02018472483e900621634127870d0e0e17cc00e8ba924ba1cf456b8453094e16dc72094a51c89093eac083e90062155431c824e826b01fc1fe8d2b07e238f4ac083e9006204d428c85f30c72155209ac0c71c920054729843f026a387a28cc07f07fa34ac1f88e3d018e146400a4555ab724c8c36845199c920fa401885350a66093c378870d1c3e2ea40d584530b1e1462127c0310b1a0fa4a1d9497292a3904a279057086a5b1a063c07f07d200c40638e530e26093ca4b82311c9e0ff41f88d2b1c7a513c2d390570be1093e063863d1ca5031e03f80150aaa161c1278d2b07d20a4406345878c4214e472088531d8216e440c88851c9e15e470f827d0bc9155603f8555049e34ac1f491f28173390442980b88aab01fc00a85870aaa387a05cc5391d822064442882f0f161ccc0eb81e30e4e161413d80b926fa48422aac5391c823b0441787cb10a609f401c8585044615541bf91b08b0f114c063c8471c7901fe018807f0b0e172423284630c8e15ec0638e528af71c4c5f140c7802a01fc06385870af616842de85c908c6191c33085350a66338c67585212e0d19862998c9e8c8f01fc2bd8587002a031c0e685a08b9358a42dec015018e01fc2c3857b0b4214e429a846108da54643738e53038e333c64a85d919a116866ca85390b7a1184237846d0b92168457f45c98a7214d42d089cd16162c3c0598ad500f2394c21f85d91c92147458945bd8a7214cc2de85a1161916f629985bd0b422c122dec465003a118c01885350a66168459289d1164e02cc56a87011ca610fc42985d91c92115420e84e716561c3c39e86eb1c3e53ac17a8ae68af7161c00a85370a6615ec2de8b2312a2119465480b1144d16f629c853708de11845848c930162285a2bdc58700fe14e429a85370af616f4230851f199116f629a85370a6633dc4a8852108ca118c6548cfd17c658ac67c457b80fe031c2bd8e48838f147c0c7820d038d161e2c380c700fe005429c85bd0c8e17246ca85a115dd191e2348c628b93280c0588af28b7b161c299807f018e365400a8af90b43069470f4587818e01fc6ca85330b0e31cc29c85350a3e319c545846902ee58ea2c3c07f002a14e42998e490b0e168463484531c8210d462d45a180fe392406380150a7214d410681c7031e319c2298c590b1f10d4720458780fe39240638015006214e429a85872a3208340e381f1031e319c2338c59186e10fc7294587818e14d42998c83031e082c0e3457b89fa073203fc0c700fd1556afc91df289901fe2aa80310b2251242bd83ff002a01fc1ff80310b2251246a08d2f28a6208c3e58d290b0309dc17a8daa8af734641228da88aab58d401845178a7214d42998c6718d2147c6298af101620ad450045139b82133611d8dbc883710d4afc882f0f161d3470f43ef84ee387a1f6c58d100237d21dcc3ff07710f469828e3c826b14d429981ab0dfe1462063c0c71c9e04d40c2c2451a5504d6727823b1ac636f2063d305006100d6a2980c71a81005601880351a9a00549828d64802b0fbc6b481851aea0fb400a8d71006a353401885350a6e14cc09a84031af63454462880d1026210c42a94d3099a356435a8301239e1a340a891e50b91061601a8d4d006200546b883ef1ad20e9c29c85350a6e14cc2c58041030a34541fc83af101a204c40c884310aa534c2438489099a35642ab800b0d6a0c04689841b0d1a054437193e30d7635ba00ac3ef1ad20e9c00e8041002a35d41e88819030a203468a83f924cd005601a8d4d006200541818d5d07de35a41f681350482100c68a4015806200d46a683ef1ad214d429b8533002a4dd40a8802d008a067468a858b07f20ebc40688131032215443283d1099a35d435a85170de21a321f7c3ef09b71dc440683eb24cd0fbe01a8d4d00b20fbc6a88d631a290fb61fb8d7a87a300d46a68031270a1964a0b84a729b6138c6b7859b0b7a35fc6aa858d0e262c0c31c936e879b194c091969c876300c42c6863d28750bce1fb82938afa0eba140c3f70afa584cafb41358a720a0201ac1351aea14e429b8533006a359401f8d7b0afa0fdc1d78057102635a442a84cf02ee3454201828198aa318c21684531add04d601a8d65007e04d468a81851ad235ec108c3ed00af0a0402b41859aca560420185390a6606146bf82e71ade112c22985a11986075624685470e7906166b280310a7214dc29987131af60fdc6318c6f18e60a0c2a38467004e415cadc4135806a3594041c5370a66) (ReplayFast.packedGroup 6 0x11b4465931b0af60fa4225807f002a0eacb02843d1a89031e01880630152015c2a480b9004e005403f803b1b3239741408e66817313843c19474816b0fdc62a40a98a62015a031c01500c60a0c05495f910322034728807e8153018c141802700fe005429a85331cee36740d3851510ca204c728406380ae018c28e84fd00fe005405484312bf220644068935002a01fc2188057007600c433387330e5a14e41738c91194a58e42338ca08153015c031851d004e071c27e807f002a00c4333872d0a72075c0f187271b3a02a473f843d1602324465281a508ce1184234870329de1c1445d83f92a1102a602b80630a3a01fc29c86e701520fc463140a980ae018c28e80310b1a009c6ce807f074e14dc23394950462506470986a51319018e02b807f002a00c429c85350a6e031c218843d1cfe16343898cd9198208f4a4a86a52831015e29a853319c614cc64f8135002a14cc05880570576287a02bc015026a02d403f843d00c6009c02b8473017202a46d681a51c6502a61f6803080af005409a807f087a02a402b80b9802a01fc21880271b3a0694713405780c6009c03f8031083a114c42580568153005403f843d00c600c4054841d08a6212c05c40a9802a01fc21e8431015200c473f87130a5d015e6d68e6b00ae3a8209ac0a90a662c62031c0a900fe00542998063057604d4231827103562c1412d8af884e3005405482bb026a118c03f8533141e281c12dc43b050609c474a41ab802a14cc0588c9e826b14e42998b0d192e02c450c40638a66018c1348c9f00620a0c29183fa80c702a42998b1900c658a42328027002a14cc0d58135153a316c12d81a7022a01dc68c425b835638b209ac07f002a10ec716406380c602a400a853308fa093c03c83fb026a2c12127d77316ed018e054801500fe14cc21e8b050356018c0d38e2c80c7009c031807e8357009c00a81a50356369209ac027002a36b40d38e988153009c0e69629006202a438980eb006202a4b148027026a08f438994d108f908f6389858d057618e43088d1d2ac604b419740a9ac5214cc054847500fe00542998431087a39fc2298e6b07d631ca05cc3eb1cd502a629a853319c658a4231846507d213f40ce807f002a00c433387330e5a14dc299852101520ec46548cb519720f3c05c8e7f2c7215f415c40b9802a01fc01d85390a6e160c39185db0572203474580b91cb102a6290962908c60fa427e819d004e005403f803b0a7214dc299845309c202a42c1843d0e462e7440682690ee23a2c00383c71b320eac72e40a9804e01fc01886670e661cb439385331b5a39ac02b8ceb0ffe33ba013c07f002a00c429c8533004e08f420d8431087a0a0c73f89390b1a1c4c6fd852f2532389c0548473187e1a2c1a98de0815308f4013841b050600c400a807f086210f473f871328ce14bc20c80a9026903ae232846317c502a600e858d015213ec1ec8ec681531c4c2c6801d0bde1a9432c84e3284e1754075830326221cf4a3789af0152096c1274475ad8e316a075c1f501de03ac22d95ed2b8a1a3220dc23d0cc1106629a8533047a338a141c07f002a10c421d8e76847b009c141846108da11bc1d885310a7214d464a823d00610ec603f8015006210c421e843b1cfe15ec73b4283804e01fc00a83b1086210f421d8e7f1cee389c14183f187ee39ea141c0310e26009c14189391bf6163400a85370a2e119cb25936f0b4e50648eb8de10d4a0d4c61d43b1818e00c4298823d8a3e0ec2063c5351939009e29a80c7004e0fec64e823d18ae08f401883b182a20c0c94142cf9da6500c0a8423d818e009c1fd85390a66325c2298455018e009c1fd886300fe0e9c0188533047a505c16789831eb21a948ce804511be100462d423d88a6031c01383fb10c614d429984af09621cfc0f784f719c5009e01885c3049e163406380270cb24ae4a0b84eb09da007437584550d3a4f4c93694a10022120489c40278062170c12780c7047a009c23187010a45093e2c6870d0c7217e2013c031018e08f422a8027026a170c2c683b10e0e0074375423d8b8616344bb969a804f00c403f83a708ce11a429180271115031e01894dd047a0fc42308467049e1994063424f802a01fc21e8858818f00c4a6e80c7049d0fc629b853319b608f4229845500625374063807f002a5afcb29873908ea093c21e8f58847b031c01894dd07e208f42f585392d7e594c32a948b21420a1c5bf43f1847a123427484190a92151c1f887831faa110a20cc03100fe005429c853308e6325c21e824f0e26170c300964a87e313a4246807f002a14e42a485470a3a014c76886e7049e0fbe21e8c90849f005403f803b1d1a380c75083cd261a0bca11ec5390a6e32fa09ac5370a66336a063c0310a6e14cc8e783011a26031c09a94dd2392004411e824f08a611849fd8cda849f13a421385eb26c508f601894dd0a7214dc11e91e518c908f601894dd0a6a14dc299845327f631ec63e851f02a104d601891cf1a26031c29a8537047a093ca0783f1026a31ea127c3ef006108f601891cf1a26243c00883010cb608f495c86b10832093c01891cf1a26243c0088301047a106482f935907f614e42998c96883300c48e7865b1a2608f4acf92b887f701fc00a843d08763a6211ec5350a6e14cca0783f108a6118420c40c7818e))) (q (ReplayFast.packedGroup 6 0x5b8c1894069899226ca01ac47308b618f43b182bb128a29040688fa3004e0ac4b94839106b65d147d9853b04ba01a42499549006a23d46304069a83600d4b758063822e0fe47804035906612749cd82e30a0d009e15d8683056e187c15d8681003a19ec34e87630c7a00d4362861900c60adc34193250dc25d9cb79806b08da1ed446080270b4a01a2035c2bb003a1a743b1863d0c32018c36994cf2de6476403585a50a6201fe79e91a680d71b84b7984011cfa14c44bf4069aa923bb44aa833305ea242a01ad2950069018e6988fa31c2d00de02480ce806b18f43b186810576007433d869d0e7a1df4a8580350ba209fc04d8db7279e5d8201ac2bb260e43bcbb04031848a3b3200ac16f194d001629d889a8007001400180311a8100160018005017200fc00a82f3006a205c0bb87cb082e351402b8d28806b001405c803f0a6e14cc1fb8d8305e5000e00a80090172000c01a83f71ccd00d600180050172005493388170f96105c71180571cd500c60028083017100260858fa2800b000c00a8031000a00246ca8d990b22009e1ff91d88013001400a8009037a46e400a81bd004e00dc0184009800a005405580310a6a075c01a809d0132026c8dc81c30182002406184f5260a07b47208dd91c3e20bc13587d909a22dd440489e317362e6417288ae806b009c0188035006f0ee40188015009246f401b8e4505be0c041818df31c1a009c00a80490246194c1e6884d0fde0b14188812500d636f201bc103002900d60138015009200c429c8533038600743fa8fa908b60b3c661402780060f4401840098062196495c8003002a26b425483d0800b000c00a8031000a196400480492572009c01a8063135a00dc2548e2280c7005401886592572007409580490056521401a8e71237a152c3fa8739233900de00a80310cb24ae402480030a72027404d890f135a12a47388df71cc2377472c842d118500d610691bc804f00540248035004e06f48de4035802a0074095804911c658a2013c0150092009c0db91bc804f005401886592572007402480030a6607ec0b584a90aea1bb47858ddd1c4609ac5c54009802a04440028015001234641fc8027006a01546d6806309fa00dc03f4063802a009c01a80551b5a11846d284390ce1015603c96a4806b009c0048d19000636641d380150a7214cc66680351b5a0e7c03c81051b1e03440bd8eab01d62a9a01ad6290006366429b853308a60f3c6ce842f1951009e01a8adb001234641fc80270a72318c0018d99074e005422984671b3a120c6d68037916220942cd4035801234641fc8a87001234641fc853918c6002468c83f9004e000c6cc80310a6a114c22c8d9d264a00d40388a04806b00142718da5085a3152013cda91a3214dc2998d8f02f61b045448a8d20ae2a42004c0031b323e8c00a4005800600540028d9901523e8c0028da9000a34643888da107ee00d4004817b1b1d002601885350a6e2314406884309120f3408c8d8b033e0c6c0134005806e01540bd83f90012005401885350a6e3a2470c830324ce203442180050911015600480030152018c733840300a9018e0048d40806f002401b83e907f200546a0810b00a90166034801b009206dc0de976e80ab00548f694b305da4f0a01bc5370a66015201ac5370a66133c29a8537109e21544218813090e15441d7400980120054018803505be0c0ca2a826902121c2c934403580120054024878724120052004c3f7002a00c429a8537048a34dc933880d108612241e681191a420c0468d40058232346a001c00500b219d4001805901721c4400483bf080200d43b8880d052601646d480371a81000e00483bf00b200c432c8407002a012495c941726ea007473891bd060606dc001857521a6018a001c015036e016400483bf080200d420380b90a66027404d8f0b09f21cdc20f9403000620cc5b3406382560124031802b2ec25e5202cc0b9000a0efc01885390a6e031c1f581131d1236a432c92b9164204d402c83c7078a37240288595046504d626d80b8822702e426d8490818f02e410883eb002a499c406877100b234c46e440b98012393c0c280091c9e1334698801480071dc440680b9103a20a429c85350006153c20940b99cfe160c1d440a98222005203fc0151b3a04bc6d24063809204ac45e864f019d015e13c96e4801300c42c89185002900160028009108a206c02c80570012211440d8015006216448ec944907d200d202bcdbd106200541f483f3022634aa004c0050a6a14dcafb83cd091204640044027847e3612004c01500620024024815306024c146f94009802a00c4a218d94800b14e429a853707d6009c2448487000a0022013c5390a6e21143ba881b10260f141e3854d09b100560138135018e005403f803b0a7214d429b83eb00ae1224243800980121544b4b83c680af01fc09a80c707d6005401d85390a6e21143ba881b1026544c1e24027826a031c01880630152015c2a480b9004e01fc6d082111d1104d601880630152015c2a480b90a8e009c03f80150a72114c274848d00a6232c768844b263611b42bd81351b4234dc7468177087a2a5209ac03100ae018c22980a9091a151c2a484e900a63b4423688cb263615ec013807f002a14e409a83ef1b5904d6018805700c6114c054848d0a8e152427480531da2) (q (ReplayFast.packedGroup 6 0x9a421c827f201a3fdc0208ac084db085480790130566405c21c80b507d21884136826904fe3fdc020864284db0aec05a8945042a403c80982b3202e10e431083e904da0db413781011fed0ace0e98285032502d620f80b520290abe98b8ecc816b404c10a900f202e10e405a426d8b060ea440888871b1a52f48088ff7195a0db202ac46f00a908569a29015080a00c20e9c36d202a074c1f483bb07ee403a0e9c76d082e3d9c0e9883b00be045431e82b31fe658742ff85c104664e2400f41d3907618f43b681d31fee017c15c8115055e27d42c69015042a09b45b482c527024e7c2e190112d6615ec21a9012858b1c34a6242b98eda27d402f87672de10ace3b6863d1e910abe20b8f6683a73eac49081d2853f091480a429380624052141c227117e1cc418c428193e65d4a138c09f0e3903e69bb812501f1098e384870f0e79093696f8125248908fe0c0824d120908f615888e8836b01e4143411780f2222a04bc6290455009e26a8a74802b0adc11e8015022e0aec8c48945004e1d8c04b91f908e6064ca0680cf0096012420081b50cae1b14992897f2ca6571473e84eb11b106d63b18e2b1f3a06d45f440978ec608f415d918901a22514013801d047e101c118804b0d925b0c06787e10416025c15981fa847f0aecb86423d802a009c15d8e9307ca5c4c118c407026b1644460401585764624068876308da119c6cf9403293604d47499241002904d615d80d108da526c3b1940308ce18c400ac0272ca60aec8c4894505620d2c00a4117869a04d408b82bb2e1a5d8208bc34d022e04d60259348822f0d34bb0863d25e6045c13f8637069a51bc3519295065e010c31e87630576007448d8edd1f2249644ba8a7125824efa08bc34d0576118c9a2897880b31a9ca4440358576096c15b82b107fe00d431f846d08c6100c01381171bca0aec4a2839f026a0f9c2b28d0f00b104d61c882bb128a03cc6f2839f026a2694a11807e82af0d1c6ff41359bca0aec1cf81ef051605b4725807e822f00d46f282bb07fe0e7c2368403004e026c03fcf3d23d1016679e8b94806b0ffc2019760804f0aec0138049006a118c02c945d297243244c496a128dd016601a8463004e01240de81b701ca014c4c4946f060601640fa8fa880b30aec2d58796806b1d8c15d802700b208c403f801d0d9251bc1818d892ebe06f40db940b1dc2014c239845b0e8e4b9c01a4059803a1a8c02c407f803a0ffc8ec83b90ab61b2402cc21100b25172013c02705760adc8c4402780fe100c12e8463047a04d48648989004e18f415d801d25ce1fe4a37823f0c6e464c1589745072250acb4f8157031e32cc0ac8f3d015655241ab807316b602fc4ef8355022d01fe00e823d04ba4b9c09a823f0ec60844364802704560f8c23391eb0c7a5d1403f425d8576096e15b80d0847f0aec235801d013600ac064823f08c643244c480270ff2098a11fc01d013600ac06487631482084439e82b11f6504d63b1823d026a08441a6946e826b08f431e876305760074201846308da4324a3786c92a860d2433e86850efe1a74992823f0a4a14bc92a86e503820f549d3914724be26b415681351e7a569a11fc23f07aa1b9445c9005299a1444776423faa5a496a11ec2bb056e2512118c5c70ae1084639f86a524b907b676282791d6d078eaf28ee283b3016c22f4083a3e2020c4cf93c283af4f5c62a406993ce01a44f2403380664fda0e3c0490252193ca8341ab8dc60d9c0d3c2990e790626340867b0db64e220c2d47b11b905ee8fb82bc82d70bfc8b896b682bf48044b54153933a493209ac29704bd04ae09586870b2204d432d82d705b6062400d80210026344ca8c820b0ec20e541f081c92e560c7c30a87090e7a462414f82b7214a03ca09ad50b026a473c9bd812b0b221a1c2ae951907220c744d292f1052e04a4604815327760adc85241358dc64dec09586870aba027ca85834f2502383c18e901924bd04ae04f865b0d1e0bfca85412589021c4c095858d0c7a559c04f95190a463d648f48417055d027e340809f0e0e007409285ed0efa24aa092c09f0e0e0494992950a82574ea4aa781cc824b027c340848124d9046600e869c81cb014c86440dd8512039436d40c585324cba04fc09f26f61b8c062827f01364814b9d9325032503163ad9245013e4f6ca3d86830cf60374371801d0d02546406291cf239252149859389008a1c946e88472818b383c04fd50b0d0204640928709013e1b7c3ad951904160aa4ad380c527de4282062d5192b4e1b7c922849712aa239c8c28832813f049436f87090eb6491408c86c50d021a0ca8c820b06b6027c09595a72142009c15e80c5018246d4b81883312a904ae10592452a320adc12c82b5128e395cb8189550d7e057c05580c90256242c05f82f502ee30044f8833315a504ae4638fa9214a1bba092c01d0cf61a0409293248233007433d86810232049639286db0d3a1cd4a8c82b508f1046633d875b248a1b1473e86830d02007410595190e7a186438487b507b20f740278119024a251c07996330c0618ea092d1a7266e0af401390a082330ac423d40038006076208bc0031e95044e00186f28217000c4d1410580064f32081c0030f7503ae001877a818f000c43f40b9800621ea054c67f0d0e175204cc7252649020e02e93c280d7) (ReplayFast.packedGroup 6 0x22cc0a881ac866311bc2368a97040601c4093833f05be328424084611922181c92187910f2a1e8c44c840d194a5464580833103a20d2c0ad8c16881b15045b882a9232601cc9db8c16824f2a5c5f88127056a0adc1548a0b194211fc03980d7081a5414240440d80e2327c26488db1946573c288412796e22fc454b840d0ec211fc15d82b1141601cc2418c9f024e305c1a382c9228a1ebc5228c3d160212ac6518375068a3e92093c4c9024e1222241d5192c862c040938c1688ff11fca82848108dd11fe64f8a9709925a2c651440d96e22fc454b8ca508fe32842418c9f081a282c2648d230913328cae78b00881b10347ac4483994a120c237c46f1415120e6508b71152e03d4101848108c2573c64884ab12b1120607a8461126111fe2368bf11eb20d342864479af1a01dc03a89be88cb119c75343fb927638d21f6c10900865b2a1f3c63d21410446105811087af0d2c94141db8a1e076a093c339024d0e7e1548bbe820703fc3c9810286d3013c1cf42cf972a38846734165a62e0594698908b047645fa0b2d17f02ca08ec8454165a2fe0fa47f28d6300fa10148ad9267102e1f2c2c0913e82b31614833414984860904761400d801a3f82094c12927c1044695580272769033e6f880ce81df4fcc1f640cf971a01fe6f88b910bb22dc2036c20b031e247401381c880a73de411d8f9e806f4fb464740278222009c15b807f006d009e0e1853100fe06f40db8441003a012423c847d004e101c57287f51f51009e23e83ff00a6012403f801d233a009c66f405380fe01240678259260a11e401381bd036e110400e81c30e721cfc3a2945700a60d3c97481492bda03bc1eb83fb00da0b3c23f4053836e06f4a2b873f00fe01240678259260a11e400e8165063e03bc0fd4027837a06dc22081c3009202ac09c83372816005402984790902101c1f393050e721cfc07c86a10d4e515c8cf836901de07ec0ac95cf119a0b3c7768f87004d03be0de81b7088200740e1804911c603bc22b814926c21192240c1c309010f9e0de81b70882014c203930501cb1d9c364405380fe00740db81bd00921fd40298d1b1f524dd422d925107ce03943b386c9013e08aa060d1870e69009e7a88a1d004e01c4ba3407f80fe0d34613407f8906030c06081bd135a026c0db8441090e122401a891f1182156c6e3807e891303042438479013602740618c27068e573439a4487838614c2241c1c3090614c456d448381821206a05801508f911ee37d838888eb3fb417a959088d7106c34644698ec24912232cbf9251d11662d98ca284fb09f45f543bb8eb60eea0d5c7610355112e2fa8f8c886b16143cd41cf84ee073a0a1c1ef028507ce2e381f2885b042493443d180220f4220dc125025500ce020803285a700841694419809214fa209d3e3031a198c1b243fb97c211f21fcce2b15010fce025855886f309d4359427384e60de21f8c1f109e1044e312811287df4f240d94237846e3aba1ebc65d07ad0d862818360821b043418543eda63a2dea172c8ff05ca223c05592531145076e48193c703b623c443643eb8532099436f873c87cb1d4c8a442cbaae60b2a1f1c9a124150cc6580815106610f663b090cd272a1c5a0d7c6a52c361d8c3da81af0d021a7439e43d5809a55ea198c3310061084610886c883db07b413d82771e6d0f46010809b01d9038611380e0879b114c23984e9091a15242a393bc878f042433543bb8d021d0a1dcc6a5003a4674030802a8763045496043ab8c26183c30896a327a508fe92987fb047d0a4e7108693233909ae31e8477052611e20a5c14b1f1609ac7d242198bd6173ca9c4087803a021c04d81b7037a08640159073052e1d1a1d0c30d07410ea6b79926e874343d43678eb0872b18f4160436d821e0bc485b4355aa420cb613c84d683b301840ec42b380f24a0c1a982bd065a007c2c685fd0b860acc8c3432d80f20af494183530ec20cb42e285c32dce5732196c079057a1d8400e86cf0b1a0cb21a9c04f08f10d269c28f308667073476b8b00865f0fac269930d24cd0c6615482670369082605880b315a9045eab481170c7a0824ab48a3c84131c4c367863d0412007a188d51915b50bb68d2815100610b9e01a840685b718f4157933083ab11840ea420da4ae0834b2b925903890b5e434961f084a569490f81fa85ab3a5c0a8810e859f13cc53881e4826704cc7e2400585be001435542c585ea0bdc03e42b984de528a159c5050806064a157c50507fe3c5c02a804f1c7d015602a829388de1f4c941405588de01e40c9846f00f2038c00e86e70c7a587406a875f0bfa18cc02a94910d320e7c09685bf19fe14c410982af2a9e5d0428e834b11360a4caa49565168d0abe2bd801e853f1a5c5c542939c0208ca148d3a5031e0e8210ac20711f9074e06b80ff26324d5205ad663297900c680a8031042a403a018d015016a405c0e98030816b0a4c05a8f67008624bc1b6426d88060a4205ad01507ee0a7c766900d04fa10f401d8583016a34449a0881106da0b7c35583791fee0a5404b9332816b02d414f82ae842b4fa401840b58526074c20280b522260b540e68b00816b404c10a900f016a0fa4159901704da0ae40888041058a010c1b691cb20220af44b182891fee09bc3bc42c5842a403c05a90130566405c0c982b987d2))))) (q (q (q (ReplayFast.packedGroup 6 0x42340758003020a1d4410195c300e603d42ec938305520822098c0eb017e000c07e81050ea24234101813b02622d1c0ae8be92b860606154807282bb03ac2308bfb01ea4aec3038834826302bc2ed895927062fec2308be8820b2c7c09d8c0681fb4a0c0a88003017e03ac19b8099021e056c07e8b1f180e289441b91e305521e8403992530c12574a07ec10f02b6037c8f187a124a61fc41418073055212b4237837d15a9037e4e7837f13e102661a58aeb185211bc5f24003842602fc3b380eb2a3219a40a880f5020a0cdc02a834b02ba060491c82a900e6375c098810f01fa000c57580b113ed000e02a801d02b64edc4e789f103fa06841b8800313f6037c37190cd01322852098d08d276e24a207ec10f01fa273c4f889f706e2089c4fd8f6104fe1eb207ec20301ae03f43c6925324fe092c09892dd276e2bac605837117c9060625589df055e3a3c5a980fb02b64d0a0aec10500aa03d4a8c82130cd2054405f876701d609a4b9085dd01a23dcc15e908d00e23b14490854b21425bcc1ec96e926b5041610992b481d705743b3810501d6300c0278a21043a2c6c0ff801d15620cfc15a807100aa0d2c0cb8c2519e6234c0ad86e1264a074439287a50f2606020aec10501d6300c10e8cf1068208fc15a8055122237a2082c0eb1806076c67883410362087458d8ce50306013c51081ff15624ee415a807100aa0d3c11482d506e2310c86682a9030a01cc1c780d7020a05748f28cdc845303ac11441db843a2c6c672818301d6300c0278a2103fe2ac49dc833f056a01c41a58c2502b60e3408280d700e60aa416a837b1719065e0758c03043a065c58d41b1843a2c6c0758c0319e6065e1bf82d5156105f6039861d0e7903ae558821d1636013c51081970362013c0be81db19e2288407582a900e6035c11389148363076c6f440eb843a2c6c0758cf3171a0e04027817d03b633c451081ff0a6213f46c387b10f1e1fdc3d5833d0ffa06c415f8c4302fe58fc296417d83b633c46128ab1068e13249418cea81d7076c558817d184a056c1c6804f19e22884038821d163607fc2648ceb250603d402a8bab12221e34672818301d63a0406c8461198905f61a3817c83b75414675834d03b633cc34181e10599076ea828ceb009e288410e8b1b03fe076c9e38b8d10e20aa43c9807306d22ac2198c68303c108a61148b8c847f087443c868d02a24ee403e421d847e08745c6423f847e31d41ba8ceb1562013c510928305520cdc03980d70f661e443c687f324a60ddc1ad833118490dde11f8e8086eb08fc166cc75098e2ac211fcab1009e2884101823f19d601c410e8b8d055201cc06b80ff0f1a20e407a8569059908fe1ba8cc50a86013c510820300e2490c3c687930ff621c42648cf11cae08fc2a284fd02c6573c601801d00aa0d2c088812d00da30946218cf30ade339211fc753047e33ca1bac3752b9e132467843759806013c10e8b8d00f203d45108203003a0aa403980d700e20cfc07f87910f261fcc43883e5099233cc678835b08fe30949948cdc86d3035c9c8433182b60a0a166c4610899087610e82298436300a10ec269045217fc10e4229ab9e33c4a8c8dde843b013c51080f5016633cc6f8821d1f760ddc6218e0f26d25c6455880711d89087602782692e1a08740278269231237c467982df057a03d40ce8a21131e0b3467592832c862ac40138c2500e2595c76d8f0119ca2afca7c82951eaa3d3c7788121081e08a46d942cdab9e33c43a7804f144202cc28591ab15610ad60a893b9006108fe04f92f8832f02c407a41819442490c66240f781ae03da0bec23f05522e34558804f1442542cb2182c9256a2c6c6758c4303ce07a40c080af06ea0b3415a87fb032e3394264923302fa33c20cbc761009e288400e86e1032e0cc466280d91eee13f4940885f0e310cc6370861d271237a215ac04f14421e346c3423f80e6542cb2182c92ad20ad458d8ceb188628845c680d706ea08fc3d48e6d01e90ad615480731562542c58d82b52506288467580d700e24e34678875713260cc20c0c17f030239e4621436386c64a221acc7210e5618ba157c35914a904962ff812501a1038e013938680ab013c1b4844b055e0da4a8c863d00aa013c244863d00aa013c23b80e30d3226bc2fe86a70b8651da244c0d1010a11e463b84ab1d850da631e85ff0c7a5b8402ac055055f18f4027847d055e0da2241c02702a11206092859c88ff1d6c35287b50e7a1c9443e41e183c20acc365926e88df0dfc30d4459938a26c4a3843d787ae51e2206c09f10410f5e04f875b0c7a1b2404f8a3e835b05448468030825b1ed404f871481eb049ca6b9645152e03d40278a0a81eb049c1988c5500ee03d4042812d07ae103405581ac881b18f44e143d781ea04b40938c5500ee03ec3ca889907ae03d4042833116e206b4206845908fa54646f84459824e00540eb440d87ae049c62a943f1942005422c8f5a87af049c62a85d30c7a50fc65041ad866207b45b8412d824e021462a807706622dc406884ab035a3ad45f8812d03d90cc654b82b514160aa403980d7024e315415b8ca10b6201d43048215193e233c9db8ca307ae305a093ca970662327c102804f141601c409382b70552328403984c92d1e12f46518c17115a326a093c12704362dc20d6c2df1602) (q (ReplayFast.packedGroup 6 0x576c19b833080f70114084808300f6482a198cd6320c10c76b749396810f012404341019d0e040217cd09d2a92015489d83552a4a026e14a8e4701350b960ce953722110b5620b913a82bf057c45b42cd8c7e06f46da8954858f5a4459a42c3901612e44bf41bd857613fa0dbc1bd036e1102124c30301c5046e91482490f8e155c08d42bf8996499a15ec205040e26ea15ac143245d0abe61386ee853f139c295428f81ae03645dc427186da0bbc17a803084d71b14363859104c6195c3fc822b0ae505662c48158849309e437d80fc847f2cf417642298076355a10ed6fb021d085618e96b683fb0fa41e6840083c309147f041dd957a3404baa41db952e04ec5804181830247a20e8c5110a5e18d20e2d35516bd06c6a0481ad800238520d0c41b06021a32091c123058d026e04d81a0835705f446641a78b0a088a0d0c27f2e7a4f7c1c9873c83130c6c1c883932925060e0b1842c83035714ad341159e860454889826b222625b42e180850a0a118c7a4414982924bea0bed38509320c1a0b3c03304450576013918282630aa41c88cb2825b173c30b410d8c12035c10a4105a016449207ec5851c35038613480d103d9037e00e804b058502be313810e81330ca4182407f840603da03cc347021900a690e8222804b1d9c014834d017e000c03c807f004a2e2c154807301d6182436886950d4e1a946118c2b06720382012c003004a01fcbba8029069a01e405f84590ece03ac04c86a51016000c012807f2eea09a401480eb01be33bc2ed80d1015d037e1a68330815f144429785ff1fb90266a71971719de176c4ac935d19864a540be407f80520d343b38db5005201e400180bf004a116400e80eb013201ccb5e807f069a1d649a893c72b4e0d8c92d409980060aa4ad38003004a5af403fc02900f2000c075968b1a46496a014c003004a00a4b5e8003004a02fc03c802900fe054404c813b0fd9026607580bf01320d2c25e848b183e2ff49db93b100e60aa45c34099817e00c425e833f17f901fe0a8807f017d00a6012815100f2000c05f802900ff2c64600813b00fe0cfc018407f82760cdc1a58c2302b6478c08787a106f6494c3f88b8b05060602014c079000602fc01284590ece0074075802900e2131c579807f00e6059c58380d911b613f46da805527ce1ed438d407f8ece36d41a5916b15d500a603c80eb00fe01cc01480f480ff01fc03c80eb0d4a00940a88003017e1d9c00e82a900e2026402a834b098e02bc08780df06f60dc45ad93d50dc606ac86b96e90775037e3528b4717d2189c3da81a6815f3a3c09d80af17d22b4c3da934e813302fc03c802502a201fc154807101d6007404c8e8f027602bc2638ad317d213f43da82b32501026605f8031098e0cfc19c8be917ca1ed40c481e080ff00940a88079000602fc22c80eb00fe06043ac809926a24f1a04cc151017e04146038071067e5a3c04c803080ff01fc6918105180e20dc087407f968e11bc5c84079804a01e4512807f02a2423406f810e80ff000c50f80bf00fe12f450d407f8ece0d346da4079ad1601e43718025139e000c05f84590ece03ac0a8908d13e2043c1bd89df055201cc19f8609035a01541a5923913ee52243d6815b044e3fc4125828f048a4f2c3ef4079804a273c4fd968b02a242343ea89f0804b058c02a840d004a000c50f80eb017e01e415480730c1208140ae8a2480f304c4012c20b2b9e02fc075807f01fa01e40b1833700aa009409684fd00da09c41e0412d80e24c2446d8ad310de077405587a323c604e497a81cd0306301c5c8812d06de31120c1c09f0751009607580bf00fe03f403c80030ece0af40b1833700e2082cae786f103064c2446d8ad310de077406c80ab0f46478c09c81c525ea45bc4ca818f025a00942ed902702ce569a012c0eb017e080c00187672be61cac302802511720be4802970a83071bc40b195cf09fa01b414f821b0a0104b60388759261221b4450812d235203d2096cb9116b619b407a4079803a0aa403c812d00e5057646880f4825b035c0b1835b0eb2080c03893b726a212f446d8c1f09fa04b40368c29280a308207ec003017e03ac07e82a906b601cc9db8c2281fb000cae780fc80ff03ac00183d7017e01c4042807f02ba060c154835b00e64edc6084183817e03ac63995cf097a31bc352876716c2176c0d096bb11dd057605f95cf07ae5c5c10195c300e60aa426380fd9802086c5c5407f99de131c63c400381d6000c07e95cf00fe301c512815d00e60aa410d8b9082bb02fc101815d18f2118407a8569198e33a4205807103a5057630480d7017e1ecc3c69253117e08949db84c118524544670407f81fa02fc075875100fe4a0c154835b00aa01cc304815d08c203d42ec862d111e494c0c1820305c9060e4fb956f14290576154807325060cdc075875108f205744fb8a03044e16c412487cf11264c520aec2a900e602fc10180d701fe01cc0758795113223fc07a407f82ba03ac3a880fd000603d42ff807f030606c4230856916fe2e241d18899246906c600b8b60830703d405f82032b9e02cc4ac8183010a11e49c181a197d2065e1be8f368307573c230821b17f5057607e8131ab9e27c410d89de81fb541400180bf01d603f484681050ea204c40ae8af308c22c1c07a860701b21bd20aec0bf01fa) (ReplayFast.packedGroup 6 0x4bc8f187bf007a55d2028c04f00aa3cdc10681af1d6e3bdc2dd8f011bca3cb41c881890726050c7838095069a0d1c116948900a21b5406587c1034e20f401e8f2b021e009c35b40cb87321dc443b83cb079219340659433176502561cc8c05069608b49d2948900a2106436a810f007a047c11187c10ee21dbc1e583c9012a032c0a38ba6841b0a540ca8e47180a0e443b3834b03834e942cf80a281cb09ec01c858504461f0c3b985971e721ae411d85b51dca427431081af052a065472380e5180906be05585d31dee3bec14488b4832b0a54723834707220e4c82c859f056905b608781291e0d05ae121800882af20b478340598ec6064ca379295055a016208ccd910459031615b80c503260aec062892125824ad40f382b102ae0adca8580350c7a046433d86832326259c16c82712196428411f4119818a055c15b9283006a18f408c944b23d242847ac82350581046615d80c52a164c0c49092c1256a079c1588157056e4a0c01a863d02324e649564119aa8a097c13890a10cbd031615b8157006a18f4158811907220314850823506aa18f47df40c58c7a00d485080c50eba0c7497882610a760652062c60d018a0a940b58194823305b4931816d041a055c01a82bb013e1b1433d8681262e2b540a88119093a098c76b416d803a05b423681af2b4d05b6106834f04b6297431e803508da296c54b84bb14ae433cae4816d11da07040d8425b841a0d3c31e8463056200d415d846d04b6279c26489e484b7080c0388e430992130c59c8b8316ee2e4c0e990cf2b9205b420488ed188108360ab8683074a0832109c203253a01c410982c7170a2cec5ab95850f19084e101807109920b1c5aa95e32a5e1e42106c1570d06498a0e0c6370eba118c45441578382055c18681570c7a28fcaa190cd05620adca4394fb0eba1c7c0e0830b134e00d415d8391068e01e485092e12316084a0e2cb5905d9055e15b82b10c7a43340e284fd290e5b0c106834f02ae337c2368e04842711945ca420d8c7a521ca7d86dd0eba234c01a82bb2256526c85084631369071631e871c83830adc158863d219a00d43ae82bb0c6e07140a8929b118e309ca8c8a3f23221b240e041c5856e0ac431e90cd006a5a2ca4394fb21425d348f441c1856e0ac431e8193069e42840ab8b94832f054c11687092abd00d615b8035064d04d62168192806b04d40dd81c108820054a8c819715b600d411841978eba18f49229519290e28fc36e8311006a5b6a09ac1972a160aeca2e87e90c7a071401a871d026a065cbb041c58c7a0aeca2e81970e3a50448fc9760832f0aec12d82b7004e533431e871d0576106ca8c801526ee2514b89820b01be065c173957e832f0ac415d8945069e488419a415d9e6e3ccc10684331e5d0216187846718c603d41879283068e021453482b70436293a042c30f25060d1c02780850c7a05740e282b713da27640cb8a092a3203443bb89cb06f63ada0cbc5df032d0716941834713da0adc10d849c82bb080c187846705620a3c941834700e203fc3c6925310720574112931300e5057610992830562013c042863d056e55c431b804f010a119c31e815d062e0b740e24317886e24920aec04f010a119c3b489452312057406886af2cae14ec9e095471cc60712187c2b7009e0c3c19b949a861f0c5c1878561157647943b582b10c6e055c48b8f8128f50c5e187834b0ac10c3e15b8adb069600543b5804f061e12740a582b10c6e26a4a7d835f12590c3e56d834b009e021400a87771d6907160e28b30843b054410e42f9809e11f2172c04f08ed0a3613c82771f9107861a393a4839b0784762415584ce00848dc914c825f056c34d80b90ca20c5a093c009048a049c21e80ab03da08945bc828704960a545e2804f1422035c14687e30f2a03fc1018a96824f10f405581ed00765d1431f8637074e2644607909d0b7216ec7978ef711ae53e414a8e472461002600490f1024e073479a812f00aa44ec0aa9123087a013c2e64127801243c402a913b025e0554891843d024d0736097800921e2015489d8155224610f4093931682ab4fa409780ab001243c402a913b01ea000421f8093226a020489884a11e6a013caa49733143601c4555412f801243c402a913b009e3ee40e682d5021e03d4097819922520b9489e8155010211248984155809e00248788fb9039a0b5408782e5227a04bc9f48f3502ee05540f2825900aa44eca9d913485cb3ee4a21812f9f7203d4027800921e2073416a810f00aa44ec8918583087244d4097913105ca3cd4a0d81771ada08e4968819d20de0b7c803945d29722fca172c04f001243c47dc81cd05aa043c02a913b01ea448c21c913505f244f409791310242369c04e8e9f264a160ca5980431b620c3c17282690256414217ccfb9039a448c027800921e20b54087809d05f2010c6d8830f04d237b217cc04f001243c47dc81cd05aa043c891941b05f237b216ac0271cb5073600490f100aa44ec00080f48107009c2bb4009867a020c08783312246073421e8fb900020bc421c91350b0605e4120812f1e6a44c4004911d25a10736198912301060cdc89d863d067a0b547dc81cd086244b42e1884b07410cf6041810f02f22a5a0e6d1350662448c041810f1f7212940e6843b16010cc69f495d882130fa46e089908107))) (q (ReplayFast.packedGroup 6 0xb7c0958709032e121416382a9006600d437883570b7603f407a82d907d2118492c8001047609149c78ee685b30b7463b81fd0001065e0cb82d5a3364e02163c055013e19fca5680c11222126c02a97332ae104ae29880c1813e0154a6a814d04521a1c01a8347055208b4060812b25020b5417c412b806a098c05483528183015401a873f0e8a4ddc16385270ba210741a9409f813e03041b194ad0cb60b64a6a827f2a2a49048f240c18dc60d9c9ed814c813f04ac060809f295a551401a8917004a0d3a106c2e3200104ae15480c0813f0aa404f834f00aa04ac48b40c1806a5354a8c83970a420e0491e8353041a0f3c0604397872e01b602a952929aa009c4cb9519006a01b422f83cf05f101b6a6a839300da239a1cbc03529aa0e36a8c83528703027c9cb40cb80024c047ad404f809e032a034c04f00d10af6027873a84d7013c15e401d803a09aa157c04f055d068602781a081c3013c0704137803a04da098c04f02610df6027973886f7013c9014377803a0fb2001c04f00050096027802486eb013c77d436f803a159a149c01d05250c6602783188567013c159417b809e05ea1b6c04f0d5d0d8e027841a8257013c09541b5809e06d21adc04f10d5093e027824e815300740544349809e20fa1a1c04f08f10d0602784aa867f013c3db433d803a57b219ac04f0c290cc60278be2865f00748af4327809e2bb218ec04f29350c5e0278f888623013c50e42a1809e0a82187c04f240d0bb60278c6c85d7007447142dd809e1f6a16ac01d20f10b1e00e978a8577013c8ed42b5809e2512152c04f2e390a3e0278970850b013c846426f809e22f2130c04f0939079602781e484b7013cb2e423f809e4622117c04f277508a6027945c841b013c95340d5803a0352079c04f01e5078602789be8057007401541c3809e27a20d7c04f13a9066602789e482db013c4eb416b809e27f20aec04f13a5055e02789dc828f013c504412f809e2762093c04f145d04960278a128213013c4f040e7809e26da072c04f138d03460278a36818f013c4fc4095809e28d2044c04f13b5021e0278a328107013c515402984de00a44b5406b803e091400440679f7e0d52028cccb1ebd007e0288f2b003e0b6c79b401f80a23cac00f95ad2c6a043c0448f38803f0144795801f260a46b4087801300ce0b7c17882e91e323c1c32d94f12a91007e0288f2b07fe3cb41f4801f1d6e00240278f3901ca022417582df02d9014600f8eb7213a552402a8f37024e427402a8f3700ce552400f8eb70012014477b9627052a3cb472383910312050c78382eb05d23ce408784b5065e0d2200fc01f1e56427403382df2886020a00fc01f1e6e021c13f8ef70b7609a4004857f00d60e9c02083f7018e3cbc04a8f330872303c1d68d730c421be4a9f8f39080e23542b840c780120fdc02083a70b7610bc3bc8c0f2a920a243108b152a7d025600483f7010e09fc134804f1e06027474f810f02d6022478c8f39271e0b7c17495491e0e196c18d83d2810f01ac027806705be034404a804f128a034403382df003e3cdc03580490386038c04391cb1e663c647808f2f08660d0a04ac10f05f60ba479c846b1e0d022617d8066803f01ac027863d050a107c044801e80d701ac00e954900ce0b7c241810f05f60ba479c8f070d8e1b1432d831b09ca1d5434840839e720bec1758083021d022602781248107009c024815680d7576c78c40518af209d405585bb0ba6092c31085b10b52013c02880831e563bec14382891aee0e6449383ff1e5901463118d2701121944312864d018e1f943298f3104ea014411d82df05d201ac08788cd1e550226320804f0c4202ac2e9824b1e0e4274aa480511df60c6c16f829b01cd020e1cb87bd0f4d01ae21e85790b62188c3d38229117e17ea033c04f213a552402a8f3700a20254035806705120a5477b88b51d6e0424044803d0106043a044c0551e6e22d475b85bb001215fc11187c10f92471c3ce8255115e002c0448f2f2cb60b540ce8145021d042602a8f37001215fc7958041107a51ac3e48f2f102a04241d7406780aa3cdc04a80090afe013c72380671d6e484c3e288870ad63cbc065863f0c6e07cc089c39103c1032e02a81951df5019e6f28e4700aa3cdc04a804f1fde044c1a6839107260d1c0a1822f045a167ca4493a50ab615940658c5d0d6e2ae454f806707e2009c0ae41139bca3fbc72380551e6e025431f86370e7a032c0898019068e08b2089c04f056e480a065cf2b2bba10e42178f332ab23cba04ac05503da026caa3406b80a203acaa48009213a014404a823b056e379402789d5165e035c1c881431492080c07f878d24a64c4c5a2846308ce01aa04ac2b105522e32028d09d00aa3cdc004823b0afe5524121804f0c4216c431186250b5216bc1068f011dee06bc0288289053a02546028147022604bc95780cb1e5e0e5c1cc8f2b03323cb2089c0551e6e1894311857f1a4e02e436a93251e7249bc322811312ae032a0a3c04f0f1a03ec15489d4825f19343258f071cea3cc204ad09d0012090caa4857f047618842d880551e6e188c31285a90b5e01441068f01069a0252065c5bb10ee1efc3e087d9237e069a04ac04f00aa3cdc310820d035e3bdc2dd8d27009e0aa41a389e712862d5c52e80fb02b61e443c687a30fe6) (q (ReplayFast.packedGroup 6 0xe2c107922702c607dc39c808186ee337a01cd317007500ae026803b014e0204015804d007604ac8808097285202ac01c910d011e024484a80b1051202e445a40b1816a024602f8295041e5432047c04d11290206040802b009a00ecb328091212a023c05880b58256440484a85bb1f4e00e404b94290e6a188405a8435057222148e3929f06e243a2058c08f2cca04540588735112a06f431f80c500be0a7c0a940b18ac21cd2047c12b220216ecb328fa7011e00e404b942921fe0a2445a825505be1f6444a829b0172045413690f70732165c3df864101622b548388e0f04165caa058d665022a09b47d380b121ee1aa408484a12d0243ea05cc5bb011e0a2412a91c7110a1f5c3c480bd2cd20dfc8744091809a00ac05c40818056013401d80810122425405ccedf11290246b328fa70256440485c872921d1020602690b9005600ec04b942921f202047d38091212a02e4098803d01b102e605c87c08263088c17480d980f600c205cc04d012e471c68b90e88123010c2b14081809a04ac88090f90b720e6c85c8097285243fc7058039221a024404087c10f921f1440c8789110e3b040cb80bd28da48442f480d90dae07fc07f86250c46077c3c680b90b2e193443b4081a852073c874402b809a00ec015819d078e3e9c0988081006104c60268139007500ae026803b0056029e7d38d31112900ae026803b0256440404b9429007204c487e815f21d21bfc015896521f100ae0539429112a017c14a9333282a51f42d1835105a607ac01580450061057e0558131022a43f401c812b2202025ca1490950b7650b41bc89070f121bc437c82890f92440c909889505be08ac9994131826204e66b18894826343fc0959101027220bc41180310156025c09883e9080643dc0af8447050e00e405585eb21d243e471a945b0b01057e87f859700620f14760849f094243e487d84e12b66549c88186cf0612509209cc0310f9616048744131806243a401c80ab0256440404b942921fe160414387c10f921f143b888190f12221c2eb90f904da17ac5ff907521ee111c87d859728d1025e04b84170261025e880827921d102060d290e8809b4fa401dc03b1e36013416d8f26809b00ec78d804d05d601347718081052a00ec78d813902be3c8c8d6800f002249341168565012e15b4133415f82720cbc1708eb48103174c1978287032501361978eb50072174cb97858500763c6c794804d00620a0444b87c10f921f148e388190f12221c7928ee302be3bd445a9501294e0a241a88f231bca3c741cc8597073a1e1479086410c9202047828f1f02321264ae485d682bf174cb978ee3009a00c4794832f1d6a161414a801f09de1bec0d28f1f17ee07aa026c03b1e360134794815f003e3c941978eb50ba65cbc6d587c7111a3b8c2c286fb00763c6caa581931e4226140f181aa865f064c7928ee3003e0cbc79486cf0d720bdc602830d038e0c1a197c03b28863c6a175d30500610b8627e843f0665065e21b8b2c82bf0b7c8e48196807700ec0958f2680770e9c01d82e11e4610e4020801f04f21bfc0af8dcb1dea1884ba48ee285c3174c1d382e12cfa03d2170cf8f074e0b8413c801e807700ec77142e180623c9478d945505ea007a16ec2f7003d00ee2e9967d1d6a0b74310827b044a3c6c01d85831e4a0b841d69341101a205c8e387710f160bac77a96271e3a007c94182f500620cbc74580071106111c1a9432f85be555a175c27b10923e6436c80d7027a07fc99f42e18b623c9216ec5d32cfa3ad4a658f1b05ba3bd401d85832c4e007c17085e70bca483437885531e523c944c383c326821ad4a9b42e19e36222440a89871a210b7601d94b685b33a1c19e42d7848a41ea163c51b2a720aceb2881fa826f04dc0d642838f221e343f9925305050a4e1a1801e81a733d442093e901a655c2147c0c5004909d62409528828707a40a1416582ca3d7a12bc27f2e79045e02a8116843b11a4100d51901f907761348eba839b170c16b40b584ea02d20d4c1a9091d011e02383f2832f0b84815414d8d620a4a09bc3fd188104ce10081ff033104c612b814a825703f402a928281fb18f417c80f98c7a0cc431e8055056503c61f5825e81bb38c420281ac81670a3c9fa81dd172a02cc2ef81cc81ab2a4c064c071028d030e292923d0702149a01ac52d2ada149200dc01b2a3252b43af91dd10fa1cbc01a94ad2306030c44d8c05099629b2061c21d15e62fa41b88c38803700d400d8e04806b00d401240c1a47a5d9c9cb86c5250501b61a382a9045901960329519078e0194341801b00da1184702406d80ca546400d82290ebe510c01a82e5080e24cc46587090a6101963418cdf003703f404f80c12a32510c33f8687006a006c39a876104160374032806d01e206ec38482f90886101a032c0350719006e060809f05fe19fc343830300aa17dc06480c304fe04ac29e8137003603e403283db07ba497c92c80d52d5254a42e840f98a7a0cbc25b86df0e8a03e42e8925f05d64962095c0c1013e19fc18181332cb2027c33f80c10a42126c00d8133060617dc92f80352a3203f4a21813115ca0be207ec0c1013e0bfc33f83032e26010c10785f701fa04cc19a40fd808604dc6e6805b24be03e2060c3c7013e015406089110ebe53540a682690452510c17f86830606) (ReplayFast.packedGroup 6 0x2b41828065016d02b605681bf05b102663878709133a02cc1b780b901da108405886570e26098ca7592cd018a0a1c114826f00ca026411940ed802a152428e80b30e2602c413194eb0e1e1c244ce836f05ca10940e6801106560a2c8d692bf080d0316389870f0e12267405886570166098ca7592cd29aa42841b780b9051e118493140b9802a5dc41a940b3802a1c3c05c824d01660d4c22982f9018a03660a08230818b005405982f90e1e0a3c05893970a361c244ce865704c61c4c06281b5130a29fc19493a2818b1c3c05c824d051e02c4384899d272e146c13187131dbe42840e2832307223baa05cc0b3051e1c4c06194f9016f0a1ca7b40b3851e4e5c05882630e1e1c244ce8549058e0cac70440b1802a11547ea851d06a5029e37d800880f301e40028c05002a03ac0398bfd071e2522052c0a500aa164c3af87172a320f1c37b8015155a1d7c02a87170dbe48f436e8a3f10fa546473e8ec905ca2fb4a06831b04de0c2c00d40a580aa54641e39571122225ec36f923d01b203d2050c043078e06ec19a4085802a0be2034c015152e2b1c2ec8ac280b300541a9402185c602da00cc0192ae10076294836080331bec00bcef324310056010801d002e016415b8085262e083c1a3846308da0314158801500d2084c52d8b3f1496291c5298a5f040e4d4c995860a802b0ac400b80590722031498b846d0c7a006400a90a127be097c6e193e92d29021615b808508da005431e80a1124a55c413d91e88143005c15b808508da08d48f4801507cd021656d8085056e005431e92631c0a2c840ee408588ce007400c80150c7a24f40d8401d803a3d64010c017069a016200ec01700b20d3423681d6802f03d400a863d003a11b498b8021003a11b498b82b70032005431e82611882007cb1a95ad058a005c5a0401d856e1dac00c80150c7a007498b808504c206e418986c92c6a3102042d317002a18f4010c1ed06aa0ff404281dc803b007420282b108c6007410783270c7a006400a806f01ba0adc02c8391018a1dacaae8db91f823ed431b8403062e14ec67a82f504760084ade8f7d20ba29245a781af169a047c3a98d35235500861a5929708e1007600c80150c7a06c405083ff0c6e01641a78463056e0ac400a863d03ba00740a18180803b016403582b70562006400a863d2ae224940108001086e007486080f281430adc0628059002a18f41a595c9016502261a592f680b304240448059037a3d62044c2cd00b3031498b84050ac206f400c80150c7a5a5200cc0890032118c98b8ee30032118c98b808903260ab400c8463262e022402c84672bca2aea044c089069a0064308808908ae114c3b18467066e118c98b815f002a18f415b9601018a0ac41c88261273623a429d801f014a5bac75980a7098e066459c8b5504060282053ca4d14be5a7c08340a596ce04bc5a88a4f166209ac050c15b01ae0a0c07f4089856e0064231846702be0c4a010c0150c7a3c4200cc0150bd618f4143801908da02c4050815f08120d341a382b100d2084ca5f401982be102400c8799152e02245b7820303a6096c5994019816202840af8409003204bc0ab802102ba266c1a3816c8033057c00c80b916bd00662398769262e008407680110032029421195ab0aba3b448db8400814b008407680a508e64c5c05880a1002a044c05340ed88e61da498b80b1002a109c21285c71c8e029e62b82091249008698b85eb0c26008421385650aba029c1da84008043184c98b85eb0022008407694d9076e100205cc15f081202145a8899b04b62cc2058c0b90162054c40140b18172057cbb081bd0ac2054c56a813301625d8410784270aca005431e82b126660b0205cd3170355028605080b9250611ca05cc5eb002a18f4143815f014202e423681cf080a2b542048015018a0ac40ef8315072a093c5b78b7d1e1e2cca0efc2b10ed6057c02f95e518fe2e520e7c0a10357054c0c940b98ac202860d5815f08120adc1c882b101e618dc062876b039e1cfc86781df017202840f8925702a20012079ca49165e2d140d7837d0406074a050c0c5039e1cfc86781df01721dac2f5815f002a0dac67f80a103fe08bc19380f3047a48b444d8acf06fa007a0ffd0cf018a1dac00a81fb064a0d3c7428335045607fc11ec2af07c107fe91681fe845707ec00a816f138245bc0ffc0051492532456792a283bf109c8e280a180320084050952303f5073e3b5815f002a5c242e3873d084e123400880a1041e24743a592d715a906ae1d5876b07220ac472381430b8e07cc15941538bd6054a0cbc40708e5057e00a863d214209a411e4153ac8e005600a820f056e481209cd48100f104c636183470e5d045603b807501c902d616a82a6802b005408a82b1016a0b9c15b82b5045a18f4149948d24c50456158876b0212005405a82e7068e02142008637056e0e4415a8131022a0db429d413188ce116c29d941c822b52a453740d98002091411d8ee9085e3b9a05ac0d904ba082c0848027056e0ad406f804b05760ac40a18679016a18f479e4109856e064a06cc46d268902c60588a96817b195cb2640b9a64a4a2a05ad1e92c36569a058c4630ac22c040de806f01122ddc5b792430f2621c426493c716f60a3c5be40a7a9b24eb4153409784ee0694b35800b0829023e941803b0086)))) (q (q (ReplayFast.packedGroup 6 0x4009802a805b00b48d68f6a805714c400d9283008e003417f92b703e24b7433f8099051e030c054826308be057449f88e08027006c16f81a70f8e201c3e087e70a624a0c023800d0a3a061407a835105fe019404c80550de20fa40098db919ea0e1c9c781a502c2048c7e1401381320004032805527d2004c122809080270b7c0d387c7100e0bfc96e83510de20654035802b1249003607a807900364a0c023853100ca1c2404c828f00aa147427e875f001a06b40d88347262e25342308fbf0205003603c9283003614c402380650132015428e95190a864fa48d69635011a004c2309241011601540488341048a0032048cead1daa10dc76d408b8116007c0708ad5034a4bac75e408b8116024448683411f9d0246122917881170914000407980364a0c02382ff0a62019433f86870132015416f851d0a9254642a18269050e065407a807927d246b4b1a80110026118410b924103360d2413181fb064a0194b1a83e9011a03d417f805501160004843916521c625a48bc408bac6a0fa4009800f230203d417f805505be15fc11187c10f92210c42b80d30afe022c24f816e8117133c0bb801f1d665554a0f8d351d7d01e613480552aba3dac6dc8cf5035a088c3e4881505e6058408f8d352b19011e29880f5008e006c94180550a3a152427e875f2a320d34b2190cd06161c5c43e92e103661b7c36e8013295a46841db803f214211840814047a506015400d85310a3a15243af951901ea590c05f90cd06161c5c43e92e1036652b41d8878325b5006e298812b0a3a1d7ca8c80792506006c04888b32df6027c9f483b507660edcb1a855d0abe003c00880130852126c04580470195022eb7d817b02560efc108808b0b5a024c8bc409f80f2546404896fb116604ac941801b013e5bec0959317026d027e298931703f90246298812b00f24a0c00d80c30a921d7c07a828f1c0a024467a8099079a02c422b8a3f030d0246298851d076a0ecc1db855d0abe00440098429093640dc7b78437208101e694180f500f20a3c0959519012204bc11483c7014a036c04f8932825f04ac67a81ad02f616bc045407982760ffc298828f08c204ac2a4875f2a320d3c5908091027e0aa403c8287025e092c0bd8285011601cc2d7880e80f314c42a4875f2a3208a41de944306da1c5c43e91dd0daa01e2097c28701a6050c723812f054248ba09fd3e90256535409f82a5041200341228eac827f05ec04591a50b5e0d5209dc3ff051e0d3c5909676820706045a98b7f171e2d6c42e8b88812314c404c80b1147e0752047c30307e902361ff9634811733ec602405783ea085201fd643055202dc1548154805706941c3400782a6001c1f4817d01f23ebc037802b24ce205c3e58031222e1604879400787d2001c037802b24ce205c3e5817d0062015c004400781d60fa4037802b24ce001c0be8031102e1f2c02b83a701f2023ca03400780de16bc2d48403011e001c13d803f0355001e037802b07d2499c40b87cb02fa00c402b881310aa20343b8858b271e022c875800721da09c41f4806f00564e3c16f905e800f4a84250813b0796001c0fc408b82fa00c41f4806f0056499c40b87cb00ae3e9201fc26900de0244047814a801700fc1f48583075e205c3c5879f00de07e405d800b011a022c09f817302e2040a0bec1b907d201bc0159267102e1f2c0be938f242609a403d81ae83730b7c69241af9ac60c520d5c23b1ef505f615e83e900de00ac07c9267102e1f2c4068771008a446c6b1920b20d2018488381ab12c248ac887849f02f906ae022920b21e61e1c1288fae82a701bc04740e781e6039c0868a60828f0d14bac40e5818a0ce409340c781ca0ce406340d58fa21e9a064c20126ee54a410e87610416239c0f981ca807300e42ed80ea806f00e42d9803680732a4c4be8c8b2c8a00e40a380eb019203541a58c15276e0e7a06ac0390192035498b8055028e03ac6478153098616bc6408f5b18c20aa40008bbf08a64edc5908c14819300e402a80eb262e03540648c8f0b5e06660998f5a81932db41a6821b17dd00e6064803882a7054c647404f84d202ca00ac015009d000e00a8002804b005401240eb802a03aa067c015019d03be00a80ee806f005401b4181802a2e320bdc015277105b600a835a82bf005419f415d802a2da20abc015061d054e00a82ec828300541654133802a3712097c015054504b600a8e80824f00545644113802a30ba084c0151585041e00a812681e7005453b40ed802a2f7204ac0150129036600a8c4a818b005461940c3802a0b92060c015159502e600a8d08815b00546864099802a1c4c0588099015a1474a7c8783054e0dd405c80ad0a3a1c3c03280c081734a0c056c015018a0d4c22982f90e2602e405680d90e26148435d828700ca030a056c015017202b41a984530162098c14780ed256d0366154947d01b20a1a076c2ff063e1aa415540c5802a02b41a9845708a60264058826301720e440fd8325018a005417f817b0b964b72062c28f069d02e600a92b503d21c3c0fb835308a60a3c29384e12ef502b600a80ad03ce07bc10c871306a6146c04c8457025a02de14380b3802a1cd2056c0150a3607bc1a9845724be02e204cc0150e1e1c244ce80b306de02c432b871304c653ac966828f01320d8ca8c83530842) (q (ReplayFast.packedGroup 6 0xe41548073014e5b2408680c681630cdc941820f0086464c0a68cde80d3015400f82f505c60bdc76d8f151486059201fc07301d6150c07e81e100d22264447879524a6592493f824b007d01a607581e100e601dc3ac93512612504c03487e30f2a592421f8a9680d303ac0f080730eb2504c06b8d1f031602c407581e100e601dc3ac9351261213f42a180fd00d229e405a841121c101a603b8543051e0d2c0348a7a816b01dc2a18069159902c61a6834714f102b61a38024814f051c1a2833b01cd0256116811912b602a2045cff104723b6203bc207040a078201fc0ab016d00e60728345067603ca00cc0192a9100de03a80cf25060fa4067931700ee022c00680551eb600dc15480ee806f0fa498b808b00aa3d6c01b8039019e01dc04a800d007e03442ec8124807f0fa498b801f011601547ad8037068e00e40678077012a0b7c00680a71d8600fc05640a79eb602ac05a878d24a602b406b8d1f014e29e2056cbdf0bb22f1a053c2032b864edc3a88c34812b02540c0812704060aa4941964301da0cdc062815b044e0a0c77780f701560052045c077006e0fa4067803902ba16c40a082a9250603b404a9643066e035c062815b05061eca03bc3e9262e033c2d9808b1eba01dc01d80551eb6132c053800d1569022e06796450b6600dc16f83e9262e00e401d805506060bfc7ad8ed91e26161401e811f04461f243ce84cb0bc100de1f49317019e00340128075006e16cc16e80dc806f022c03a83e9262e007c067800d0256009401c80b1015a2e9401b80d105522f7c06b93930f1a494c93f82f705ea0b8c1258f5d1db23c4c05b8d13090e4b8a058c3e9262e007c05885b1025902c61f4800d02564c5c7ad86fb01b9022e03a83e9262e007c067812b0a8605047ad80b101161bec06940b187d2050403a9317004a033c00680b101b60302058c3e9019e4c5c03a8077003e050400681e1004a00e40708a5f0552299c05882250d1a3232070c0db004903763468f5c81b719bc069c08f1eb901deb2280ce80eb01d403b81e0819f0fa404240cb8d9a5d92061c1c300e2297a034c6f100d20f9454b40b580ea03ea058c6092d0e1f3445f40af916a428a031d6ad015100e603180390b664c5c004812b015e09e481c40af8072018c2d99345001204ac19640a582560a32031c0630006021204fc307231a0092031d3170072045400f827900c500e6042800d00724c5c031409b85e2043a031c12b2ae200ae01580630256428204cc29b2d6d018e1348295016500ae052809f04d2026402a8393072202cc04d824900a20a7414d80af0cae02c46988f0100c600ac1a683470efe101c0bb814114fa549426e402b813234c4052802b016a1dfc5f6834f0006065a05ac269013202cc14d80a501360154015832129aa497c41980f481630bfc9b9409984d20144251809881530c141388024813334c4134928301fa01ec057909901323c02052d443013f09a4059807b00a2027614e829b01260e4c1c88005800a04e4012409982ea02fa015c26901660a6c14e802b1dbe428404e966529aa0ad403d819304164a4c1c980b503e63a7c0e4407ba67a009c03d819280a301440c694d480a301440c980990416110204cc13500a30144a6a4091852e02ca028c0510416040422080910256027a028c20b014a1104b4f82ff03220d1c9f180b30e821cfc2099515004e044404c809102560ad4aeb849b2b9a030c1f480a903ea03a414d84b306f60a9405f80cf00e201447808edb1bda3d02054d25f054e5ccc82940a582224f8c39b80b304161d04b4f853b0536024409580a1013f033cab8409980061d9cb94834b069a038c04f820b0222029411f8098814b02cc12b829707de4a6204fd729069a038c012834b0ece000c05594df013202cc1c88257052e0a3c1f783f92c82401c333821b15aa142404f8a5b14b24b4c52f409f830211bc0e18ba1048a2b4a04cc34d004a0d2c3b38365033e0fe2049c6ab061a0092048c6e30ec2003407e871729aa0d8c9ed408f801a1a32046c08b00060a3c563408b959a00345624025804a022c230800302be29b2045c0bf004a000c60284cb17d1009601288c880f3056c1414047887a4d0201fc0ab01ae18247ad80b70496484c93f87c70fc6494c4038795111e03fc8d781a30711001e003803a806b00ec0039316805b473c74992e88037115428d873d09ce00d2009c055130202da006d5190ebe14c40068013005a3e3c00d83f52372011c1478a3f0e2e01e436f86dd0116590c01f80b301e257340b6408baa320034016801b0ebe14c438b86dd0dbe01e451f851d051e0fd402391b91f1e004c27e9643007e02cc07895cd0205006e00d800c80f300b400685310a3a1d7ca8c8a3f23725c0a023d1dd005b045c298401384d2004c015c05501f20c72009c00d0026006e0479282802714c400682692e6242843af951923ba28fc8dc80f0801b006c9418055008e019417f800d25ba004c1aa81951f7d004e298801b2506011c032802d001a14740c280f505fe0d4404c805505be1bc4009802b00f215fc045810f20821fac804408b84461f243ce87c10fce022c7ec9133034a07aa045c121024612fc0a2407981ba411c0bb80be805714c400d9283008e03d4032809900aa58d401581ac802714c400d9283008e019401680f50132) (ReplayFast.packedGroup 6 0x88c0198023003224943e381a52f0901061548041000e3b8c94195e519bd01060038ee30ece5d8a01cd3a9009621f41e89222806b13140d486fb00f900c6016801d009900b6003824304823bfc45a8f5a803b001c0a48245222e22d484b400f801e004e095802b000e523a007c00f000e00c4009802507220e4c019801d005a473c974829d191900b601282f5058a0264011401d8026009401982f505ee00c4016839100aa003c144800706360d2c00e9571007e008c00b803706ae038c68985bb124a0d4406a82528067001c0354023800e00ca009c03100aa55740078289000e0b7c17f82fd02ce1f048e3802d07220e4c1a3834d006e004c0ca829b053a0014028938f0017001c0118245001500c60038193005b0aa4007401d852e45c2007c01d001e00d40c48393004a00b4018803903425e3a01fc03f04720b5a01fc00720ed00e60038c8c805b464c0164035801e062400e8025000e00c417a8033811609146384031800e552200ec00f069a015416f82ff05fa00dc0598269068e0624009c00723fa059c3e38807111a00ccaa495710032005c1c28351287a4e3c08d86732a962ada007c00f2506058c00381e30069003e0099283001e00c48e79193003900c6009800f25061b3c00ec007245a3b8c58b8de527fa08b2007c01d0026001c771822d001e541a00ec01305be0c04164801d0092541a00ec0b302560a1ca3e80b304d204ac8fe80071912088c3e48815275e00dc003801d07f63442009c0930cb600e4003804f00260b7c095955d02ce1f1c403928305be013c0038ee3213a02541a883850de20742009c007004a004c01882f5213900e60039283232659c401acb171575008e75c8f4110923be200ec0070195006e0a78f0b0679004e177809a8017455c0578fc6800f4c5c20280131ac6002c16f931701f20fa4003801b0026358c02080230026358c98b80f9003a00e2011c0131ac6001cac6401d800e029400980451ac6002c16f83b124261f1c40388950606563c37d91fb0711004e00582df262e03e41d880071ed6004c00e830d061647f41c98347072200d4015883b032a0054b8a9481026206d414487c70f8a008c1a88181100e2b54082803f070a1bec2ec8fcb04e6429a01fcfb1116a426a01ac0130082001c98b80f900160b7c009801d006a47f405297150f8e201c8ac959508f600e201ad58f2b223fb4ac680390d721bec4ae94f4803b004c003800b05be4c5c07c820f003a564444a95952b1a00e4033834d05fe484c3e3880707120e0c378835115a25634ac887292aa6531c18c8264803b4c5c07c955d0026001c7b5800b05be01bc01597150f921f1c3ce8789100e0074004902f22ae3f1c0d283890dfe454c01f8035015205e42cc8097229e091c33b403f85fe0654868872921450076015800b262e001c0378243006a0d340ca81b5030216bc0158b8e8037019c9c7401380160b7c98b80f907d2001c9c7802b00cd002e012800b00264fa469289c880274c5c2028d25001600940378013006a090c3ee4013801600941d88475019a004c17a90be80270834087400b804a086c10f8221262e0ec4107800700de002c17782f505c600d41c983911a4a0b1400d801d089e015c0cf834b2a8a00fc0da80132a2a010c2e3842a80870e9c98b80f919ea05b201fc35f06ba1cf40fd845d053208bc1f1401daf06401a00dc393074e4c5c07c83e90762083c41d805f2526033439e8f6520121e9c017881104e63fd414a80a326ca56f499992b70111002e6928025262e03e4003806f0016006c01a824305e2374a00dc00b074e009498b80f90762083c00383930722463c0878db905d23a7c01f844f003a5b3c2e38717003500fe7cd843d2189007622780570b8e0b1a005c0250436001c08782fb05d2076c0ce8e0f004a4c5c07c83b1003a3ef49d98e370015007607c95451f3637bc00590c4800f00740379317000e34c402d971304d201541e381b70142067401f804128865574ac48fed007211d437f880480834fa4ac8403fa62e0074037800707260f1c050940300860cd40c781b72e260aa4039817f0fd234c40558059007e018c020810f02d205cc0b8810b0621010698b801d00de001c1c983c70142500c3f4806100b6016422380410b16010c19a818d036e34c41d8971304d20fa402e83ad2682203416f82f505c61dc4aa2900308a23f9a02ec01d00de4c5c00387e9078e02841c9940300b6016403180ab2e260aa401f8043066a063c0c680730cce017403b807f020e036407d807906e602b4089407f8c121d442ec862d113222443ca88a100fe0c44938816a80ef01cc03b890101d5017600e806f262e001c3f483c701420e4ca01805900c602acb8982a9007e010c19a818f00e605fc1d8820f00ba01dc075818b0c1212f4040836901a20ee404140818eb21e4c3ca8871113249e421c862c80bb02e404380d700ba03ea031c0c904ea076202ec79511321e3442d9253027a08ec1ac862b085e10e400084df0192341201fc07303c200fc54b80fb02121e543048899023a23fc046405b803a01bc98b800707261fa41c8805d00b601841e381b701422694a0180050e8a3a4c0404039a0fa455a00ed31704860cdc03780f9076234c411b800904f20bbc0129283016200e414786cf0306573c00e82bd04fe018a01cc337059e))) (q (ReplayFast.packedGroup 5 0x54002802500ca037c1a392ff04c205740cc400b80560604059829d053600dc1c98391000e00cc00582df0442003c1718be7069e0c8c19081fb03e606c4006cb7b0b5e00d2005c0b3053a0a6c14a802b006e0e4c1c882890002001c0128347017e1dfc006800b080e09840ae8b5116d63d6c79f8eb31d863bfc22282be801b00940158017017a00348f4401780020c2c1ea930b0ab615746e38eeb092a4664a018156802300a4012834d002200a41348037002e00669c7803e802f005c13f8029004a000400c80272d3e0c2c03282a907220e4c1a382908033005c0148025045201b200bc011005200941a68025050e06541348037000e55c44928047007d00460148025069a004401280170002009ca21830a802f012c01280010452510c00d830a8023009400895ad000258d41854011850e001c01281952ae2249490987c7100e00cc1348017033a004418180190711004612c8001061616448d680110d12531c1688318802f001cab8892524261f1444387c7111a009400080390606006400b803b12be00ba01dc007002e55c41ef803280731614019800100460694580802f023e34d2014c2df002a120c143821f04d200040038033001e0b8c98282a907220e4c01496c1036200e4362892d03824c1400381b1152e0004ab88925007e1e9c40b878b02a2067405d944d00e23c3201cc2a900020d3c48b808f27e900560008015048a401a005c2df000e3224aae801304464d043e0803f238e06540054035800e322400090d11e263e7c87183ad0472204482d8273052a423a016c03300260e440598289000e55c44928019116a484c1ab87c70122201c1ea819d071100760038149005a007401d402184820082018c0070486091401d40298002001c03a803305c63c4c1fb8f08803f001c00f82ef0075008617190ba802b0004003801f05ea0b8c765400f80020bdc0104001801e196c0008014801f00040078129000200941628032802b003c559828f26f10006007801528860054007803105fa0d1c1a6800101660144a1e809d00264ea40038039002e008c00c889701862e942f186b91ea5000600780310066004c17e80152752056416f800704fe0aa40c48017004655c400c8357112e00f401487c7111a201c33983890d7206740f280008063005404980070326071c771401585be003c0038015016600c402a82fd05fe0e441c9918102b2004c01982230f8e201c0208195053a0a6c002835125ea4334a8a8383070a14b401a404182b2001c8c08013008500c694180fd01660a2416f80071dc6052411a8030802b0b7c0038269055204ac02082fd05fe00548c081590087) (q (ReplayFast.packedGroup 3 0xc98282a9000e3b8c9418b172bca0b0a005c003000202a2002c0030002027a001c0110002001c002834d051e000c49680250066004c00a82e3001e038c982800b2ae2014c0178059010a40a45b9400b800e1dfc200840704c204cc0344005800a00dc0598001000e00cc00995710302161400582df002a003c17180e3260a014c017800c8017004c0028037003200941c88001001601eca6a82b501be0c2a005c007000a55c40098033072202cc1448925242622d43e38357100e002c982802304fa069497a838920621bc4a63400b800a00b40204005806e0e4c1c880b3000e00ac14d829d001601eca6a82b500a2) (ReplayFast.packedGroup 1 0x95800500060004018801f00420022002c00b004a000c0038ee3000a02cc11a828900f60072002c0050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39373 : (runProg 6 (evenMask 217) (s39373,get4 s39373 0) p39373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h42 h44 h76 h82 h84 h88 h94 h96 h102 h104 h106 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s39373 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,Z7097,(R u1 Z3 1)⟩,⟨(R u15 Z762 15),Z4860,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1848,(R (R Z5568 u42 42) u106 106),Z1848,Z1848⟩,⟨(R Z2804 u102 102),(R Z6440 u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z190 u84 84),Z3793,(R Z7367 u116 116),(R Z190 u84 84)⟩,⟨(R u88 Z1106 88),(R Z4998 u76 76),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2095,Z5778,Z2095,Z2095⟩,⟨Z3002,Z6624,Z3002,Z3002⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4106 u76 76),Z7650,(R (R Z379 u24 24) u40 40)⟩,⟨Z1324,(R (R (R Z5158 u42 42) u102 102) u106 106),Z1324,Z1324⟩,⟨Z2351,Z5862,Z2351,Z2351⟩,⟨Z3198,Z6791,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4596 u42 42) u102 102) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1520,Z5392,Z1520,Z1520⟩,⟨(R u49 Z2546 49),Z6099,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,Z6924,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R Z7124 u94 94),(R u65 Z28 65)⟩,⟨(R u20 (R u18 Z879 18) 20),(R (R Z4886 u42 42) u106 106),(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨Z1913,(R (R Z5633 u42 42) u106 106),Z1913,Z1913⟩,⟨Z2859,(R Z6496 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z233 65),Z3847,(R Z7442 u94 94),(R u65 Z233 65)⟩,⟨Z1167,(R (R Z5027 u76 76) u102 102),Z1167,Z1167⟩,⟨(R u44 Z2191 44),(R (R (R Z5799 u42 42) u102 102) u106 106),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3045 127),(R Z6703 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4262,(R Z7693 u94 94),(R u1 Z415 1)⟩,⟨Z1375,Z5178,Z1375,Z1375⟩,⟨Z2384,Z5979,Z2384,Z2384⟩,⟨(R u63 Z3232 63),Z6823,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z679,Z4690,Z679,Z679⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5414,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),Z6147,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3432,Z6969,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3688,Z7161,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u20 (R u18 Z984 18) 20),(R Z4915 u76 76),(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨(R Z1945 u40 40),(R (R Z5689 u42 42) u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2912,Z6539,Z2912,Z2912⟩⟩,⟨⟨Z275,Z3881,(R Z7584 u94 94),Z275⟩,⟨Z1236,(R Z5050 u76 76),Z1236,Z1236⟩,⟨(R u44 Z2251 44),(R (R Z5818 u42 42) u106 106),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u44 Z3091 44),Z6727,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R Z482 u42 42),Z4306,Z7733,(R Z482 u42 42)⟩,⟨(R u20 Z1409 20),Z5330,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6019 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),Z6846,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z712,(R Z4745 u76 76),Z712,Z712⟩,⟨Z1782,(R (R (R Z5474 u42 42) u102 102) u106 106),Z1782,Z1782⟩,⟨(R u113 Z2731 113),Z6260,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3488,Z6993,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3742,(R Z7332 u94 94),(R u65 Z118 65)⟩,⟨Z1071,(R Z4953 u76 76),Z1071,Z1071⟩,⟨(R u104 Z2061 104),(R Z5760 u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2955 113),Z6587,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4038,Z7629,(R u79 Z328 79)⟩,⟨(R u18 Z1290 18),Z5100,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2326,(R (R Z5842 u42 42) u106 106),Z2326,Z2326⟩,⟨(R u127 Z3153 127),Z6766,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4454,(R Z7784 u116 116),(R u15 Z529 15)⟩,⟨Z1492,(R (R Z5375 u42 42) u106 106),Z1492,Z1492⟩,⟨(R u113 Z2528 113),(R Z6059 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z6885,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4793,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1813,Z5511,Z1813,Z1813⟩,⟨Z2774,Z6319,Z2774,Z2774⟩,⟨Z3540,(R Z7034 u116 116),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,Z7105,(R u1 Z9 1)⟩,⟨(R u79 Z786 79),Z4867,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,Z5573,Z1871,Z1871⟩,⟨(R u63 Z2815 63),(R Z6452 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z194,Z3816,(R Z7396 u116 116),Z194⟩,⟨Z1129,(R Z5015 u76 76),Z1129,Z1129⟩,⟨(R Z2105 u42 42),Z5784,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3012 u106 106),(R Z6663 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u88 Z391 88),Z4126,Z7663,(R u88 Z391 88)⟩,⟨(R Z1337 u94 94),Z5166,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2358,Z5870,Z2358,Z2358⟩,⟨Z3209,Z6808,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4656 u42 42) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1526 u32 32),(R (R Z5398 u42 42) u106 106),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6112,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3378,Z6931,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,Z7128,(R u65 Z32 65)⟩,⟨(R u20 Z925 20),Z4892,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R Z1922 u102 102),(R (R Z5637 u42 42) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2881 u24 24),(R Z6504 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z244,Z3860,(R Z7458 u116 116),Z244⟩,⟨(R u96 (R u88 Z1210 88) 96),(R Z5034 u76 76),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z2230,(R Z5803 u102 102),Z2230,Z2230⟩,⟨(R u127 Z3056 127),Z6711,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4276,(R (R Z7702 u94 94) u116 116),(R u65 Z440 65)⟩,⟨Z1382,Z5188,Z1382,Z1382⟩,⟨(R Z2397 u106 106),(R Z5987 u94 94),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3237 63),Z6828,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z690,Z4714,Z690,Z690⟩,⟨(R Z1733 u42 42),Z5421,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u20 Z2654 20),(R Z6159 u116 116),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3451,Z6974,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3703,(R Z7171 u116 116),(R u65 Z66 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4938 u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1989,Z5698,Z1989,Z1989⟩,⟨(R u49 Z2921 49),Z6555,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z290,(R Z3974 u76 76),Z7588,Z290⟩,⟨Z1262,(R Z5054 u76 76),Z1262,Z1262⟩,⟨(R u44 Z2261 44),Z5823,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6732,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z491,(R (R Z4344 u42 42) u106 106),Z7744,Z491⟩,⟨Z1424,Z5334,Z1424,Z1424⟩,⟨(R u104 Z2495 104),Z6027,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3260 127),Z6854,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4750 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1788,(R (R Z5481 u42 42) u106 106),Z1788,Z1788⟩,⟨(R u113 Z2739 113),(R Z6283 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3495,Z6999,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,Z7341,(R u65 Z129 65)⟩,⟨Z1076,(R Z4969 u76 76),Z1076,Z1076⟩,⟨(R u104 Z2065 104),Z5764,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2966,(R Z6592 u116 116),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z340 79),(R Z4058 u76 76),(R Z7633 u94 94),(R u79 Z340 79)⟩,⟨(R u18 Z1296 18),Z5117,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2330,(R (R Z5846 u42 42) u106 106),Z2330,Z2330⟩,⟨(R u127 Z3164 127),Z6771,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4478 u102 102),(R Z7805 u116 116),(R u79 Z555 79)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5379,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2533 113),Z6067,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3298 127),(R Z6890 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4798,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1818,(R (R Z5544 u42 42) u106 106),Z1818,Z1818⟩,⟨Z2778,Z6344,Z2778,Z2778⟩,⟨Z3557,Z7056,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,Z7110,(R u65 Z20 65)⟩,⟨(R u79 Z793 79),(R Z4873 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1885,(R (R Z5610 u42 42) u106 106),Z1885,Z1885⟩,⟨(R u127 Z2840 127),Z6460,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3827,Z7422,(R u1 Z201 1)⟩,⟨(R Z1153 u24 24),(R Z5019 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2121,(R (R (R Z5789 u42 42) u102 102) u106 106),Z2121,Z2121⟩,⟨(R Z3016 u106 106),Z6671,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4154 u102 102),(R Z7682 u116 116),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1343,Z5170,Z1343,Z1343⟩,⟨Z2368,Z5930,Z2368,Z2368⟩,⟨Z3217,Z6814,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4664 u42 42) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z5402 u42 42) u106 106),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2575 113),Z6124,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3394,Z6937,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,Z7135,(R u1 Z37 1)⟩,⟨(R Z966 u84 84),Z4899,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,Z5648,Z1931,Z1931⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6524 u94 94) u116 116),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z262,Z3868,Z7484,Z262⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R (R Z5039 u42 42) u76 76) u106 106),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R Z2237 u108 108),(R Z5808 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3063 127),Z6716,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4286 u42 42) u106 106),(R (R Z7720 u94 94) u116 116),(R u65 Z449 65)⟩,⟨(R Z1390 u95 95),Z5317,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2401,Z5996,Z2401,Z2401⟩,⟨(R u63 Z3241 63),(R Z6833 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z695,(R Z4733 u76 76),Z695,Z695⟩,⟨(R Z1737 u42 42),Z5439,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u20 Z2666 20),Z6168,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3456,(R Z6982 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3726,Z7297,Z88⟩,⟨Z1038,(R (R Z4943 u76 76) u102 102),Z1038,Z1038⟩,⟨Z2003,Z5707,Z2003,Z2003⟩,⟨(R u49 Z2930 49),(R Z6560 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3998,(R Z7594 u116 116),(R Z297 u102 102)⟩,⟨Z1268,Z5078,Z1268,Z1268⟩,⟨(R u44 (R Z2265 u42 42) 44),Z5831,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6738,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4406,Z7757,(R (R Z508 u76 76) u106 106)⟩,⟨Z1447,Z5342,Z1447,Z1447⟩,⟨(R u49 Z2511 49),Z6039,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),Z6862,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4764,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1797,(R (R Z5490 u42 42) u106 106),Z1797,Z1797⟩,⟨Z2750,Z6292,Z2750,Z2750⟩,⟨Z3517,Z7012,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3761,(R Z7351 u94 94),(R u20 Z158 20)⟩,⟨Z1084,(R Z4975 u76 76),Z1084,Z1084⟩,⟨(R u104 Z2076 104),(R (R Z5769 u42 42) u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2986 u42 42),Z6600,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4074 u76 76),(R (R Z7640 u94 94) u116 116),(R u79 Z346 79)⟩,⟨(R u18 Z1302 18),Z5149,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2341,(R (R Z5850 u42 42) u106 106),Z2341,Z2341⟩,⟨Z3177,Z6777,Z3177,Z3177⟩⟩,⟨⟨(R u44 Z569 44),Z4498,(R Z7815 u116 116),(R u44 Z569 44)⟩,⟨Z1506,(R (R (R Z5383 u42 42) u102 102) u106 106),Z1506,Z1506⟩,⟨(R u113 Z2537 113),Z6079,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R Z6898 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4819 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u44 Z1826 44),(R (R (R Z5552 u42 42) u102 102) u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2788,(R Z6408 u94 94),Z2788,Z2788⟩,⟨Z3572,(R Z7065 u116 116),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,Z7117,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4879,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1896,(R Z5621 u102 102),Z1896,Z1896⟩,⟨(R u127 Z2849 127),(R Z6483 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3831,Z7432,(R u65 Z225 65)⟩,⟨(R u88 Z1159 88),(R (R Z5023 u76 76) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2133 u106 106),(R Z5794 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3025 63),Z6695,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4178,(R Z7686 u116 116),Z406⟩,⟨Z1366,(R (R Z5174 u42 42) u106 106),Z1366,Z1366⟩,⟨Z2372,Z5959,Z2372,Z2372⟩,⟨(R Z3226 u94 94),(R Z6818 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z660 79),Z4674,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5409,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z6135,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3412,Z6944,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3680,Z7148,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u20 (R u18 Z973 18) 20),(R Z4907 u76 76),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨Z1941,(R (R Z5665 u42 42) u106 106),Z1941,Z1941⟩,⟨(R u104 Z2899 104),(R Z6531 u94 94),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z270,Z3877,Z7568,Z270⟩,⟨(R u88 Z1224 88),(R Z5044 u76 76),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u44 Z2247 44),(R Z5813 u102 102),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u44 Z3085 44),Z6721,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z459,Z4296,(R Z7729 u94 94),Z459⟩,⟨(R u20 Z1402 20),Z5323,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6008,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6838 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z704,(R Z4739 u76 76),Z704,Z704⟩,⟨(R Z1761 u102 102),Z5465,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2706 49),Z6248,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3463,(R (R Z6989 u94 94) u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3732,Z7324,(R u1 Z104 1)⟩,⟨Z1058,(R Z4947 u76 76),Z1058,Z1058⟩,⟨(R u104 Z2009 104),(R Z5756 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2946 113),Z6571,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4024 u42 42) u106 106),(R Z7609 u116 116),(R u15 Z309 15)⟩,⟨Z1285,Z5084,Z1285,Z1285⟩,⟨Z2300,(R (R Z5838 u42 42) u106 106),Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R Z6745 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,Z4422,(R Z7767 u116 116),Z512⟩,⟨Z1470,(R Z5354 u102 102),Z1470,Z1470⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6051,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3272 63),Z6879,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4789,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1808,Z5503,Z1808,Z1808⟩,⟨Z2767,Z6311,Z2767,Z2767⟩,⟨Z3525,Z7025,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z163,Z3767,Z7358,Z163⟩,⟨(R u18 Z1094 18),(R Z4989 u76 76),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5773 u42 42) u106 106),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z2991 u42 42),Z6616,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z375 u40 40),(R (R (R Z4095 u42 42) u76 76) u106 106),Z7644,(R Z375 u40 40)⟩,⟨Z1307,Z5153,Z1307,Z1307⟩,⟨Z2345,Z5857,Z2345,Z2345⟩,⟨Z3194,Z6783,Z3194,Z3194⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4564 u42 42) u106 106),(R Z7840 u116 116),(R u44 Z581 44)⟩,⟨Z1510,(R Z5387 u102 102),Z1510,Z1510⟩,⟨(R u49 Z2542 49),(R Z6089 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3326,Z6919,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z755 79),Z4836,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u44 Z1833 44),(R Z5558 u102 102),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2800 u102 102),Z6416,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3579,(R Z7071 u94 94),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3598,Z7098,(R u1 Z4 1)⟩,⟨(R u15 Z763 15),(R (R Z4861 u42 42) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1851 104),(R (R Z5569 u42 42) u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2805 u102 102),Z6443,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3794,(R Z7374 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1112,(R Z5000 u76 76),Z1112,Z1112⟩,⟨Z2096,Z5779,Z2096,Z2096⟩,⟨Z3004,Z6627,Z3004,Z3004⟩⟩,⟨⟨(R u88 Z382 88),(R Z4110 u76 76),Z7651,(R u88 Z382 88)⟩,⟨Z1330,(R Z5159 u102 102),Z1330,Z1330⟩,⟨Z2352,Z5863,Z2352,Z2352⟩,⟨Z3200,Z6792,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z622 15),(R Z4606 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1521 u32 32),Z5393,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u49 Z2547 49),Z6100,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,Z6928,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R (R Z7125 u94 94) u116 116),(R u65 Z29 65)⟩,⟨(R u18 (R Z889 u17 17) 18),(R (R Z4887 u42 42) u106 106),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R Z1918 u102 102),(R (R Z5634 u42 42) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2860,(R Z6499 u94 94),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z237 65),Z3848,(R Z7450 u116 116),(R u65 Z237 65)⟩,⟨Z1168,(R (R Z5028 u76 76) u102 102),Z1168,Z1168⟩,⟨(R u44 Z2192 44),(R (R (R Z5800 u42 42) u102 102) u106 106),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3049 127),(R Z6704 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4266,(R (R Z7694 u94 94) u116 116),(R u1 Z426 1)⟩,⟨Z1376,Z5179,Z1376,Z1376⟩,⟨Z2390,Z5980,Z2390,Z2390⟩,⟨(R u63 Z3233 63),Z6825,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z685,Z4698,Z685,Z685⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5415,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),Z6148,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3434,Z6970,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,(R Z7167 u116 116),(R u65 Z62 65)⟩,⟨(R u20 (R u18 Z985 18) 20),(R Z4916 u76 76),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨(R Z1948 u40 40),(R (R Z5690 u42 42) u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2914 49),Z6540,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z281,Z3882,(R (R Z7585 u94 94) u116 116),Z281⟩,⟨Z1242,(R Z5051 u76 76),Z1242,Z1242⟩,⟨(R u44 Z2252 44),(R (R Z5819 u42 42) u106 106),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3093,(R Z6728 u116 116),Z3093,Z3093⟩⟩,⟨⟨(R Z483 u42 42),Z4307,(R Z7738 u116 116),(R Z483 u42 42)⟩,⟨Z1410,(R Z5331 u102 102),Z1410,Z1410⟩,⟨Z2454,(R Z6020 u116 116),Z2454,Z2454⟩,⟨(R u127 Z3255 127),Z6847,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z715,(R Z4746 u76 76),Z715,Z715⟩,⟨Z1783,(R Z5477 u102 102),Z1783,Z1783⟩,⟨(R u113 Z2732 113),Z6264,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3489,Z6995,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3745,Z7333,(R u65 Z126 65)⟩,⟨Z1072,(R (R (R Z4959 u42 42) u76 76) u106 106),Z1072,Z1072⟩,⟨(R u104 Z2062 104),(R (R Z5761 u42 42) u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2956 113),Z6588,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4042,(R Z7630 u116 116),(R u79 Z331 79)⟩,⟨(R u18 Z1293 18),(R (R Z5108 u42 42) u106 106),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2327,(R (R Z5843 u42 42) u106 106),Z2327,Z2327⟩,⟨(R u127 Z3154 127),Z6767,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4458,(R Z7791 u116 116),(R u15 Z531 15)⟩,⟨Z1493,Z5376,Z1493,Z1493⟩,⟨(R u113 Z2529 113),(R Z6060 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3295 127),Z6886,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4794,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1814,(R Z5512 u102 102),Z1814,Z1814⟩,⟨Z2775,Z6335,Z2775,Z2775⟩,⟨Z3542,(R Z7035 u116 116),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z7106,(R u1 Z12 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R (R Z4869 u42 42) u102 102) u106 106),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1873,(R (R Z5591 u42 42) u106 106),Z1873,Z1873⟩,⟨(R u63 Z2826 63),Z6453,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3817,Z7397,(R u1 Z195 1)⟩,⟨Z1142,(R Z5016 u76 76),Z1142,Z1142⟩,⟨(R Z2107 u42 42),Z5785,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3013,(R Z6664 u116 116),Z3013,Z3013⟩⟩,⟨⟨(R u104 Z392 104),Z4134,(R Z7664 u116 116),(R u104 Z392 104)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5167,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2362,Z5871,Z2362,Z2362⟩,⟨Z3211,Z6809,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4660 u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5399 u42 42) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6119,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3380,Z6934,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3666,Z7129,(R u65 Z34 65)⟩,⟨(R u20 Z926 20),Z4893,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1923,Z5639,Z1923,Z1923⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6512 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z247,Z3861,(R Z7465 u116 116),Z247⟩,⟨(R u88 Z1211 88),(R (R (R Z5036 u42 42) u76 76) u106 106),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2231,(R Z5804 u102 102),Z2231,Z2231⟩,⟨(R u127 Z3057 127),Z6712,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4278 u102 102),(R Z7708 u94 94),(R u65 Z441 65)⟩,⟨Z1387,Z5189,Z1387,Z1387⟩,⟨(R Z2398 u102 102),Z5991,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3238 63),(R Z6829 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z691,Z4718,Z691,Z691⟩,⟨(R Z1734 u42 42),(R Z5422 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u20 Z2656 20),(R Z6160 u116 116),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3452,Z6978,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3704,Z7172,(R u65 Z68 65)⟩,⟨Z1023,(R Z4939 u76 76),Z1023,Z1023⟩,⟨Z1990,Z5702,Z1990,Z1990⟩,⟨(R u49 Z2926 49),Z6556,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z294,Z3978,Z7589,Z294⟩,⟨Z1264,(R Z5055 u76 76),Z1264,Z1264⟩,⟨(R u44 Z2262 44),Z5824,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R Z3119 u116 116),Z6735,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z502,Z4370,(R Z7745 u116 116),Z502⟩,⟨(R u96 Z1427 96),Z5335,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2503 u108 108),Z6028,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6855,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4758,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1789,Z5486,Z1789,Z1789⟩,⟨(R u113 Z2743 113),(R Z6284 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3496,Z7000,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R Z7343 u94 94),(R u65 Z130 65)⟩,⟨(R u18 Z1081 18),(R (R Z4970 u76 76) u102 102),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u104 Z2066 104),Z5766,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2972,Z6595,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z341 79),(R Z4060 u76 76),(R Z7634 u94 94),(R u79 Z341 79)⟩,⟨(R u18 Z1297 18),(R (R Z5120 u42 42) u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2338,(R (R Z5847 u42 42) u106 106),Z2338,Z2338⟩,⟨(R u127 Z3165 127),Z6773,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4486 u42 42) u106 106),Z7806,(R u79 Z556 79)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5380,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2534 113),Z6068,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z6891,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4806 u42 42) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u44 Z1820 44),Z5547,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2779,Z6347,Z2779,Z2779⟩,⟨Z3559,(R Z7057 u94 94),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,Z7114,(R u65 Z21 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4874 u102 102),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1892,Z5615,Z1892,Z1892⟩,⟨(R u127 Z2841 127),Z6463,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3828,(R Z7423 u94 94),(R u1 Z211 1)⟩,⟨(R Z1154 u24 24),(R Z5020 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2125,(R Z5790 u102 102),Z2125,Z2125⟩,⟨(R Z3017 u106 106),Z6672,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4164 u42 42) u106 106),Z7683,(R u88 Z396 88)⟩,⟨Z1362,Z5171,Z1362,Z1362⟩,⟨(R Z2369 u42 42),(R Z5942 u116 116),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3220,(R Z6815 u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4668 u42 42) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5404,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6128 u94 94),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3395,Z6938,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3674,Z7136,(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z967 u84 84),Z4900,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1932,Z5650,Z1932,Z1932⟩,⟨(R u104 Z2888 104),(R Z6527 u94 94),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z263,Z3873,(R Z7486 u116 116),Z263⟩,⟨(R u88 Z1218 88),(R (R (R Z5040 u42 42) u76 76) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2238 u108 108),(R Z5810 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3068,Z6718,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z450 65),Z4290,(R Z7721 u94 94),(R u65 Z450 65)⟩,⟨(R Z1392 u95 95),(R Z5318 u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5999,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3244 63),(R Z6835 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z696,(R Z4735 u76 76),Z696,Z696⟩,⟨Z1754,Z5441,Z1754,Z1754⟩,⟨(R u20 Z2667 20),Z6236,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3458,(R Z6984 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3727,(R Z7304 u116 116),(R u1 Z91 1)⟩,⟨(R Z1045 u17 17),(R Z4944 u76 76),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u104 Z2004 104),(R Z5753 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2932 49),Z6563,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z298 u102 102),Z4002,Z7595,(R Z298 u102 102)⟩,⟨Z1273,(R Z5079 u102 102),Z1273,Z1273⟩,⟨(R u44 (R Z2266 u42 42) 44),Z5832,(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6739,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4410,(R Z7763 u116 116),(R (R Z509 u76 76) u106 106)⟩,⟨Z1452,(R (R Z5345 u42 42) u106 106),Z1452,Z1452⟩,⟨(R u49 Z2514 49),Z6040,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3267 63),(R Z6871 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4784,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1798,(R (R Z5491 u42 42) u106 106),Z1798,Z1798⟩,⟨Z2753,Z6300,Z2753,Z2753⟩,⟨Z3521,(R Z7013 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z159,Z3762,Z7353,Z159⟩,⟨Z1085,(R (R (R Z4984 u42 42) u76 76) u106 106),Z1085,Z1085⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z5770 u42 42) u106 106),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R Z2988 u42 42),Z6607,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z349,(R (R Z4086 u76 76) u102 102),(R Z7641 u94 94),Z349⟩,⟨(R u18 Z1303 18),(R (R Z5150 u42 42) u106 106),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2342,(R (R Z5851 u42 42) u106 106),Z2342,Z2342⟩,⟨Z3182,Z6778,Z3182,Z3182⟩⟩,⟨⟨(R u44 Z578 44),Z4502,(R Z7816 u116 116),(R u44 Z578 44)⟩,⟨Z1507,(R Z5384 u102 102),Z1507,Z1507⟩,⟨(R u113 Z2538 113),Z6080,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,Z6899,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z750 79),Z4820,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u44 Z1827 44),(R Z5553 u102 102),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2790,Z6411,Z2790,Z2790⟩,⟨Z3575,Z7067,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R Z7118 u94 94),(R u65 Z25 65)⟩,⟨(R u20 (R u18 Z875 18) 20),(R (R Z4883 u42 42) u106 106),(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨Z1897,(R Z5623 u102 102),Z1897,Z1897⟩,⟨(R u127 Z2850 127),Z6488,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3832,(R Z7434 u94 94),(R u65 Z226 65)⟩,⟨(R u88 Z1161 88),(R (R Z5024 u76 76) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2134 u106 106),(R (R (R Z5796 u42 42) u102 102) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3031 63),Z6696,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4182,Z7687,(R u1 Z408 1)⟩,⟨Z1369,(R (R Z5175 u42 42) u106 106),Z1369,Z1369⟩,⟨(R Z2374 u42 42),Z5960,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R Z3227 u94 94),Z6819,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z669,Z4678,Z669,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5411,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z6136,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,(R Z6960 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3682,(R Z7149 u116 116),(R u1 Z42 1)⟩,⟨(R u20 (R u18 Z974 18) 20),(R Z4911 u76 76),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z1942,Z5666,Z1942,Z1942⟩,⟨(R u88 Z2900 88),(R Z6532 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z271,Z3878,(R Z7575 u116 116),Z271⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5045 u76 76),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u44 Z2248 44),(R Z5814 u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3086,Z6722,Z3086,Z3086⟩⟩,⟨⟨Z471,Z4298,(R (R Z7730 u94 94) u116 116),Z471⟩,⟨(R u20 Z1403 20),Z5325,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6015,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),Z6839,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z706,(R Z4741 u76 76),Z706,Z706⟩,⟨(R Z1762 u106 106),(R (R Z5466 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2707 49),(R Z6252 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3464,(R Z6990 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R Z7329 u116 116),(R u65 Z115 65)⟩,⟨Z1059,(R Z4948 u76 76),Z1059,Z1059⟩,⟨(R u104 Z2010 104),(R Z5757 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2947 113),Z6572,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4026,Z7611,(R u15 Z315 15)⟩,⟨Z1286,Z5087,Z1286,Z1286⟩,⟨Z2317,(R (R Z5839 u42 42) u106 106),Z2317,Z2317⟩,⟨(R u63 Z3140 63),Z6746,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4434 u102 102),Z7768,(R u15 Z518 15)⟩,⟨Z1471,(R (R Z5356 u42 42) u106 106),Z1471,Z1471⟩,⟨(R u113 Z2525 113),Z6052,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),(R Z6881 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4790 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1809,Z5504,Z1809,Z1809⟩,⟨Z2768,Z6312,Z2768,Z2768⟩,⟨Z3536,(R Z7031 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z174,Z3771,(R Z7359 u116 116),Z174⟩,⟨(R u18 Z1095 18),(R Z4990 u76 76),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u104 Z2081 104),Z5774,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2992,(R Z6619 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z4096 u42 42) u76 76) u106 106),Z7646,(R (R Z376 u24 24) u40 40)⟩,⟨(R u18 Z1308 18),Z5154,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2347,Z5858,Z2347,Z2347⟩,⟨Z3195,Z6785,Z3195,Z3195⟩⟩,⟨⟨(R u44 Z585 44),Z4566,(R Z7841 u116 116),(R u44 Z585 44)⟩,⟨Z1517,(R Z5388 u102 102),Z1517,Z1517⟩,⟨(R u49 Z2543 49),(R Z6091 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3327,Z6920,Z3327,Z3327⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z4842 u42 42) u106 106),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1834,(R (R Z5559 u42 42) u106 106),Z1834,Z1834⟩,⟨Z2801,Z6419,Z2801,Z2801⟩,⟨Z3589,(R Z7079 u116 116),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3601,Z7099,(R u1 Z5 1)⟩,⟨(R u15 Z765 15),Z4863,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z1857 104),(R (R Z5570 u42 42) u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2806,Z6444,Z2806,Z2806⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3810,(R Z7392 u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1118 88),(R (R Z5012 u76 76) u102 102),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2099,Z5780,Z2099,Z2099⟩,⟨Z3006,Z6628,Z3006,Z3006⟩⟩,⟨⟨(R u88 Z385 88),(R Z4114 u76 76),(R Z7657 u116 116),(R u88 Z385 88)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5161 u102 102),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2356,Z5865,Z2356,Z2356⟩,⟨Z3201,Z6806,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4624 u42 42) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1522 u32 32),Z5395,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6107,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3372,(R Z6929 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R Z7126 u94 94),(R u65 Z30 65)⟩,⟨Z917,(R (R Z4888 u42 42) u106 106),Z917,Z917⟩,⟨(R Z1919 u102 102),(R (R Z5635 u42 42) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2870,(R Z6500 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z238 65),Z3849,Z7451,(R u65 Z238 65)⟩,⟨Z1171,(R (R (R Z5029 u42 42) u76 76) u106 106),Z1171,Z1171⟩,⟨(R u44 Z2198 44),(R (R (R Z5801 u42 42) u102 102) u106 106),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3050 127),(R Z6707 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4274,(R Z7695 u94 94),(R u65 Z434 65)⟩,⟨Z1377,Z5183,Z1377,Z1377⟩,⟨(R (R Z2395 u102 102) u106 106),Z5984,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3234 63),(R Z6826 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z688,Z4702,Z688,Z688⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5417,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),Z6155,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3436,(R Z6971 u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3699,Z7168,(R u65 Z63 65)⟩,⟨(R u20 (R u18 Z986 18) 20),(R Z4917 u76 76),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨(R Z1950 u40 40),(R (R Z5692 u42 42) u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2917 49),Z6547,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z284,Z3884,(R Z7586 u94 94),Z284⟩,⟨(R Z1259 u17 17),(R Z5052 u76 76),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u44 Z2259 44),(R (R Z5820 u42 42) u106 106),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3101,Z6729,Z3101,Z3101⟩⟩,⟨⟨(R Z484 u42 42),Z4310,Z7739,(R Z484 u42 42)⟩,⟨(R u20 Z1414 20),Z5332,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R Z2478 u40 40),Z6023,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3257 127),Z6850,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4747 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1786,(R Z5478 u102 102),Z1786,Z1786⟩,⟨(R u113 Z2733 113),Z6272,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3491,Z6997,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3746,Z7339,(R u65 Z127 65)⟩,⟨Z1074,(R Z4964 u76 76),Z1074,Z1074⟩,⟨(R u104 Z2063 104),Z5762,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2958 113),(R Z6589 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4046,(R Z7631 u116 116),(R u79 Z334 79)⟩,⟨Z1294,Z5109,Z1294,Z1294⟩,⟨Z2328,(R (R Z5844 u42 42) u106 106),Z2328,Z2328⟩,⟨(R u127 Z3162 127),(R Z6768 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4462,(R Z7794 u116 116),(R u79 Z550 79)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5377,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2530 113),Z6063,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3296 127),Z6888,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4795,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1815,(R (R Z5514 u42 42) u106 106),Z1815,Z1815⟩,⟨Z2776,Z6336,Z2776,Z2776⟩,⟨Z3543,Z7036,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3632,(R Z7107 u94 94),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z788 79),(R Z4871 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1879,Z5594,Z1879,Z1879⟩,⟨(R u127 Z2834 127),Z6455,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3823,Z7413,(R u1 Z199 1)⟩,⟨(R Z1150 u24 24),(R Z5017 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2108 u42 42),Z5787,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3014 u106 106),Z6667,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u88 Z393 88),Z4138,Z7665,(R u88 Z393 88)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5168,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2363,Z5872,Z2363,Z2363⟩,⟨Z3214,Z6810,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4662 u42 42) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5400 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2572 113),Z6120,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,(R Z6935 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z35,Z3668,Z7133,Z35⟩,⟨(R Z964 u84 84),Z4894,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1929,Z5643,Z1929,Z1929⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6519 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z249,Z3862,Z7466,Z249⟩,⟨(R u88 Z1212 88),(R (R (R Z5037 u42 42) u76 76) u106 106),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2235,(R Z5805 u102 102),Z2235,Z2235⟩,⟨(R u127 Z3061 127),Z6713,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4282,(R (R Z7709 u94 94) u116 116),(R u65 Z446 65)⟩,⟨(R Z1388 u95 95),Z5190,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2399 u102 102) u106 106),Z5992,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3239 63),(R Z6830 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z693,Z4722,Z693,Z693⟩,⟨Z1735,(R (R Z5424 u42 42) u106 106),Z1735,Z1735⟩,⟨Z2664,Z6163,Z2664,Z2664⟩,⟨Z3454,(R Z6979 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3706,Z7294,(R u65 Z70 65)⟩,⟨Z1025,(R Z4940 u76 76),Z1025,Z1025⟩,⟨(R Z2001 u40 40),Z5703,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2927 49),(R Z6557 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3986,Z7591,(R Z295 u102 102)⟩,⟨Z1265,(R Z5056 u76 76),Z1265,Z1265⟩,⟨(R u44 (R Z2263 u42 42) 44),Z5828,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨(R Z3120 u108 108),Z6736,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z506 u76 76),Z4374,Z7746,(R Z506 u76 76)⟩,⟨(R u96 Z1433 96),Z5336,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u49 Z2509 49),Z6031,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,(R Z6860 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R Z722 u94 94),Z4760,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1791,(R (R Z5488 u42 42) u106 106),Z1791,Z1791⟩,⟨(R u113 Z2744 113),Z6288,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3508,(R Z7006 u116 116),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z139,Z3759,(R Z7349 u94 94),Z139⟩,⟨(R u18 Z1082 18),(R (R (R Z4972 u42 42) u76 76) u106 106),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u104 Z2073 104),Z5767,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2976,Z6596,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z343 79),(R Z4066 u76 76),(R Z7637 u94 94),(R u79 Z343 79)⟩,⟨Z1298,(R (R Z5131 u42 42) u106 106),Z1298,Z1298⟩,⟨Z2339,(R (R Z5848 u42 42) u106 106),Z2339,Z2339⟩,⟨(R u127 Z3166 127),Z6775,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4488 u42 42) u106 106),(R Z7812 u116 116),(R u79 Z557 79)⟩,⟨(R Z1499 u95 95),Z5381,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2535 113),Z6069,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z6893,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4816,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1821,Z5548,Z1821,Z1821⟩,⟨Z2781,Z6348,Z2781,Z2781⟩,⟨Z3560,Z7058,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R Z7115 u116 116),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4876 u42 42) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1893,Z5616,Z1893,Z1893⟩,⟨(R u127 Z2846 127),Z6464,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3829,Z7424,(R u1 Z213 1)⟩,⟨(R u88 Z1156 88),(R (R Z5021 u76 76) u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2130 u106 106),(R Z5791 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3018,(R Z6691 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4166,Z7684,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1363,(R (R Z5172 u42 42) u106 106),Z1363,Z1363⟩,⟨(R Z2370 u42 42),Z5955,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3224,Z6816,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4670 u42 42) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5406,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨Z2594,Z6131,Z2594,Z2594⟩,⟨Z3397,Z6942,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R Z7142 u116 116),(R u1 Z39 1)⟩,⟨Z969,Z4901,Z969,Z969⟩,⟨Z1933,Z5652,Z1933,Z1933⟩,⟨(R u88 Z2889 88),(R Z6528 u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z267,Z3874,(R Z7487 u116 116),Z267⟩,⟨(R u96 (R u88 Z1222 88) 96),(R (R (R Z5041 u42 42) u76 76) u106 106),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨(R Z2240 u108 108),(R Z5811 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3071,Z6719,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z452 65),Z4292,(R (R Z7727 u94 94) u116 116),(R u65 Z452 65)⟩,⟨(R Z1393 u95 95),Z5319,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6000,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z6836 u94 94) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z697,(R Z4737 u76 76),Z697,Z697⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5447 u42 42) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2668,Z6243,Z2668,Z2668⟩,⟨Z3460,(R Z6986 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3729,(R Z7321 u94 94),(R u1 Z92 1)⟩,⟨(R Z1046 u17 17),(R (R (R Z4945 u42 42) u76 76) u106 106),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u104 Z2006 104),(R (R (R Z5754 u42 42) u102 102) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2940 113),Z6567,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4014 u102 102),Z7596,(R Z299 u102 102)⟩,⟨Z1282,(R (R Z5081 u42 42) u106 106),Z1282,Z1282⟩,⟨(R u44 (R Z2268 u42 42) 44),Z5833,(R u44 (R Z2268 u42 42) 44),(R u44 (R Z2268 u42 42) 44)⟩,⟨Z3124,Z6740,Z3124,Z3124⟩⟩,⟨⟨(R Z510 u106 106),Z4418,Z7764,(R Z510 u106 106)⟩,⟨Z1455,Z5348,Z1455,Z1455⟩,⟨(R u49 Z2515 49),Z6043,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),Z6872,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4785,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1799,(R (R Z5492 u42 42) u106 106),Z1799,Z1799⟩,⟨Z2755,(R Z6307 u94 94),Z2755,Z2755⟩,⟨Z3522,Z7014,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3763,Z7354,(R u20 Z160 20)⟩,⟨Z1086,(R Z4987 u76 76),Z1086,Z1086⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5771 u42 42) u106 106),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R Z2989 u42 42),Z6608,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z353,(R (R Z4088 u76 76) u102 102),(R Z7642 u94 94),Z353⟩,⟨(R u18 Z1305 18),Z5151,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2343,(R (R Z5852 u42 42) u106 106),Z2343,Z2343⟩,⟨Z3184,Z6781,Z3184,Z3184⟩⟩,⟨⟨Z579,Z4506,Z7817,Z579⟩,⟨Z1508,(R Z5385 u102 102),Z1508,Z1508⟩,⟨(R u113 Z2540 113),Z6087,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,Z6900,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z751 79),Z4822,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1828,(R Z5555 u102 102),Z1828,Z1828⟩,⟨Z2794,Z6412,Z2794,Z2794⟩,⟨Z3577,Z7069,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R Z7119 u94 94),(R u65 Z26 65)⟩,⟨(R u20 (R u18 Z876 18) 20),(R (R Z4884 u42 42) u106 106),(R u20 (R u18 Z876 18) 20),(R u20 (R u18 Z876 18) 20)⟩,⟨Z1911,Z5628,Z1911,Z1911⟩,⟨(R u127 Z2852 127),Z6492,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3842,(R Z7440 u94 94),(R u65 Z227 65)⟩,⟨(R u88 Z1162 88),(R (R Z5025 u76 76) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2135,(R (R (R Z5797 u42 42) u102 102) u106 106),Z2135,Z2135⟩,⟨(R u63 Z3036 63),Z6699,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4186,(R Z7688 u94 94),(R u1 Z411 1)⟩,⟨Z1370,(R (R Z5176 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2377,Z5967,Z2377,Z2377⟩,⟨(R Z3228 u94 94),Z6820,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z671,Z4682,Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5412,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),Z6139,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,Z6961,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3684,Z7150,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u20 Z979 20),(R (R Z4912 u76 76) u102 102),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1943,(R (R (R Z5673 u42 42) u102 102) u106 106),Z1943,Z1943⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6535,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z272,Z3879,Z7577,Z272⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5046 u76 76),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u44 Z2249 44),(R Z5816 u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u44 Z3087 44),Z6723,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z480,Z4300,(R (R Z7731 u94 94) u116 116),Z480⟩,⟨Z1404,Z5327,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6016,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),Z6840,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z708,(R (R Z4742 u76 76) u102 102),Z708,Z708⟩,⟨(R (R Z1763 u102 102) u106 106),Z5471,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2719 49),Z6255,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3465,(R Z6991 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,Z7330,(R u65 Z116 65)⟩,⟨Z1063,(R Z4950 u76 76),Z1063,Z1063⟩,⟨(R u104 Z2013 104),(R Z5758 u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2952 113),Z6579,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4030,(R Z7620 u116 116),(R u15 Z318 15)⟩,⟨Z1287,Z5092,Z1287,Z1287⟩,⟨Z2318,(R (R Z5840 u42 42) u106 106),Z2318,Z2318⟩,⟨(R u127 Z3151 127),Z6747,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4444 u42 42) u106 106),(R Z7773 u116 116),(R u15 Z519 15)⟩,⟨Z1490,(R Z5373 u102 102),Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z6055,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),(R Z6882 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4791,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1811,Z5506,Z1811,Z1811⟩,⟨Z2769,Z6315,Z2769,Z2769⟩,⟨Z3538,Z7032,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3773,Z7360,(R (R Z188 u76 76) u84 84)⟩,⟨Z1096,(R Z4992 u76 76),Z1096,Z1096⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5775,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z2995,(R Z6620 u116 116),Z2995,Z2995⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4098 u76 76),Z7648,(R (R Z377 u24 24) u40 40)⟩,⟨Z1317,Z5155,Z1317,Z1317⟩,⟨Z2348,Z5859,Z2348,Z2348⟩,⟨Z3196,Z6789,Z3196,Z3196⟩⟩,⟨⟨Z586,Z4568,(R Z7850 u116 116),Z586⟩,⟨Z1518,(R Z5389 u102 102),Z1518,Z1518⟩,⟨(R u49 Z2544 49),(R Z6092 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3335,(R Z6921 u94 94),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z759 15),Z4845,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u44 Z1838 44),(R (R Z5566 u42 42) u106 106),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2802 u102 102),Z6420,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3591,Z7080,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3602,(R Z7104 u116 116),(R u1 Z8 1)⟩,⟨(R u15 Z767 15),Z4864,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5571 u42 42) u106 106),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u63 Z2814 63),(R Z6451 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3813,(R Z7395 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R (R Z5014 u42 42) u76 76) u106 106),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R Z2104 u42 42),Z5781,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3009,Z6660,Z3009,Z3009⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4118 u76 76),Z7658,(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5165 u42 42) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2357,Z5869,Z2357,Z2357⟩,⟨Z3208,(R Z6807 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4652 u42 42) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1525,(R (R Z5397 u42 42) u106 106),Z1525,Z1525⟩,⟨(R u49 Z2549 49),Z6108,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,Z6930,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R Z7127 u94 94),(R u65 Z31 65)⟩,⟨(R u20 Z922 20),Z4890,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1920 u102 102),(R (R Z5636 u42 42) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2880 u40 40),(R Z6503 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3854,Z7452,(R u65 Z239 65)⟩,⟨(R Z1181 u95 95),(R Z5032 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2229,(R Z5802 u102 102),Z2229,Z2229⟩,⟨(R u127 Z3051 127),(R Z6708 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4275,(R Z7696 u94 94),(R u65 Z437 65)⟩,⟨Z1381,Z5187,Z1381,Z1381⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5985 u94 94),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3235 63),Z6827,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z689,Z4710,Z689,Z689⟩,⟨Z1712,Z5418,Z1712,Z1712⟩,⟨(R Z2645 u116 116),Z6156,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3437,Z6972,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3701,(R Z7170 u116 116),(R u65 Z65 65)⟩,⟨(R u20 Z990 20),(R Z4937 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1977,Z5694,Z1977,Z1977⟩,⟨(R u49 Z2920 49),Z6548,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z287,Z3886,(R Z7587 u94 94),Z287⟩,⟨(R Z1260 u17 17),(R Z5053 u76 76),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u44 Z2260 44),(R (R Z5822 u42 42) u106 106),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3110,Z6730,Z3110,Z3110⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4342 u42 42) u106 106),Z7740,(R Z485 u42 42)⟩,⟨(R u96 Z1421 96),(R (R Z5333 u42 42) u106 106),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u104 Z2494 104),Z6024,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3258 127),(R Z6853 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z719,(R Z4749 u76 76),Z719,Z719⟩,⟨Z1787,(R Z5479 u102 102),Z1787,Z1787⟩,⟨(R u113 Z2738 113),Z6280,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3493,(R Z6998 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3749,(R Z7340 u116 116),(R u65 Z128 65)⟩,⟨Z1075,(R Z4965 u76 76),Z1075,Z1075⟩,⟨(R u104 Z2064 104),Z5763,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2965,(R Z6591 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z335 79),(R Z4050 u76 76),Z7632,(R u79 Z335 79)⟩,⟨Z1295,Z5111,Z1295,Z1295⟩,⟨Z2329,(R (R Z5845 u42 42) u106 106),Z2329,Z2329⟩,⟨(R u127 Z3163 127),Z6769,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4466,(R Z7795 u116 116),(R u79 Z551 79)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5378,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2531 113),Z6064,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z6889,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4797,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,(R Z5542 u102 102),Z1817,Z1817⟩,⟨Z2777,(R Z6339 u116 116),Z2777,Z2777⟩,⟨Z3553,Z7055,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,Z7108,(R u65 Z19 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4872 u102 102),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1880,(R Z5608 u102 102),Z1880,Z1880⟩,⟨(R u127 Z2837 127),Z6456,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3826,(R Z7420 u116 116),(R u1 Z200 1)⟩,⟨(R Z1151 u24 24),(R Z5018 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2109,Z5788,Z2109,Z2109⟩,⟨(R Z3015 u106 106),Z6668,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u104 Z394 104),Z4142,Z7676,(R u104 Z394 104)⟩,⟨Z1341,Z5169,Z1341,Z1341⟩,⟨Z2364,Z5882,Z2364,Z2364⟩,⟨Z3215,Z6812,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4663 u42 42) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5401 u42 42) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2573 113),Z6123,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3393,Z6936,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,(R Z7134 u116 116),(R u1 Z36 1)⟩,⟨(R Z965 u84 84),Z4898,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1930,Z5647,Z1930,Z1930⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6523 u94 94) u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z261,Z3866,(R Z7483 u116 116),Z261⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R (R Z5038 u42 42) u76 76) u106 106),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R Z2236 u108 108),(R Z5807 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3062 127),Z6715,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4284,(R Z7710 u94 94),(R u65 Z447 65)⟩,⟨(R Z1389 u95 95),Z5313,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2400 u102 102) u106 106),Z5995,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3240 63),(R Z6831 u94 94),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z694,Z4726,Z694,Z694⟩,⟨(R Z1736 u42 42),(R (R Z5436 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u20 Z2665 20),Z6164,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3455,Z6980,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3725,(R Z7296 u94 94),(R Z87 u82 82)⟩,⟨Z1037,(R Z4942 u76 76),Z1037,Z1037⟩,⟨(R Z2002 u40 40),Z5705,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2929 49),(R Z6559 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3994,Z7593,(R Z296 u102 102)⟩,⟨Z1267,Z5074,Z1267,Z1267⟩,⟨(R u44 (R Z2264 u42 42) 44),Z5829,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6737 u94 94),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4398,(R Z7756 u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5339,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2510 49),Z6032,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),Z6861,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4761 u42 42) u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1796,(R (R Z5489 u42 42) u106 106),Z1796,Z1796⟩,⟨(R u113 Z2745 113),Z6291,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3510,Z7007,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z141,Z3760,(R (R Z7350 u94 94) u116 116),Z141⟩,⟨(R u18 Z1083 18),(R Z4973 u76 76),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u104 Z2074 104),(R (R Z5768 u42 42) u106 106),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2978,Z6599,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z344 79),(R Z4070 u76 76),(R Z7639 u94 94),(R u79 Z344 79)⟩,⟨(R u18 Z1299 18),(R Z5148 u102 102),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2340,(R (R Z5849 u42 42) u106 106),Z2340,Z2340⟩,⟨Z3175,(R Z6776 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R Z562 u76 76),Z4490,Z7813,(R Z562 u76 76)⟩,⟨Z1505,(R Z5382 u102 102),Z1505,Z1505⟩,⟨(R u113 Z2536 113),Z6071,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,Z6895,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z747 79),(R Z4817 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1822,Z5550,Z1822,Z1822⟩,⟨Z2783,(R Z6405 u94 94),Z2783,Z2783⟩,⟨Z3561,Z7060,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,Z7116,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4877,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1894,(R (R (R Z5618 u42 42) u102 102) u106 106),Z1894,Z1894⟩,⟨(R u127 Z2847 127),Z6472,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R Z7431 u116 116),(R u65 Z221 65)⟩,⟨(R u88 Z1158 88),(R (R (R (R Z5022 u42 42) u76 76) u102 102) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2131 u106 106),(R Z5792 u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3024 63),(R Z6692 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4174,(R Z7685 u116 116),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1364,(R (R Z5173 u42 42) u106 106),Z1364,Z1364⟩,⟨(R Z2371 u42 42),Z5956,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R Z3225 u94 94),Z6817,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4672 u42 42) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5408,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z6132,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3399,(R Z6943 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3679,Z7146,(R u1 Z40 1)⟩,⟨(R u20 (R u18 Z972 18) 20),Z4903,(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z1934,(R Z5663 u102 102),Z1934,Z1934⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6529 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z268,Z3875,(R Z7567 u94 94),Z268⟩,⟨(R u96 (R u88 Z1223 88) 96),(R Z5043 u76 76),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨Z2241,(R Z5812 u102 102),Z2241,Z2241⟩,⟨(R u44 Z3083 44),(R Z6720 u94 94),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z455,Z4294,(R Z7728 u94 94),Z455⟩,⟨Z1394,(R (R Z5320 u42 42) u106 106),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6007,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R Z6837 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z702,(R Z4738 u76 76),Z702,Z702⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5464 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2700,Z6244,Z2700,Z2700⟩,⟨Z3462,(R Z6988 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3730,Z7322,(R u1 Z101 1)⟩,⟨(R Z1048 u17 17),(R Z4946 u76 76),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u104 Z2007 104),(R Z5755 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2943 113),Z6568,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4022 u42 42) u106 106),(R Z7602 u116 116),(R u15 Z308 15)⟩,⟨Z1283,Z5083,Z1283,Z1283⟩,⟨Z2295,Z5835,Z2295,Z2295⟩,⟨(R u63 Z3127 63),Z6744,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4419,(R Z7766 u116 116),(R (R Z511 u76 76) u106 106)⟩,⟨Z1465,Z5350,Z1465,Z1465⟩,⟨(R u49 Z2518 49),Z6044,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),(R Z6878 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4786,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1800,(R (R Z5493 u42 42) u106 106),Z1800,Z1800⟩,⟨Z2762,(R Z6308 u94 94),Z2762,Z2762⟩,⟨Z3524,(R Z7024 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3765,Z7356,(R u20 Z161 20)⟩,⟨(R u18 Z1093 18),(R Z4988 u76 76),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z5772 u42 42) u106 106),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R Z2990 u42 42),Z6615,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z374 u24 24),(R (R (R Z4094 u42 42) u76 76) u106 106),Z7643,(R Z374 u24 24)⟩,⟨(R u18 Z1306 18),Z5152,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2344,Z5853,Z2344,Z2344⟩,⟨Z3193,(R Z6782 u94 94),Z3193,Z3193⟩⟩,⟨⟨(R u44 Z580 44),Z4510,(R Z7837 u116 116),(R u44 Z580 44)⟩,⟨Z1509,(R Z5386 u102 102),Z1509,Z1509⟩,⟨Z2541,Z6088,Z2541,Z2541⟩,⟨Z3325,Z6917,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4831 u42 42) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u44 Z1832 44),(R Z5556 u102 102),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2797,Z6415,Z2797,Z2797⟩,⟨Z3578,Z7070,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3647,(R Z7120 u94 94),(R u65 Z27 65)⟩,⟨(R u20 (R u18 Z878 18) 20),(R (R Z4885 u42 42) u106 106),(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨Z1912,(R (R Z5632 u42 42) u106 106),Z1912,Z1912⟩,⟨Z2855,(R Z6495 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z232 65),Z3843,(R (R Z7441 u94 94) u116 116),(R u65 Z232 65)⟩,⟨(R u88 Z1165 88),(R (R Z5026 u76 76) u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2189,(R (R (R Z5798 u42 42) u102 102) u106 106),Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z6700,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4258,(R Z7689 u94 94),(R u1 Z414 1)⟩,⟨Z1371,(R (R Z5177 u42 42) u106 106),Z1371,Z1371⟩,⟨Z2378,Z5968,Z2378,Z2378⟩,⟨(R Z3229 u94 94),Z6821,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z678,Z4686,Z678,Z678⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5413,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),Z6140,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,(R Z6968 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,(R Z7160 u116 116),(R u1 Z44 1)⟩,⟨(R u20 Z980 20),(R (R (R Z4914 u42 42) u76 76) u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1944,Z5683,Z1944,Z1944⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6536,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z273,Z3880,(R Z7578 u94 94),Z273⟩,⟨Z1235,(R Z5047 u76 76),Z1235,Z1235⟩,⟨(R u44 Z2250 44),(R (R Z5817 u42 42) u106 106),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u44 Z3088 44),Z6725,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R Z481 u42 42),Z4302,(R Z7732 u94 94),(R Z481 u42 42)⟩,⟨(R u20 Z1408 20),Z5328,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6017 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),(R Z6845 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z710,(R (R (R Z4744 u42 42) u76 76) u106 106),Z710,Z710⟩,⟨Z1765,Z5472,Z1765,Z1765⟩,⟨(R u113 Z2727 113),Z6256,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3467,Z6992,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,Z7331,(R u65 Z117 65)⟩,⟨Z1070,(R Z4951 u76 76),Z1070,Z1070⟩,⟨Z2029,(R Z5759 u102 102),Z2029,Z2029⟩,⟨(R u113 Z2953 113),Z6580,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4034,(R Z7627 u116 116),(R u15 Z320 15)⟩,⟨Z1288,(R (R Z5095 u42 42) u106 106),Z1288,Z1288⟩,⟨Z2319,(R (R Z5841 u42 42) u106 106),Z2319,Z2319⟩,⟨(R u127 Z3152 127),Z6764,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4450,Z7774,(R u15 Z524 15)⟩,⟨Z1491,Z5374,Z1491,Z1491⟩,⟨(R u113 Z2527 113),Z6056,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3293 127),Z6883,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4792 u42 42) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1812,Z5508,Z1812,Z1812⟩,⟨Z2773,Z6316,Z2773,Z2773⟩,⟨Z3539,Z7033,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3774,Z7361,(R Z189 u76 76)⟩,⟨(R u88 Z1105 88),(R (R (R Z4995 u42 42) u76 76) u106 106),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2083,Z5777,Z2083,Z2083⟩,⟨Z2998,Z6623,Z2998,Z2998⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4102 u76 76),(R Z7649 u116 116),(R (R Z378 u24 24) u40 40)⟩,⟨Z1318,(R Z5157 u102 102),Z1318,Z1318⟩,⟨Z2350,Z5860,Z2350,Z2350⟩,⟨Z3197,(R Z6790 u116 116),Z3197,Z3197⟩⟩,⟨⟨Z618,(R (R (R Z4594 u42 42) u102 102) u106 106),(R Z7852 u116 116),Z618⟩,⟨Z1519,(R (R Z5390 u42 42) u106 106),Z1519,Z1519⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6095,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3341,Z6922,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z760 15),(R Z4859 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1845 104),(R (R Z5567 u42 42) u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2803 u102 102),Z6428,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3593,(R Z7096 u94 94),Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39373 ok39373)
