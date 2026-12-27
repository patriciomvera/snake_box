import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s35599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227987) (lf 909835981346619448) (lf 57349)) (node (lf 1035927981531652258) (lf 102266124582956) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1941701) (lf 120952655151140) (lf 1941701) (lf 1941701)) (node (lf 8855513644349823500462) (lf 8560054939110678544396) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033517067) (lf 774708756574732316) (lf 8707908156658962727000) (lf 5033517067)) (node (lf 11745468561) (lf 864791189650931766) (lf 11745468561) (lf 11745468561)) (node (lf 103367511432038939215052822) (lf 134155384815672) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130803) (lf 972858889278521364) (lf 16712130803) (lf 16712130803))) (node (node (lf 10134659219) (lf 10939433032) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161190) (lf 14362001492) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827035) (lf 1098999263142862940) (lf 1827035) (lf 1827035)) (node (lf 1153060609606910172) (lf 120952453529636) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 6241394717) (lf 6862963500321660567580) (lf 6241394717) (lf 6241394717)) (node (lf 1630403) (lf 765688908842614796) (lf 1630403) (lf 1630403)) (node (lf 136905372803303) (lf 945830694041878536) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277077) (lf 8560181054193896308774) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335431) (lf 3178845) (lf 990910671452045368) (lf 1335431)) (node (lf 1333122668064702472) (lf 131952938975276) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 16040714439) (lf 1004418176765280294) (lf 16040714439) (lf 16040714439)) (node (lf 17248952553) (lf 9002893890470824935436) (lf 17248952553) (lf 17248952553))) (node (node (lf 9887652997286160605194) (lf 1134996726765027356) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 92487031301390908245950482) (lf 9298023806540972556346) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106603593) (lf 1099000917779185732) (lf 48934106603593) (lf 48934106603593)) (node (lf 113643749955258445950943320) (lf 8117513229723985657876) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 83418980840616371454885892) (lf 136347495596067) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001260109995) (lf 138554572243056) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 8707493781512778776584) (lf 1925351) (lf 1925351)) (node (lf 2105535) (lf 1098987168514752548) (lf 2105535) (lf 2105535))) (node (node (lf 990879889489084556) (lf 7084369465202851627036) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821735768226848834) (lf 1044957718492545036) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906726091) (lf 8117459179931387346952) (lf 15906726091) (lf 15906726091)) (node (lf 3359023) (lf 1044928579018096682) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630683653) (lf 3260781) (lf 8117513256112264724548) (lf 4630683653)) (node (lf 8633913991695816810658) (lf 819754093865517108) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438020455122562727954) (lf 1062954526829281322) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9224480056519836713138) (lf 747678904554389524) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 927848737299611694) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 1135012667535720512) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825607806998102042) (lf 972888576562495562) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1121531563521933528) (lf 91263223513124) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14429642899) (lf 7084252365015470014480) (lf 14429642899) (lf 14429642899)) (node (lf 8389091373) (lf 74771019005960) (lf 8389091373) (lf 8389091373)) (node (lf 7315693605) (lf 891787497707962376) (lf 7315693605) (lf 7315693605)) (node (lf 8658034801) (lf 1099005860212703268) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826971) (lf 9298023790048298139676) (lf 1826971) (lf 1826971)) (node (lf 57730333745223) (lf 1004411578487455764) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429788193594314358828) (lf 666609713080860684) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3375425) (lf 8707908131370195288106) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 3424633) (lf 8707836089169320017990) (lf 13355786375)) (node (lf 15906218155) (lf 963869282075738164) (lf 15906218155) (lf 15906218155)) (node (lf 46734814781461) (lf 122608834625592) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576181) (lf 8560036929110215540756) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1224988445433233416) (lf 1135014320695902262) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7852171301) (lf 131948912214088) (lf 7852171301) (lf 7852171301)) (node (lf 51133398294557) (lf 1062964968028889170) (lf 51133398294557) (lf 51133398294557)) (node (lf 9298289549712696230074) (lf 990885382684229668) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 118757994430600) (lf 9150449830861283524624) (lf 118757994430600) (lf 118757994430600)) (node (lf 516151) (lf 990866691188293640) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 7231889363602151653384) (lf 16577798375) (lf 16577798375)) (node (lf 3318163) (lf 9002812839971183280166) (lf 3318163) (lf 3318163))) (node (node (lf 319523) (lf 9150666010240467468316) (lf 319523) (lf 319523)) (node (lf 14698537163) (lf 93464864047140) (lf 14698537163) (lf 14698537163)) (node (lf 7584211051) (lf 990868890009763852) (lf 7584211051) (lf 7584211051)) (node (lf 3375433) (lf 8117513246216660074546) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 90119) (lf 3408215) (lf 1044943972181000248) (lf 90119)) (node (lf 3825524773) (lf 864785692092792876) (lf 3825524773) (lf 3825524773)) (node (lf 1941645) (lf 127558314950692) (lf 1941645) (lf 1941645)) (node (lf 1657395039200723052) (lf 891789696731381772) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624254603) (lf 819744752848519196) (lf 9003056064037875679324) (lf 13624254603)) (node (lf 16174669969) (lf 1116992771199664182) (lf 16174669969) (lf 16174669969)) (node (lf 135804250415303) (lf 1004413780731969604) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880279) (lf 1098959680723943444) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 1597512) (lf 12013723795) (lf 12013723795)) (node (lf 3825655861) (lf 1135026961187029076) (lf 3825655861) (lf 3825655861)) (node (lf 876645) (lf 1099005860212703327) (lf 876645) (lf 876645)) (node (lf 1056887) (lf 891820483057057828) (lf 1056887) (lf 1056887))) (node (node (lf 6241361933) (lf 8043555121041219354652) (lf 6241361933) (lf 6241361933)) (node (lf 55531042054213) (lf 122604942196748) (lf 55531042054213) (lf 55531042054213)) (node (lf 131957033582820) (lf 1062924286098341896) (lf 131957033582820) (lf 131957033582820)) (node (lf 3490079) (lf 8560262118987189125158) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335443) (lf 3342685) (lf 1044956066809086008) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 9298276000423524368428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1974479) (lf 1044940128051331110) (lf 1974479) (lf 1974479)) (node (lf 7852679251) (lf 9002902897670079692812) (lf 7852679251) (lf 7852679251))) (node (node (lf 95118293049483) (lf 878304193461829676) (lf 95118293049483) (lf 95118293049483)) (node (lf 133602945179827) (lf 113262180548666) (lf 133602945179827) (lf 133602945179827)) (node (lf 12691900403601495457864) (lf 1004418178912763974) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 113643749955258445145505848) (lf 8117540251321749930004) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537312389) (lf 14631067738) (lf 10537312389) (lf 10537312389)) (node (lf 1126004372998078634) (lf 630578720997998600) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990891) (lf 6567707497755597504520) (lf 1990891) (lf 1990891)) (node (lf 2056383) (lf 990907372917112868) (lf 2056383) (lf 2056383))) (node (node (lf 778273) (lf 7084387479601361141788) (lf 778273) (lf 778273)) (node (lf 98531217821735768159698950) (lf 1099000914021089292) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250187) (lf 8560199052099731406856) (lf 16846250187) (lf 16846250187)) (node (lf 3162419) (lf 8560172049193664806954) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221568645) (lf 3375473) (lf 8117540277710028996676) (lf 13221568645)) (node (lf 1417261) (lf 7084387492795500675124) (lf 1417261) (lf 1417261)) (node (lf 981902380672499858) (lf 1004410480989077554) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727597867093) (lf 882786895388770324) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301723143) (lf 878301994975412276) (lf 5301723143) (lf 5301723143)) (node (lf 3557187605) (lf 1135012667535818816) (lf 3557187605) (lf 3557187605)) (node (lf 138003542139035) (lf 1044946171204460618) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615707) (lf 972868784883023908) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659209) (lf 6641602564839673528336) (lf 10134659209) (lf 10134659209)) (node (lf 8389140533) (lf 882810539452432392) (lf 8389140533) (lf 8389140533)) (node (lf 15906709733) (lf 1044909887320260616) (lf 15906709733) (lf 15906709733)) (node (lf 17249050865) (lf 7231889380094826070054) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826959) (lf 1116978477548503068) (lf 1826959) (lf 1826959)) (node (lf 48933166948361) (lf 1004418175557320724) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127639725) (lf 7969660049559096819724) (lf 139104127639725) (lf 139104127639725)) (node (lf 3522881) (lf 945853783786061874) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355901063) (lf 3539321) (lf 8560280153176907939914) (lf 13355901063)) (node (lf 1433647) (lf 1135006070465953844) (lf 1433647) (lf 1433647)) (node (lf 51133264076821) (lf 122609640030264) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104664461493) (lf 8707628896098669903892) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731956877) (lf 12483584058) (lf 9731956877) (lf 9731956877)) (node (lf 12148162708) (lf 14362001480) (lf 12148162708) (lf 12148162708)) (node (lf 1567303803656110108) (lf 990910671653404760) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 8389566573) (lf 882803388063301668) (lf 8389566573) (lf 8389566573))) (node (node (lf 6107389979) (lf 113259361976336) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 1044957718224109576) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 9002776794681489833992) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 945847186716295206) (lf 3326217) (lf 3326217))) (node (node (lf 1400995) (lf 7084360466799689891884) (lf 1400995) (lf 1400995)) (node (lf 14698504331) (lf 6375800868) (lf 14698504331) (lf 14698504331)) (node (lf 7449960527) (lf 6272640659568023879692) (lf 7449960527) (lf 7449960527)) (node (lf 3490121) (lf 9002983983354093436978) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 990902974870536248) (lf 77978150488493595035746308)) (node (lf 7046897703) (lf 94563637723180) (lf 7046897703) (lf 7046897703)) (node (lf 1695823) (lf 134155384815652) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 1044912086343680012) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624369291) (lf 107212853280796) (lf 13624369291) (lf 13624369291)) (node (lf 105564794618000) (lf 117659958689846) (lf 105564794618000) (lf 105564794618000)) (node (lf 135804116164759) (lf 1004421477313478724) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577650871) (lf 8117450179329202356244) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 13825761358) (lf 14161436819) (lf 14161436819)) (node (lf 8120639543) (lf 1117024657037197396) (lf 8120639543) (lf 8120639543)) (node (lf 942187) (lf 630578717038575624) (lf 942187) (lf 942187)) (node (lf 974959) (lf 1044942872669356068) (lf 974959) (lf 974959))) (node (node (lf 121506572230797) (lf 7084333436405832597532) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926681115941660810297348) (lf 1004411577950584844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925227) (lf 7748515291257270468616) (lf 1925227) (lf 1925227)) (node (lf 3309861) (lf 8707854085975643488294) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3228003) (lf 1099005860212703288) (lf 872488965)) (node (lf 129204361732267) (lf 105564793733166) (lf 129204361732267) (lf 129204361732267)) (node (lf 16107815056) (lf 1098969576328912934) (lf 16107815056) (lf 16107815056)) (node (lf 16846332147) (lf 8560262104693537964044) (lf 16846332147) (lf 16846332147))) (node (node (lf 95118293082253) (lf 107213927120940) (lf 95118293082253) (lf 95118293082253)) (node (lf 133603213631667) (lf 131953878499386) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711885015) (lf 1004423676470984774) (lf 16711885015) (lf 16711885015)) (node (lf 136905775456473) (lf 8560280123490093989908) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1237015) (lf 16643981347) (lf 1237015) (lf 1237015)) (node (lf 4362559541) (lf 105012487553032) (lf 4362559541) (lf 4362559541)) (node (lf 8929278100447367282850) (lf 7748299118475156291592) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958111) (lf 990910671452045348) (lf 1958111) (lf 1958111))) (node (node (lf 1319067) (lf 9150422815860589019164) (lf 1319067) (lf 1319067)) (node (lf 1035945575865442498) (lf 1004393986301149204) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1941613) (lf 8560262102494514708488) (lf 1941613) (lf 1941613)) (node (lf 3326259) (lf 8117477213021594533930) (lf 3326259) (lf 3326259)))) (node (node (node (lf 882786900221427845) (lf 3482023) (lf 8560280149878373056580) (lf 882786900221427845)) (node (lf 3020251149) (lf 9297996781644673400884) (lf 3020251149) (lf 3020251149)) (node (lf 51133264076883) (lf 972875382422962226) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434676557187077582389332) (lf 990873288056274964) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745239183) (lf 107214463991860) (lf 11745239183) (lf 11745239183)) (node (lf 64324987412501) (lf 136352327729216) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407790235) (lf 1098989367538212938) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599019) (lf 1098969576328445988) (lf 16980599019) (lf 16980599019))) (node (node (lf 14563942549) (lf 7084369458605781860368) (lf 14563942549) (lf 14563942549)) (node (lf 3557138461) (lf 891787499385962504) (lf 3557138461) (lf 3557138461)) (node (lf 15906676933) (lf 7231871349203642138632) (lf 15906676933) (lf 15906676933)) (node (lf 17248952513) (lf 8707628905994274553894) (lf 17248952513) (lf 17248952513))) (node (node (lf 4362346513) (lf 10469670940) (lf 4362346513) (lf 4362346513)) (node (lf 12101532535098123517960) (lf 1044916484390510612) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16980517101) (lf 765688905285795852) (lf 16980517101) (lf 16980517101)) (node (lf 3227973) (lf 1062947375842525234) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4899086345) (lf 3416479) (lf 9002984000946279481426) (lf 4899086345)) (node (lf 11745452175) (lf 1135006070466052148) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045637) (lf 120952655151160) (lf 64327672045637) (lf 64327672045637)) (node (lf 1117027414004498612) (lf 7305712375291212873748) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10805715085) (lf 1135014320964337722) (lf 10805715085) (lf 10805715085)) (node (lf 16376045716) (lf 16912449608) (lf 16376045716) (lf 16376045716)) (node (lf 14832853149) (lf 1062968266563772504) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245805) (lf 990889780730806308) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698127515) (lf 119856431841296) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 1098953083654496264) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9076870068535266164902) (lf 7748434226463977652232) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293453) (lf 1062940778772758566) (lf 3293453) (lf 3293453))) (node (node (lf 1368103) (lf 98967589650476) (lf 1368103) (lf 1368103)) (node (lf 1941707) (lf 108858027065380) (lf 1941707) (lf 1941707)) (node (lf 16175194343) (lf 8117315066942334484492) (lf 16175194343) (lf 16175194343)) (node (lf 3244363) (lf 891820483057057848) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 990907372917112888) (lf 1335429)) (node (lf 7046733833) (lf 981879282807242796) (lf 7046733833) (lf 7046733833)) (node (lf 12322920488879339913230) (lf 1004410480183771174) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175177961) (lf 7969876222341210996748) (lf 16175177961) (lf 16175177961))) (node (node (lf 24740957921293) (lf 10469269532) (lf 24740957921293) (lf 24740957921293)) (node (lf 131954281660560) (lf 864793387868880954) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798002144061571222) (lf 1044957722250641476) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077785) (lf 8560181044298291658772) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182836931262867980292) (lf 688163) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1531963) (lf 131956025983066) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 7231754255613330292744) (lf 1925349) (lf 1925349)) (node (lf 2105595) (lf 972886377069330468) (lf 2105595) (lf 2105595))) (node (node (lf 121506572181645) (lf 810733699665920028) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 972854491702034444) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 8707745983091911983112) (lf 7181262891) (lf 7181262891)) (node (lf 3522857) (lf 9002812842170206535722) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 8560181070686570725444) (lf 1409392645)) (node (lf 102816082649227) (lf 136351119769646) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618214931) (lf 1004410480452206634) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880243) (lf 9003001976861882023948) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246853) (lf 810743601377476654) (lf 10537246853) (lf 10537246853)) (node (lf 8929061900174174208146) (lf 105558754000960) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 67626206978131) (lf 1098987168514957382) (lf 67626206978131) (lf 67626206978131)) (node (lf 141303956185305) (lf 9003056024455457079316) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1237127) (lf 16913031292) (lf 1237127) (lf 1237127)) (node (lf 3959857197) (lf 747672311309844488) (lf 3959857197) (lf 3959857197)) (node (lf 7047258181) (lf 765686706262540296) (lf 7047258181) (lf 7047258181)) (node (lf 2105473) (lf 1044956066809085988) (lf 2105473) (lf 2105473))) (node (node (lf 1826977) (lf 864776895999770652) (lf 1826977) (lf 1826977)) (node (lf 8486466157489704943750) (lf 122605479067668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110016824881924623630630956) (lf 9003001974662858768392) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3244349) (lf 8707836073776157229098) (lf 3244349) (lf 3244349)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 9003074065242245660740) (lf 4765048839)) (node (lf 7315234853) (lf 7896071253637961613364) (lf 7315234853) (lf 7315234853)) (node (lf 51132995625029) (lf 1099000916571226162) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676543674628493180980) (lf 6567788569145960087572) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13892706439) (lf 864791194952532022) (lf 13892706439) (lf 13892706439)) (node (lf 31339638464533) (lf 13825065032) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029609626) (lf 990907373118521426) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315707) (lf 891806189405683748) (lf 16846315707) (lf 16846315707))) (node (node (lf 972865490509791368) (lf 102264245534736) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11658900736126495326236) (lf 945830694914506760) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 7047274567) (lf 8560036922513145774088) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 7748434242956652068902) (lf 3219847) (lf 3219847))) (node (node (lf 1319057) (lf 119857237147676) (lf 1319057) (lf 1319057)) (node (lf 12175256455500754599946) (lf 1099000914557960212) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104127590573) (lf 891789696731217932) (lf 139104127590573) (lf 139104127590573)) (node (lf 3162439) (lf 9002893911361545863218) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79174032212100) (lf 3506559) (lf 9003056058540317540434) (lf 79174032212100)) (node (lf 96218744414351) (lf 136351522422836) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 127558314950712) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 882786895388934164) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 12885450816) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 117661569302606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 1044956066809110620) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 108856349229092) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698111115) (lf 9150666003643397701648) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 76972189581324) (lf 581699) (lf 581699)) (node (lf 8121098345) (lf 9002812823478508863496) (lf 8121098345) (lf 8121098345)) (node (lf 3457297) (lf 8117450189224807006246) (lf 3457297) (lf 3457297))) (node (node (lf 127005875364007) (lf 9150404810258172526636) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906611403) (lf 115455096930340) (lf 15906611403) (lf 15906611403)) (node (lf 16040943791) (lf 7231889365801174908940) (lf 16040943791) (lf 16040943791)) (node (lf 3359055) (lf 990899676335603768) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 90117) (lf 3277139) (lf 945864778902454328) (lf 90117)) (node (lf 1035923583015338118) (lf 9150422824656682041388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613965) (lf 122610311200804) (lf 1613965) (lf 1613965)) (node (lf 1974385) (lf 8707628891700623392780) (lf 1974385) (lf 1974385))) (node (node (lf 9597722763) (lf 878296495806578716) (lf 9003056061838852423768) (lf 9597722763)) (node (lf 16174669997) (lf 105565330604086) (lf 16174669997) (lf 16174669997)) (node (lf 119311441748167) (lf 891820484734795844) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130791) (lf 990873288056438804) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 13086916680) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161174) (lf 1117010363385823316) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827031) (lf 1099000919389798492) (lf 1827031) (lf 1827031)) (node (lf 1139548161054703836) (lf 127550328602660) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1946329101) (lf 7084324429206577840156) (lf 1946329101) (lf 1946329101)) (node (lf 1663171) (lf 801717705861644300) (lf 1663171) (lf 1663171)) (node (lf 136905372803301) (lf 972852292208754696) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293461) (lf 8707773021182350671910) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597575) (lf 3244381) (lf 1044953867785797688) (lf 1597575)) (node (lf 1400875) (lf 136350985551916) (lf 1400875) (lf 1400875)) (node (lf 13893165199) (lf 972868785353195558) (lf 13893165199) (lf 13893165199)) (node (lf 1974505) (lf 7969885229540465754124) (lf 1974505) (lf 1974505))) (node (node (lf 9887652997285959254020) (lf 783720904101576748) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 92487031319405306755432466) (lf 102260219117626) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526426882133) (lf 909835982755938374) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950943288) (lf 8560235087493820203028) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182981059645553156100) (lf 136352529055828) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 138001260109979) (lf 138555109113976) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 9002641686692668473352) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 972888576092618788) (lf 2056439) (lf 2056439))) (node (node (lf 990878240020267148) (lf 819740899725983772) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98530627489893313900199942) (lf 1062954524816015372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726059) (lf 8560181037701221892104) (lf 15906726059) (lf 15906726059)) (node (lf 3440943) (lf 1062942977796014122) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4630814725) (lf 3309933) (lf 8560235113882099269700) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 7896026217641687826484) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438020456222074355730) (lf 1062972119015325738) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2007157) (lf 765693303332306964) (lf 2007157) (lf 2007157))) (node (node (lf 3154255887) (lf 963877534318641198) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579221) (lf 113262583201856) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733439179) (lf 1004421477716131914) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315186392) (lf 882796790993436708) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12282159239) (lf 85771570872336) (lf 12282159239) (lf 12282159239)) (node (lf 8389091357) (lf 105012487716872) (lf 8389091357) (lf 8389091357)) (node (lf 7852564549) (lf 945830694041714696) (lf 7852564549) (lf 7852564549)) (node (lf 8658034753) (lf 1099008059235991588) (lf 8658034753) (lf 8658034753))) (node (node (lf 1237135) (lf 85767544700956) (lf 1237135) (lf 1237135)) (node (lf 48933166964745) (lf 909808494965243924) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104396091627) (lf 666609714423037964) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440961) (lf 882803388063350834) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 8560280150977884684358) (lf 11208351879)) (node (lf 130303739125901) (lf 981883680853655604) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327135158293) (lf 111057050353720) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028069) (lf 9002758786880050085908) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1224996691971784716) (lf 864793393975787578) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 7852171285) (lf 136347495596104) (lf 7852171285) (lf 7852171285)) (node (lf 68725718605853) (lf 1062972121699680338) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 1044928579017981988) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 9298023783451228373008) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 1004423672310235144) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 7305676339897124077576) (lf 15638257863) (lf 15638257863)) (node (lf 3326211) (lf 882796790993584166) (lf 3326211) (lf 3326211))) (node (node (lf 352291) (lf 9298275991627431346204) (lf 352291) (lf 352291)) (node (lf 15772278987) (lf 122606955348004) (lf 15772278987) (lf 15772278987)) (node (lf 7584211047) (lf 1044912086343516172) (lf 7584211047) (lf 7584211047)) (node (lf 3408201) (lf 8560235103986494619698) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 155655) (lf 3424599) (lf 1062958370958917688) (lf 155655)) (node (lf 2617548809) (lf 105564659515436) (lf 2617548809) (lf 2617548809)) (node (lf 15906611397) (lf 129749620613156) (lf 15906611397) (lf 15906611397)) (node (lf 1657395039200723048) (lf 945832893065134092) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476787339) (lf 837759151358033948) (lf 9003074085033454960744) (lf 11476787339)) (node (lf 12953428113) (lf 113261912113206) (lf 12953428113) (lf 12953428113)) (node (lf 119311441649815) (lf 945863680263340100) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880247) (lf 7305793440084505690132) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 131954482479176) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 16107044948) (lf 66524279136309) (lf 66524279136309)) (node (lf 942181) (lf 1099005867393450088) (lf 942181) (lf 942181)) (node (lf 1056879) (lf 945863679390810148) (lf 1056879) (lf 1056879))) (node (node (lf 85837127537679366701088780) (lf 94568469331996) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11953940565910847266882) (lf 882782499154460684) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 136355080093924) (lf 1098953083654176776) (lf 136355080093924) (lf 136355080093924)) (node (lf 3178789) (lf 8707836071577133973542) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1062970465587003448) (lf 1597587)) (node (lf 90068884532266470469812234) (lf 6715425586424339398702) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695889) (lf 1044926379995160614) (lf 1695889) (lf 1695889)) (node (lf 7852679219) (lf 8117513225325939146764) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537246859) (lf 864785697394393132) (lf 10537246859) (lf 10537246859)) (node (lf 102816485367955) (lf 12482936890) (lf 102816485367955) (lf 102816485367955)) (node (lf 1549287205854937160) (lf 972886377539240006) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 113643749955257345633878072) (lf 8560262109091584475156) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12147990677) (lf 14631329882) (lf 12147990677) (lf 12147990677)) (node (lf 1126004372998078618) (lf 1004379691844468744) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925315) (lf 666607515399782408) (lf 1925315) (lf 1925315)) (node (lf 2023663) (lf 1044950569250865188) (lf 2023663) (lf 2023663))) (node (node (lf 188431) (lf 837755297430192156) (lf 188431) (lf 188431)) (node (lf 127008023109831) (lf 81370236092436) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 8117513223126915891208) (lf 16846250155) (lf 16846250155)) (node (lf 3227955) (lf 8707746001783609655338) (lf 3227955) (lf 3227955)))) (node (node (node (lf 10000375941) (lf 3408241) (lf 8560262135479863541828) (lf 10000375941)) (node (lf 3020251173) (lf 837768491569725492) (lf 3020251173) (lf 3020251173)) (node (lf 1089988771729391762) (lf 891810589130145842) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867061) (lf 891794094777729044) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301985295) (lf 878304193998700596) (lf 5301985295) (lf 5301985295)) (node (lf 7852171315) (lf 117660629778496) (lf 7852171315) (lf 7852171315)) (node (lf 138003407855819) (lf 1044957722653294666) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 990883183660941348) (lf 8389615675) (lf 8389615675))) (node (node (lf 14563860629) (lf 94567664025616) (lf 14563860629) (lf 14563860629)) (node (lf 4362444829) (lf 882780300131205128) (lf 4362444829) (lf 4362444829)) (node (lf 16443580645) (lf 1062924286098178056) (lf 16443580645) (lf 16443580645)) (node (lf 17249050817) (lf 7453250308979743342630) (lf 17249050817) (lf 17249050817))) (node (node (lf 8191210140627507527822) (lf 1134992876326420508) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259970569) (lf 1004421474092253204) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726061) (lf 8707529812508821061644) (lf 15906726061) (lf 15906726061)) (node (lf 3547567) (lf 972875381952938034) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 8117540285406610391122) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 113261777895476) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610181) (lf 118760074313784) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135043461982863588) (lf 9002776801278559600660) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187983) (lf 13087752250) (lf 1187983) (lf 1187983)) (node (lf 16376045746) (lf 14630469704) (lf 16376045746) (lf 16376045746)) (node (lf 1567320846287716380) (lf 1004423677678944344) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8389566557) (lf 891810587452260388) (lf 8389566557) (lf 8389566557))) (node (node (lf 10537361555) (lf 9664364560) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 1062954524547579912) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 801715504221143048) (lf 16577781959) (lf 16577781959)) (node (lf 3178765) (lf 972868784883171366) (lf 3178765) (lf 3178765))) (node (node (lf 1466531) (lf 810742495758942252) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 14965735460) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960495) (lf 747674507715854348) (lf 7449960495) (lf 7449960495)) (node (lf 3539273) (lf 8560280139982768406578) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1106053) (lf 3277145) (lf 1044946171204288568) (lf 1106053)) (node (lf 7046750217) (lf 11543314476) (lf 7046750217) (lf 7046750217)) (node (lf 61028197556295) (lf 105014500982822) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194345) (lf 1062926485121597452) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624500363) (lf 89620667334684) (lf 13624500363) (lf 13624500363)) (node (lf 131954281660588) (lf 119858981978166) (lf 131954281660588) (lf 131954281660588)) (node (lf 135804116066455) (lf 990899676537126980) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 8560172037099036901396) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 13826023502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 119861129461846) (lf 4362543157) (lf 4362543157)) (node (lf 942147) (lf 6124949611188743929864) (lf 942147) (lf 942147)) (node (lf 974943) (lf 1062957271447273508) (lf 974943) (lf 974943))) (node (node (lf 88521223348365) (lf 6715425576528734748700) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953940565910645915652) (lf 909804096918732812) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742795) (lf 7969876220142187741192) (lf 7315742795) (lf 7315742795)) (node (lf 3326245) (lf 8707908129171172032550) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3260771) (lf 1099008059235991608) (lf 1409359877)) (node (lf 102815948431499) (lf 11677532206) (lf 102815948431499) (lf 102815948431499)) (node (lf 1728595) (lf 1099000915765919782) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 8707836057283482812428) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537279629) (lf 11544059948) (lf 10537279629) (lf 10537279629)) (node (lf 6863008549520194945170) (lf 136351925076026) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16644776150) (lf 1044943972181205062) (lf 16644776150) (lf 16644776150)) (node (lf 141303956283625) (lf 8707854076080038838292) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5838659603) (lf 16643981379) (lf 5838659603) (lf 5838659603)) (node (lf 4362559533) (lf 74773166325768) (lf 4362559533) (lf 4362559533)) (node (lf 1876069) (lf 8559955857719852957704) (lf 1876069) (lf 1876069)) (node (lf 1958079) (lf 1044953867785797668) (lf 1958079) (lf 1958079))) (node (node (lf 1319063) (lf 9297996768450533867548) (lf 1319063) (lf 1319063)) (node (lf 963883583311200390) (lf 1004396185324437524) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727060930667) (lf 8707836055084459556872) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424567) (lf 8707809052178392956970) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3506545) (lf 9003002007648207601732) (lf 1105927)) (node (lf 7315234859) (lf 864790089333997620) (lf 7315234859) (lf 7315234859)) (node (lf 48933972369477) (lf 1004423675128807474) (lf 48933972369477) (lf 48933972369477)) (node (lf 112434676557187077582389300) (lf 1044916484390027284) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11745222795) (lf 12080930868) (lf 11745222795) (lf 11745222795)) (node (lf 3825639461) (lf 138551351017536) (lf 3825639461) (lf 3825639461)) (node (lf 9224371956933029675210) (lf 1099000918181838922) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599003) (lf 801734195516096548) (lf 16980599003) (lf 16980599003))) (node (node (lf 14563844233) (lf 100065222246416) (lf 14563844233) (lf 14563844233)) (node (lf 8389042221) (lf 909832137216704520) (lf 8389042221) (lf 8389042221)) (node (lf 16443547845) (lf 7748380183268449107976) (lf 16443547845) (lf 16443547845)) (node (lf 1157563659344281792) (lf 801731996895559718) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1319069) (lf 1116978477548601372) (lf 1319069) (lf 1319069)) (node (lf 1663051) (lf 1044957719029415956) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 801717702841630732) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260741) (lf 1098976173398360114) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740205138888510980100) (lf 3359103) (lf 8560280157574954451026) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 117659824472116) (lf 16040452267) (lf 16040452267)) (node (lf 51132995510293) (lf 122610311200824) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135041812513980596) (lf 7748434233061047418900) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1187981) (lf 981890282822516800) (lf 1187981) (lf 1187981)) (node (lf 1499191) (lf 1135043453861691464) (lf 1499191) (lf 1499191)) (node (lf 139103053766813) (lf 1062972122102333528) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245789) (lf 1044932977064558628) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627475) (lf 131951059927056) (lf 12550627475) (lf 12550627475)) (node (lf 17248559265) (lf 1099000913752653832) (lf 17248559265) (lf 17248559265)) (node (lf 1908841) (lf 7969795155348894924808) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 1098969576328593446) (lf 3326221) (lf 3326221))) (node (node (lf 3691372583) (lf 9297969755648862617644) (lf 3691372583) (lf 3691372583)) (node (lf 1663117) (lf 122608834625572) (lf 1663117) (lf 1663117)) (node (lf 16175194319) (lf 8560036924712169029644) (lf 16175194319) (lf 16175194319)) (node (lf 3260747) (lf 909834881834975288) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 1044950569250865208) (lf 1597573)) (node (lf 7046897673) (lf 11543412780) (lf 7046897673) (lf 7046897673)) (node (lf 13893198023) (lf 891803992060379174) (lf 13893198023) (lf 13893198023)) (node (lf 16175177961) (lf 8117450174931155845132) (lf 16175177961) (lf 16175177961))) (node (node (lf 80999653353768227677749252) (lf 10940022812) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131954281644176) (lf 864793388674187322) (lf 131954281644176) (lf 131954281644176)) (node (lf 9076798002144061472918) (lf 1062957271447494724) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306077753) (lf 9002902902068126203924) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182981046450943836164) (lf 1335380) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959840811) (lf 136354072559706) (lf 3959840811) (lf 3959840811)) (node (lf 1990885) (lf 7305541231908302716936) (lf 1990885) (lf 1990885)) (node (lf 2105591) (lf 990900775847247908) (lf 2105591) (lf 2105591))) (node (node (lf 720662262378037388) (lf 810733700471226396) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 47834058006599) (lf 1004421473555382284) (lf 47834058006599) (lf 47834058006599)) (node (lf 109412288176133265261412394) (lf 9002893888271801679880) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3162411) (lf 882798990016839722) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3506539) (lf 8707755023276515573828) (lf 2483134469)) (node (lf 129205167055019) (lf 7084369478396991160372) (lf 129205167055019) (lf 129205167055019)) (node (lf 63228026183699) (lf 909820589593149482) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846315731) (lf 8707908114877520871436) (lf 16846315731) (lf 16846315731))) (node (node (lf 11610988677) (lf 837765199141748782) (lf 11610988677) (lf 11610988677)) (node (lf 8929061901273685835922) (lf 12885491776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626206978123) (lf 1099000917913403462) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445854497302812360920) (lf 9003074038853966594068) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1499287) (lf 1135039060579942512) (lf 1499287) (lf 1499287)) (node (lf 3959857181) (lf 1004393985495842824) (lf 3959857181) (lf 3959857181)) (node (lf 7047258149) (lf 801715503818375176) (lf 7047258149) (lf 7047258149)) (node (lf 8658067577) (lf 1062970465587003428) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269911) (lf 7896071240443822080028) (lf 1269911) (lf 1269911)) (node (lf 48933166964805) (lf 882786897200971796) (lf 48933166964805) (lf 48933166964805)) (node (lf 13429734148749317144620) (lf 8707908112678497615880) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3277117) (lf 9002983978956046925866) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 8117513257211776352326) (lf 9597689991)) (node (lf 59926403915789) (lf 105565196386356) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045651) (lf 107758515421240) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187076642734132) (lf 747678905762365460) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 13892968591) (lf 107214598111286) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864357) (lf 117653516222536) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956382669815962) (lf 1004423677276291154) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 909820588183601188) (lf 16846250203) (lf 16846250203))) (node (node (lf 118757994446996) (lf 8855274904083629555728) (lf 118757994446996) (lf 118757994446996)) (node (lf 11658900732827557789724) (lf 1004418174752014344) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 7047274535) (lf 8707610875103090622472) (lf 7047274535) (lf 7047274535)) (node (lf 3252619) (lf 7969795171841569341478) (lf 3252619) (lf 3252619))) (node (node (lf 1581217) (lf 131951865233436) (lf 1581217) (lf 1581217)) (node (lf 12175328513094792527882) (lf 105014500835364) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906676909) (lf 909804095509135372) (lf 15906676909) (lf 15906676909)) (node (lf 3211591) (lf 8560181060790966075442) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1138699) (lf 864780748316999696) (lf 8560280160873489334360) (lf 1138699)) (node (lf 131403384938639) (lf 138550545711156) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106587207) (lf 129749620613176) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 891794094777892884) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 13087801408) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 119860592590926) (lf 100617327796375) (lf 100617327796375)) (node (lf 778331) (lf 1044957723861254236) (lf 778331) (lf 778331)) (node (lf 9445872513900345131228) (lf 111055640920100) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698373275) (lf 9298239956233342550032) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 122604942032908) (lf 614467) (lf 614467)) (node (lf 7584161865) (lf 882780298319167496) (lf 7584161865) (lf 7584161865)) (node (lf 3490065) (lf 8560172046994641551398) (lf 3490065) (lf 3490065))) (node (node (lf 127005338427527) (lf 7084387488397454164012) (lf 127005338427527) (lf 127005338427527)) (node (lf 14832722061) (lf 122609640030244) (lf 14832722061) (lf 14832722061)) (node (lf 16040911055) (lf 7305676342096147333132) (lf 16040911055) (lf 16040911055)) (node (lf 3440975) (lf 1044942872669356088) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 155653) (lf 3293523) (lf 972886377069330488) (lf 155653)) (node (lf 1035927981061849222) (lf 9297996777246626889772) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1941725) (lf 127556167467044) (lf 1941725) (lf 1941725)) (node (lf 13577380161132323242088) (lf 9002812825677532119052) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403029131) (lf 783715955829489692) (lf 9003074076237361938520) (lf 10403029131)) (node (lf 12953444497) (lf 9150449851752004452406) (lf 12953444497) (lf 12953444497)) (node (lf 135804250415315) (lf 1004411581708681284) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130775) (lf 1044916484390191124) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 117660831105096) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220062870) (lf 14630469716) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827023) (lf 1062977062656868447) (lf 1827023) (lf 1827023)) (node (lf 1153060609204256988) (lf 129749620293668) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 51129237020685) (lf 774704902646890524) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 1004400582834143244) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465828) (lf 990866690986672136) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326229) (lf 8560235097389424853030) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204363) (lf 3277149) (lf 1062968266563715128) (lf 1204363)) (node (lf 32438747504683) (lf 138550008840236) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714383) (lf 990883183862710310) (lf 16040714383) (lf 16040714383)) (node (lf 2105585) (lf 8560181039900245147660) (lf 2105585) (lf 2105585))) (node (node (lf 9887652997286160605188) (lf 878300894926897196) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 102816619602099) (lf 12482838586) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526426882121) (lf 1004413780866187334) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950812216) (lf 8707809040083765051412) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537312403) (lf 14362894422) (lf 10537312403) (lf 10537312403)) (node (lf 138001260044443) (lf 122605479125012) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892547) (lf 666607514057605128) (lf 1892547) (lf 1892547)) (node (lf 2056431) (lf 1098989367538040868) (lf 2056431) (lf 2056431))) (node (node (lf 990879889489035404) (lf 100066027552796) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98531217785703672605851654) (lf 1062926485121916940) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 8707754990291166740488) (lf 16040943819) (lf 16040943819)) (node (lf 3457327) (lf 1098971775351849002) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9463472261) (lf 3342701) (lf 8707809066472044118084) (lf 9463472261)) (node (lf 8633913990596238000266) (lf 100067638165556) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410953375891) (lf 122607492333618) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306159669) (lf 801722100888141844) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5301739535) (lf 13087653934) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864371) (lf 12885590080) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003542139091) (lf 990902975072010314) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410180968664) (lf 909818389160312868) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 14429642887) (lf 8855139796094808195088) (lf 14429642887) (lf 14429642887)) (node (lf 4362510381) (lf 74773166489608) (lf 4362510381) (lf 4362510381)) (node (lf 7852564517) (lf 972852292208590856) (lf 7852564517) (lf 7852564517)) (node (lf 8657969217) (lf 6567806593440074252326) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564823) (lf 10469572636) (lf 1564823) (lf 1564823)) (node (lf 57729259986953) (lf 1004413777510744084) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057873069) (lf 7231790286609372577804) (lf 132507057873069) (lf 132507057873069)) (node (lf 3473729) (lf 891810587452309554) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355835527) (lf 3473785) (lf 8707908146763358076998) (lf 13355835527)) (node (lf 15906218125) (lf 12080185396) (lf 15906218125) (lf 15906218125)) (node (lf 51133264076869) (lf 122609103093816) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104933028021) (lf 765693304271880212) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1224996691971784712) (lf 107214866546746) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64324987297813) (lf 138546787287112) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725718556701) (lf 1098993765584724050) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615725) (lf 1062942977795899428) (lf 8389615725) (lf 8389615725))) (node (node (lf 3959660571) (lf 79170474934288) (lf 3959660571) (lf 3959660571)) (node (lf 1581247) (lf 1044940126038065160) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 8560054936911655288840) (lf 15638257831) (lf 15638257831)) (node (lf 3178761) (lf 891803990382542886) (lf 3178761) (lf 3178761))) (node (node (lf 417827) (lf 6715425585324827770924) (lf 417827) (lf 417827)) (node (lf 13893197963) (lf 122607492284452) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 1062926485121433612) (lf 7584211023) (lf 7584211023)) (node (lf 3424585) (lf 8117540267814424346674) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 155659) (lf 3490135) (lf 1098987168514752568) (lf 155659)) (node (lf 7046750245) (lf 9150449846254446313516) (lf 7046750245) (lf 7046750245)) (node (lf 14832672909) (lf 129757338239012) (lf 14832672909) (lf 14832672909)) (node (lf 1657395039200706664) (lf 972854491232010252) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13624270987) (lf 878304192388087836) (lf 13624270987) (lf 13624270987)) (node (lf 16174817453) (lf 12214501430) (lf 16174817453) (lf 16174817453)) (node (lf 135804116164807) (lf 1004418178778546244) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 7748515297854340235284) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 136352529055816) (lf 12013756563) (lf 12013756563)) (node (lf 4362543159) (lf 16643981396) (lf 4362543159) (lf 4362543159)) (node (lf 876647) (lf 1099008059235991647) (lf 876647) (lf 876647)) (node (lf 1056863) (lf 972885277557686308) (lf 1056863) (lf 1056863))) (node (node (lf 86322065875085) (lf 9150359765465805717532) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953868501719538221060) (lf 1004410478438940684) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 136355549880550) (lf 7305793433487435923464) (lf 136355549880550) (lf 136355549880550)) (node (lf 3227941) (lf 9002983976757023670310) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 1098999263142838328) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 7084360467899201519662) (lf 102816082665643) (lf 102816082665643)) (node (lf 16174932113) (lf 1062940778773078054) (lf 16174932113) (lf 16174932113)) (node (lf 7718199347) (lf 9002956940865608237068) (lf 7718199347) (lf 7718199347))) (node (node (lf 11610988683) (lf 94568939323436) (lf 11610988683) (lf 11610988683)) (node (lf 133603213615283) (lf 1135009369000935482) (lf 133603213615283) (lf 133603213615283)) (node (lf 1549304248486510676) (lf 1004421477447696454) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 136905775554793) (lf 8707836061681529323540) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12147925125) (lf 1080983770423492698) (lf 12147925125) (lf 12147925125)) (node (lf 1126004372998013082) (lf 666607518017028104) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990851) (lf 7231790284410349322248) (lf 1990851) (lf 1990851)) (node (lf 2023647) (lf 1062964968028782628) (lf 2023647) (lf 2023647))) (node (node (lf 778255) (lf 837755298235498524) (lf 778255) (lf 778255)) (node (lf 118211393151111) (lf 122605478903828) (lf 118211393151111) (lf 118211393151111)) (node (lf 15772246187) (lf 8560235080896750436360) (lf 15772246187) (lf 15772246187)) (node (lf 3277107) (lf 8560181056392919564330) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221601413) (lf 3441009) (lf 8707836088069808390212) (lf 13221601413)) (node (lf 24741897609229) (lf 837768492375031860) (lf 24741897609229) (lf 24741897609229)) (node (lf 1089990970752647314) (lf 909824987639660594) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528305913909) (lf 945837291111481364) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956875) (lf 864790095440904244) (lf 9731956875) (lf 9731956875)) (node (lf 29140480991253) (lf 119859653066816) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410684874907) (lf 1062960569982378058) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 1044926379994693668) (lf 8255135803) (lf 8255135803))) (node (node (lf 14563860617) (lf 95667175669776) (lf 14563860617) (lf 14563860617)) (node (lf 8389140525) (lf 1004410478170505224) (lf 8389140525) (lf 8389140525)) (node (lf 15638241477) (lf 1098953083654012936) (lf 15638241477) (lf 15638241477)) (node (lf 17249018097) (lf 7748398214159633039398) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214830097) (lf 113260167282716) (lf 2214830097) (lf 2214830097)) (node (lf 57730333745161) (lf 990873288258060308) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104396091621) (lf 9002677717688710758412) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178821) (lf 990889780730855474) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 8560262143176444936274) (lf 7305658333200028598407)) (node (lf 11142328850567594819598) (lf 981883680853753908) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933972254741) (lf 118753631862840) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298276040563618513076) (lf 801722101290909716) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9731940489) (lf 1080971125435793466) (lf 9731940489) (lf 9731940489)) (node (lf 134152566751380) (lf 16107044936) (lf 134152566751380) (lf 134152566751380)) (node (lf 12839492372788973043740) (lf 1044953867785855064) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389501021) (lf 945853783786012708) (lf 8389501021) (lf 8389501021))) (node (node (lf 10537361547) (lf 1116971880478834704) (lf 10537361547) (lf 10537361547)) (node (lf 1581121) (lf 1062924286098661384) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 7231925392399170682888) (lf 16577781927) (lf 16577781927)) (node (lf 3244301) (lf 990883183661088806) (lf 3244301) (lf 3244301))) (node (node (lf 3557138469) (lf 7600869300864496861228) (lf 3557138469) (lf 3557138469)) (node (lf 1663173) (lf 107758515421220) (lf 1663173) (lf 1663173)) (node (lf 7449731119) (lf 7231871351402665394188) (lf 7449731119) (lf 7449731119)) (node (lf 3162443) (lf 9003056040948131495986) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1062960569982206008) (lf 1138821)) (node (lf 3825508361) (lf 1135001672419442732) (lf 3825508361) (lf 3825508361)) (node (lf 43435743043599) (lf 122606687027238) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194345) (lf 7305793435686459179020) (lf 16175194345) (lf 16175194345))) (node (node (lf 7453250302387237781643) (lf 107212853379100) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131953073684624) (lf 136351656640566) (lf 131953073684624) (lf 131953073684624)) (node (lf 9076798002144061571270) (lf 1004423676336767044) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440393833) (lf 8707745989688981749780) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1220629) (lf 117658683621460) (lf 1220629) (lf 1220629)) (node (lf 8120639541) (lf 136353804124246) (lf 8120639541) (lf 8120639541)) (node (lf 106994141370981130044981282) (lf 6272523563778688778248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 909407) (lf 1098986069003108388) (lf 909407) (lf 909407))) (node (node (lf 121506840682645) (lf 6862999529118679597084) (lf 121506840682645) (lf 121506840682645)) (node (lf 15369543813) (lf 945832893937762316) (lf 15369543813) (lf 15369543813)) (node (lf 7315742763) (lf 8117450172732132589576) (lf 7315742763) (lf 7315742763)) (node (lf 3424553) (lf 9003056034351061729318) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 7969885260326791331908) (lf 2483101701)) (node (lf 129205167038635) (lf 113261375242286) (lf 129205167038635) (lf 129205167038635)) (node (lf 50033618231379) (lf 122606955462698) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 8560280119092047478796) (lf 16443662515) (lf 16443662515))) (node (node (lf 11611021453) (lf 13087637548) (lf 11611021453) (lf 11611021453)) (node (lf 8929061901273753084066) (lf 138550948364346) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1794139) (lf 1062958370959122502) (lf 1794139) (lf 1794139)) (node (lf 141303956283609) (lf 9003001981259928535060) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5838921751) (lf 16644595832) (lf 5838921751) (lf 5838921751)) (node (lf 4362559517) (lf 122604673597448) (lf 4362559517) (lf 4362559517)) (node (lf 7315726437) (lf 9002677715489687502856) (lf 7315726437) (lf 7315726437)) (node (lf 1827007) (lf 1062968266563715108) (lf 1827007) (lf 1827007))) (node (node (lf 1319055) (lf 864776895194464284) (lf 1319055) (lf 1319055)) (node (lf 1035941177349128326) (lf 1004400583371014164) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727060930605) (lf 9002983960264349253640) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359035) (lf 8117540263416377835562) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3539313) (lf 8707908145663846449220) (lf 4764803079)) (node (lf 59926403964941) (lf 7600923348458071916596) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327403610195) (lf 1044957721042681906) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434676557187077582258228) (lf 1062930883167944724) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 13892706443) (lf 13087703092) (lf 13892706443) (lf 13892706443)) (node (lf 3825639445) (lf 9150666030031676768320) (lf 3825639445) (lf 3825639445)) (node (lf 8191345281055680184474) (lf 972892974609006674) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980598971) (lf 93462246801444) (lf 16980598971) (lf 16980598971))) (node (node (lf 14563942537) (lf 9150404794865009737744) (lf 14563942537) (lf 14563942537)) (node (lf 8389042205) (lf 909801897895477256) (lf 8389042205) (lf 8389042205)) (node (lf 1099008067021611204) (lf 7969741112153366380552) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3162371) (lf 7231925408891845099558) (lf 3162371) (lf 3162371))) (node (node (lf 10805813393) (lf 1134992876326518812) (lf 10805813393) (lf 10805813393)) (node (lf 58829979639883) (lf 1062930883168428052) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177901) (lf 76969572335628) (lf 16175177901) (lf 16175177901)) (node (lf 3293509) (lf 7305793456577180106802) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9731907719) (lf 3383707) (lf 9003002015344788996178) (lf 9731907719)) (node (lf 11745419407) (lf 119858847760436) (lf 11745419407) (lf 11745419407)) (node (lf 64327672045589) (lf 127556167467064) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982748852) (lf 7969795161945964691476) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10805715081) (lf 12885426211) (lf 10805715081) (lf 10805715081)) (node (lf 31339772796967) (lf 963883575726997582) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353181) (lf 1098997064119607384) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719085) (lf 1098976173398310948) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698111123) (lf 136349106503696) (lf 14698111123) (lf 14698111123)) (node (lf 140750441922720) (lf 666609717040283660) (lf 140750441922720) (lf 140750441922720)) (node (lf 62129454243913) (lf 8117369107938839773192) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375377) (lf 7305793449980110340134) (lf 3375377) (lf 3375377))) (node (node (lf 3154436103) (lf 7084369473998944649260) (lf 3154436103) (lf 3154436103)) (node (lf 14832722117) (lf 111057050353700) (lf 14832722117) (lf 14832722117)) (node (lf 16175194287) (lf 8707610877302113878028) (lf 16175194287) (lf 16175194287)) (node (lf 3293515) (lf 945863679390810168) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 1062964968028782648) (lf 1138823)) (node (lf 1333122666856742920) (lf 117659287601196) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 16040714443) (lf 909818390569893926) (lf 16040714443) (lf 16040714443)) (node (lf 17248952557) (lf 8560172032700990390284) (lf 17248952557) (lf 17248952557))) (node (node (lf 9887580933094851559428) (lf 13087506460) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466419) (lf 105565599039546) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1062972120760156228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528305946681) (lf 9002920916466635718676) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182981059645553156114) (lf 1597524) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 94905178124557991190806554) (lf 138553095848026) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876163) (lf 8117197971152999383048) (lf 1876163) (lf 1876163)) (node (lf 2105583) (lf 1044943972181000228) (lf 2105583) (lf 2105583))) (node (node (lf 8117288054694580748428) (lf 98966515908636) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 56630151028807) (lf 990868890211549196) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040960235) (lf 7453376393276635529224) (lf 16040960235) (lf 16040960235)) (node (lf 3244331) (lf 909820588183715882) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3178861) (lf 9002902928456405270596) (lf 4630618117)) (node (lf 129204361715851) (lf 819754093060210740) (lf 129204361715851) (lf 129204361715851)) (node (lf 102158438020456222141603906) (lf 1004418177033715754) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 9003056020057410568204) (lf 16846315699) (lf 16846315699))) (node (node (lf 11611119757) (lf 864786796906020910) (lf 11611119757) (lf 11611119757)) (node (lf 1482805) (lf 1080969471201968192) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 945866978798223434) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315284712) (lf 765703198936973348) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1761431) (lf 6420169578360718196752) (lf 1761431) (lf 1761431)) (node (lf 8389091381) (lf 860280996443275272) (lf 8389091381) (lf 8389091381)) (node (lf 7852630117) (lf 74770549080072) (lf 7852630117) (lf 7852630117)) (node (lf 8658067569) (lf 1098999263142838308) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269903) (lf 105563585773596) (lf 1269903) (lf 1269903)) (node (lf 57729259987013) (lf 1004410478975811604) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788193594314407980) (lf 9003056017858387312648) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3326269) (lf 8707854088174666743850) (lf 3326269) (lf 3326269)))) (node (node (node (lf 10134560903) (lf 3342709) (lf 8117540278809540624454) (lf 10134560903)) (node (lf 7315234829) (lf 9298023803242437673012) (lf 7315234829) (lf 7315234829)) (node (lf 51132995624981) (lf 122608700391480) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028083) (lf 7231871355800711905300) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7600842263877932630150) (lf 13087719478) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864341) (lf 119852807913544) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810525) (lf 1044950569250971730) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 945849385739436068) (lf 16846250171) (lf 16846250171))) (node (node (lf 118757323341960) (lf 9297996761853464100880) (lf 118757323341960) (lf 118757323341960)) (node (lf 532543) (lf 972852292678778888) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 9002758780282980319240) (lf 6912794663) (lf 6912794663)) (node (lf 3260675) (lf 8117369124431514189862) (lf 3260675) (lf 3260675))) (node (node (lf 12953329809) (lf 136349911810076) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519691862294538) (lf 91265840758820) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484269) (lf 945832893064970252) (lf 16980484269) (lf 16980484269)) (node (lf 3227975) (lf 9002902918560800620594) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2885787659) (lf 13087408144) (lf 8707854113463434182744) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 102266795671606) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151174) (lf 129757338239032) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986896983) (lf 909808493555810324) (lf 7986896983) (lf 7986896983))) (node (node (lf 5570207763) (lf 1080969474624847936) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418983) (lf 136353267253326) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 1062970465587028060) (lf 778327) (lf 778327)) (node (lf 1153060609606975724) (lf 115454224302116) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 8043618171440365453450) (lf 9298275985030361579536) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 680003) (lf 747674510333100044) (lf 680003) (lf 680003)) (node (lf 8121032777) (lf 891787497708126216) (lf 8121032777) (lf 8121032777)) (node (lf 3522833) (lf 8707745999584586399782) (lf 3522833) (lf 3522833))) (node (node (lf 127005875298439) (lf 837764093523214380) (lf 127005875298439) (lf 127005875298439)) (node (lf 15906463885) (lf 118753631862820) (lf 15906463885) (lf 15906463885)) (node (lf 16040911023) (lf 7969759128750899150860) (lf 16040911023) (lf 16040911023)) (node (lf 3490127) (lf 1062957271447273528) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 990900775847247928) (lf 286725)) (node (lf 8486322024707295297670) (lf 864785691287486508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1810573) (lf 127550328922148) (lf 1810573) (lf 1810573)) (node (lf 1657386792662171752) (lf 882782497342423052) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476770955) (lf 878300893853155356) (lf 8707908158857985982556) (lf 11476770955)) (node (lf 16174817455) (lf 12214403126) (lf 16174817455) (lf 16174817455)) (node (lf 119311441748119) (lf 909834883244310596) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130743) (lf 1062930883168108564) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 119859854393416) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1117012562409111636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 1062977070374420584) (lf 843877) (lf 843877)) (node (lf 1056891) (lf 134148203675684) (lf 1056891) (lf 1056891))) (node (node (lf 6241361941) (lf 774704903452196892) (lf 6241361941) (lf 6241361941)) (node (lf 1613893) (lf 76972189745164) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465828) (lf 1044909887320424456) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522845) (lf 9002956955159259398182) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3293533) (lf 1098997064119550008) (lf 1597579)) (node (lf 90068884532267570048622626) (lf 9150666019036560490540) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8781650092016033906830) (lf 1004423674323501094) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 8707754992490189996044) (lf 1990771) (lf 1990771))) (node (node (lf 95117487743115) (lf 878301994438541356) (lf 95117487743115) (lf 95117487743115)) (node (lf 100617462112403) (lf 1135009369000837178) (lf 100617462112403) (lf 100617462112403)) (node (lf 66526426865737) (lf 945864779774967878) (lf 66526426865737) (lf 66526426865737)) (node (lf 113643491687329514818043960) (lf 9002956945263654748180) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12147925139) (lf 1080981571400237142) (lf 12147925139) (lf 12147925139)) (node (lf 855786745484361882) (lf 860264503768612872) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892515) (lf 6124985639985762959368) (lf 1892515) (lf 1892515)) (node (lf 2056415) (lf 972892974139195428) (lf 2056415) (lf 2056415))) (node (node (lf 270351) (lf 9150404801462079504412) (lf 270351) (lf 270351)) (node (lf 98531217821732469624815622) (lf 1098955282677751820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 9002902895471056437256) (lf 16040943787) (lf 16040943787)) (node (lf 3522863) (lf 7305793452179133595690) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 9002956971651933814852) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 8855256909476329340980) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970954113218) (lf 882803389875388466) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329415221) (lf 81367618846740) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5301723147) (lf 1135002774548742190) (lf 5301723147) (lf 5301723147)) (node (lf 3557187621) (lf 1116998268757901376) (lf 3557187621) (lf 3557187621)) (node (lf 121510733439131) (lf 1004423676739420234) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 945847186716147748) (lf 2056315) (lf 2056315))) (node (node (lf 14429905047) (lf 9297861653864642740240) (lf 14429905047) (lf 14429905047)) (node (lf 4362510365) (lf 122604673761288) (lf 4362510365) (lf 4362510365)) (node (lf 6778560549) (lf 990866690986508296) (lf 6778560549) (lf 6778560549)) (node (lf 17249050873) (lf 765703199876530214) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826967) (lf 1080949679992668188) (lf 1826967) (lf 1826967)) (node (lf 57730333745221) (lf 945837291984273428) (lf 57730333745221) (lf 57730333745221)) (node (lf 16980484331) (lf 7748299120674179547148) (lf 16980484331) (lf 16980484331)) (node (lf 3506497) (lf 909824986230226994) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208417415) (lf 3506553) (lf 9003056051943247773766) (lf 11208417415)) (node (lf 129753983303820) (lf 1080962874132201524) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327672078421) (lf 115455096930360) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905641205941) (lf 7969759133148945661972) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1224996691971768328) (lf 107214866645050) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 134702322573461) (lf 981902372551442504) (lf 134702322573461) (lf 134702322573461)) (node (lf 1567320846287716436) (lf 1099000918718709842) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 68727329366109) (lf 97860293378084) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 9664266256) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 1044909887320743944) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 8707628889501600137224) (lf 16040911047) (lf 16040911047)) (node (lf 3211529) (lf 909818389160460326) (lf 3211529) (lf 3211529))) (node (node (lf 1368227) (lf 6862999537914772619308) (lf 1368227) (lf 1368227)) (node (lf 15772377291) (lf 12818251812) (lf 15772377291) (lf 15772377291)) (node (lf 7584210991) (lf 1098955282677268492) (lf 7584210991) (lf 7584210991)) (node (lf 3457353) (lf 8560262125584258891826) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 286739) (lf 3178841) (lf 972888576092618808) (lf 286739)) (node (lf 3825524745) (lf 9298023798844391161900) (lf 3825524745) (lf 3825524745)) (node (lf 1062970471896088716) (lf 134148203995172) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 132507192107241) (lf 990868890009927692) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476885643) (lf 864780749122306076) (lf 11476885643) (lf 11476885643)) (node (lf 16174653585) (lf 1116992771199762486) (lf 16174653585) (lf 16174653585)) (node (lf 118211661586583) (lf 972885278027612228) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 7969876226739257507860) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 138551552344136) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 16912449620) (lf 66524816023607) (lf 66524816023607)) (node (lf 942183) (lf 1099008066416705644) (lf 942183) (lf 942183)) (node (lf 1007727) (lf 990899676335603748) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230805) (lf 9297933718055750565916) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953940559313576148996) (lf 891789698409218060) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136355549880548) (lf 7453367386077380771848) (lf 136355549880548) (lf 136355549880548)) (node (lf 3260709) (lf 8560280133385698639910) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1089541) (lf 3162467) (lf 1062977062656868408) (lf 1089541)) (node (lf 96218878664843) (lf 98967723868206) (lf 96218878664843) (lf 96218878664843)) (node (lf 1974417) (lf 1062972118746890278) (lf 1974417) (lf 1974417)) (node (lf 16577896691) (lf 8117540246923703418892) (lf 16577896691) (lf 16577896691))) (node (node (lf 95117487743109) (lf 107213927022636) (lf 95117487743109) (lf 95117487743109)) (node (lf 102816619585683) (lf 117660227125306) (lf 102816619585683) (lf 102816619585683)) (node (lf 1549304248486510664) (lf 990900776048754758) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 136905775554777) (lf 9002983966861419020308) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 810733704834072708) (lf 16107724912) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9224227823600260169882) (lf 1004384089891045384) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 7305577260705321746440) (lf 1990819) (lf 1990819)) (node (lf 2023615) (lf 1098993765584617508) (lf 2023615) (lf 2023615))) (node (node (lf 86441664369572614215221262) (lf 102265050841116) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023044231) (lf 747678908379611156) (lf 127008023044231) (lf 127008023044231)) (node (lf 9224444023324234301610) (lf 9002956938666584981512) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309875) (lf 8707755008982864412714) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 9002983993249698086980) (lf 13221666949)) (node (lf 59926403964965) (lf 102266661453876) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929206034056095482002) (lf 1004413779524010034) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329169461) (lf 972858889278357524) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731956871) (lf 107214463893556) (lf 9731956871) (lf 9731956871)) (node (lf 64324987412517) (lf 131954281152576) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003407855771) (lf 1062972121162809418) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599027) (lf 1062940778772611108) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805747849) (lf 98965710602256) (lf 10805747849) (lf 10805747849)) (node (lf 8389140509) (lf 891817738707189768) (lf 8389140509) (lf 8389140509)) (node (lf 16443613413) (lf 747672308692598792) (lf 16443613413) (lf 16443613413)) (node (lf 17249018049) (lf 8117333095634495160358) (lf 17249018049) (lf 17249018049))) (node (node (lf 4362346525) (lf 981870486714220572) (lf 4362346525) (lf 4362346525)) (node (lf 12101532535098123534344) (lf 1004423673115541524) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 132507057823917) (lf 747674506507878412) (lf 132507057823917) (lf 132507057823917)) (node (lf 3195205) (lf 1044932977064607794) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 3391869) (lf 8707836095766389784658) (lf 1122313)) (node (lf 11745452199) (lf 12080283700) (lf 11745452199) (lf 11745452199)) (node (lf 64327403610133) (lf 122610042732600) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135043461982863540) (lf 7231925398996240449556) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 9731940489) (lf 1135009371618508858) (lf 9731940489) (lf 9731940489)) (node (lf 134152566751380) (lf 16643981384) (lf 134152566751380) (lf 134152566751380)) (node (lf 16980353243) (lf 1044957723592818776) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658419804) (lf 972875381952888868) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550643867) (lf 117657408552976) (lf 12550643867) (lf 12550643867)) (node (lf 8657575993) (lf 1062972116733624328) (lf 8657575993) (lf 8657575993)) (node (lf 15503777959) (lf 7305712368694143107080) (lf 15503777959) (lf 15503777959)) (node (lf 3260685) (lf 1044926379994841126) (lf 3260685) (lf 3260685))) (node (node (lf 88255274414894044026257412) (lf 810742496564248620) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1810635) (lf 122608700391460) (lf 1810635) (lf 1810635)) (node (lf 16175194347) (lf 7453232280287582666764) (lf 16175194347) (lf 16175194347)) (node (lf 3195211) (lf 9003074055346641010738) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 972892974139195448) (lf 1204357)) (node (lf 7046897701) (lf 113261241024556) (lf 7046897701) (lf 7046897701)) (node (lf 12322920488879339945998) (lf 882796792805621798) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974511) (lf 7748515293456293724172) (lf 1974511) (lf 1974511))) (node (node (lf 1155085) (lf 981874339434151964) (lf 1155085) (lf 1155085)) (node (lf 1080969475363537040) (lf 138550679928886) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 8191327264458147414166) (lf 1044942872669577284) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926621122665) (lf 9002893894868871446548) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 46732801187861) (lf 117660831105108) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120705081) (lf 138552827412566) (lf 8120705081) (lf 8120705081)) (node (lf 1892581) (lf 630578718380752904) (lf 1892581) (lf 1892581)) (node (lf 115457138689183988937637950) (lf 945864778902454308) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506840682637) (lf 7084360458003596869660) (lf 121506840682637) (lf 121506840682637)) (node (lf 125357547602052) (lf 1004418175020449804) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449960523) (lf 8560172030501967134728) (lf 7449960523) (lf 7449960523)) (node (lf 3457321) (lf 9003074048749571244070) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 8117459212916736180292) (lf 4630585349)) (node (lf 129204227498123) (lf 11677630510) (lf 129204227498123) (lf 129204227498123)) (node (lf 63228026216531) (lf 882798991828877354) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880275) (lf 8707854071681992327180) (lf 16577880275) (lf 16577880275))) (node (node (lf 95118293049477) (lf 1135014320024813612) (lf 95118293049477) (lf 95118293049477)) (node (lf 8929043885775664726162) (lf 9298276008120105762874) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398278219) (lf 1062972120894373958) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238745) (lf 8707908119275567382548) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1237139) (lf 16912769148) (lf 1237139) (lf 1237139)) (node (lf 8389140539) (lf 860278797419986952) (lf 8389140539) (lf 8389140539)) (node (lf 7852597349) (lf 747672307484622856) (lf 7852597349) (lf 7852597349)) (node (lf 9445859000902036996286) (lf 1098997064119549988) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564833) (lf 7600923335263932383260) (lf 1564833) (lf 1564833)) (node (lf 1035945575395639430) (lf 81370236256276) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314408036) (lf 8560280116893024223240) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178813) (lf 8560262121186212380714) (lf 3178813) (lf 3178813)))) (node (node (node (lf 4764917767) (lf 3178869) (lf 9003056050843736145988) (lf 4764917767)) (node (lf 3020201997) (lf 864790090139303988) (lf 3020201997) (lf 3020201997)) (node (lf 48933972369429) (lf 1062972119552196658) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434528969722038816768052) (lf 1098959680723779604) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11745222791) (lf 1135014320561684532) (lf 11745222791) (lf 11745222791)) (node (lf 7852204085) (lf 113255335444552) (lf 7852204085) (lf 7852204085)) (node (lf 9224371956933029675162) (lf 1004421478253002834) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 882798990016725028) (lf 16846315739) (lf 16846315739))) (node (node (lf 87970997764232) (lf 7084387473004291375120) (lf 87970997764232) (lf 87970997764232)) (node (lf 8388976669) (lf 1004413776705437704) (lf 8388976669) (lf 8388976669)) (node (lf 1892455) (lf 8117315064743311228936) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 7453286337776762372134) (lf 3187075) (lf 3187075))) (node (node (lf 12953329821) (lf 117658213859356) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519692063694914) (lf 1062972117538930708) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484325) (lf 882782497342259212) (lf 16980484325) (lf 16980484325)) (node (lf 3342661) (lf 8560172053591711318066) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9731907717) (lf 3441023) (lf 8707908153360427843666) (lf 9731907717)) (node (lf 16040452263) (lf 131953475846196) (lf 16040452263) (lf 16040452263)) (node (lf 64327135043605) (lf 127550328922168) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 9002812830075578630164) (lf 2023543) (lf 2023543))) (node (node (lf 1187977) (lf 12886237248) (lf 1187977) (lf 1187977)) (node (lf 93696104730989123407855638) (lf 13825114190) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553297944732) (lf 1099000919121363032) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224719069) (lf 107756703383588) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550627467) (lf 138548129792016) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 1004384090159480844) (lf 565315) (lf 565315)) (node (lf 66528037642313) (lf 8560090965708674318344) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440913) (lf 7748515307749944885286) (lf 3440913) (lf 3440913))) (node (node (lf 100617059360903) (lf 100067101294636) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906463941) (lf 122609103093796) (lf 15906463941) (lf 15906463941)) (node (lf 16040943823) (lf 765688906225369100) (lf 16040943823) (lf 16040943823)) (node (lf 3342667) (lf 972885277557686328) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 1098993765584617528) (lf 1204359)) (node (lf 1333122668064718856) (lf 119858310889516) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 13893197967) (lf 1004413778718703654) (lf 13893197967) (lf 13893197967)) (node (lf 1974509) (lf 8707745985290935238668) (lf 1974509) (lf 1974509))) (node (node (lf 9887652990688889487364) (lf 1080971123422527516) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 63225878437907) (lf 9150449853951027707962) (lf 63225878437907) (lf 63225878437907)) (node (lf 1777753) (lf 1098986069003329604) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 7969939277134040809492) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182981059645083369476) (lf 131954482479188) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 102816351084699) (lf 136355548954736) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 8559919828922833928200) (lf 1876131) (lf 1876131)) (node (lf 2105567) (lf 1062958370958917668) (lf 2105567) (lf 2105567))) (node (node (lf 990879889489084564) (lf 9297969746852769595420) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 47834057990151) (lf 1044912086343999500) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846266603) (lf 7969885227341442498568) (lf 16846266603) (lf 16846266603)) (node (lf 3309867) (lf 972870983906426922) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3244397) (lf 7969939303522319876164) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 7600878312461798129716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102157552558725185994768402) (lf 990885382885965866) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 9003074034455920082956) (lf 16309182643) (lf 16309182643))) (node (node (lf 6346382602072256233604) (lf 107214061240366) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3825639475) (lf 1116998268757803072) (lf 3825639475) (lf 3825639475)) (node (lf 104576584825608357357895706) (lf 1004418179181199434) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315284696) (lf 801731996492808228) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12282159251) (lf 6862891436130552741904) (lf 12282159251) (lf 12282159251)) (node (lf 3959791645) (lf 860285394489851912) (lf 3959791645) (lf 3959791645)) (node (lf 7315693637) (lf 882780298319003656) (lf 7315693637) (lf 7315693637)) (node (lf 8658067521) (lf 1062977062656868388) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564827) (lf 9150449837458353291292) (lf 1564827) (lf 1564827)) (node (lf 40136939708425) (lf 891794096455729172) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788191944845590572) (lf 9003074032256896827400) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3350935) (lf 9003001993354556440618) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 8560262136579375169606) (lf 11208302727)) (node (lf 11611234445) (lf 98961684234292) (lf 11611234445) (lf 11611234445)) (node (lf 64327135158341) (lf 108858027065400) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641320629) (lf 7748380189865518874644) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1187857) (lf 1080971125167358006) (lf 1187857) (lf 1187857)) (node (lf 3557072917) (lf 688200) (lf 3557072917) (lf 3557072917)) (node (lf 68725718605909) (lf 1044957723190165586) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846119099) (lf 972870983906312228) (lf 16846119099) (lf 16846119099))) (node (node (lf 118757994446984) (lf 105562780467216) (lf 118757994446984) (lf 118757994446984)) (node (lf 516155) (lf 990896930509520904) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 765686707202113544) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 8560090982201348735014) (lf 3285391) (lf 3285391))) (node (node (lf 303139) (lf 138548935098396) (lf 303139) (lf 303139)) (node (lf 99740291233317385788735498) (lf 122606686879780) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9298240007368016167084) (lf 972854491231846412) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3260743) (lf 7969939293626715226162) (lf 3260743) (lf 3260743)))) (node (node (node (lf 5033271307) (lf 1080971122617221136) (lf 9003002018643323879512) (lf 5033271307)) (node (lf 12953444525) (lf 864791188845625398) (lf 12953444525) (lf 12953444525)) (node (lf 103367511432038939215151126) (lf 134148203995192) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 945837291111645204) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 1135012670153392192) (lf 5570453523) (lf 5570453523)) (node (lf 855784546461073558) (lf 138552290541646) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778319) (lf 1062972122370768988) (lf 778319) (lf 778319)) (node (lf 1153060609606975708) (lf 118753161838628) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1286173) (lf 6641602571436743295004) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 860280996711710732) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205487820872) (lf 909801896486043656) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178773) (lf 9002893904764476096550) (lf 3178773) (lf 3178773))) (node (node (lf 819750800901554310) (lf 837764094328520748) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1810629) (lf 122610042732580) (lf 1810629) (lf 1810629)) (node (lf 16040714415) (lf 8117333081340843999244) (lf 16040714415) (lf 16040714415)) (node (lf 3162451) (lf 1098986069003108408) (lf 3162451) (lf 3162451)))))))
set_option maxRecDepth 524288 in
private def p35599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xddc77f81df0ebe01ec012801d218e409c299851d0a2e31bc1ce90f50f9a1d5c3f6882f0f3638340448087201e3e7c2cc851507ba0f6c2ad84b508223dac2ac90050772147c28e851b0a2e081422690e68f3714cc86390270ebe15447fb839d21ea1f543b087911dfe447400e9129201e44343e687570f363bfc0ef807b003a147c28b824d0b32083411491011ed544a60ef8c6b18de024c048808d1f3e093487490ef1d01440e8818efea1eb0ddc1c7803d1c1a021487a51038b621d7c86385730aaa43ec88151258a2a444641e886b105d440e863875f21fa409c879d00f0112383401d820d1ed6440c3cd87570f1643ca881c75f201e024c7cf859521fa077c03d801d0a3e145c114910184d2080a3afd113218e409c888851f0a3a3bfc89491251fee0124016913322023a0401f8551204a077c29985172206080c7cf82690b2a093c0f7878b0f1e1d5c3af879b10b208a48988081225e4082899c6290c56405c0888fcaa2631b9c23a8658a25f0fd480751019dfe444428f851718d631bc1068f6b040609d4880512d83be00ec12d81eea257164c2dd51298a3e147417282cf1d023f2c02381050059449677f804306ee077c88890c7204e449402280471c1a3a0487687d50ec21e44874824d2219449677f80432222431c81385330a3e147401691250faa1d843c8910d0086449e0ef82e1049607ba892c37721da0e4c740845f020e405a891c59504aa16ea890c6e90b79447e0e9815aa23b154477f80431fed444e8898f6aa23702fc0c68193039544661c785bf222f1f4488ac85f107d444e1068efea2233bfc02f820d1ed5442e17086e90cb1431e29985531dfe3fdc1bb80432216431c3c887610faa0e3a863d0c71dfe154c7fb804303be14cc28f851718d631bc88881ef041a08647b58d8300be080c13a910105be3a02882d1050f35440628f851d008e4402888ceff0a9e0964812510b9dfe154c7fb83770a9e4094299851d0a2e0ef41e590051b0601841da84110836403c885910d9f3e440e28f8517041a440a885c5930102093c88550c79dfe154c7fb804306ee14cc863839d071d431e77f854f204a43f403d801d03be147c28b87cd0eae1e6c1068f6b040609bc13490c71f3d4406016814f020143fe3af88590cb143ce0ef853305c207ba323c691028e0c0a1cec39d201e024c0448f9f1c1a191c1268efe8c8f0e7480791010fa21d6c3b680891c1a443403d90ff013d0e7688683770a66145c03d8027003a43cc3e687d10faa1d5c3ad87610fda20bc41f87912222408c2a4854b1dfe409481381df21fa164c2df81ef07b6191c2088515076a0e748025111803a00541e58d83221f03dc03c510d98d631bc01e8041006e38347408d8321e3021487850f386ee14cc28b807b004e007487990270a9e152c81290231dfe164c1de90fd200a0ed4208910b87b61fb43ab883d0af616ea879c3770a660e4c28d8027004a31ac63790ed08e2117c7409021202e11340bc910d200a0efc88590f2a21b009c28d8025089a05e425a844b06ee14cc28b807b003a00546358c6f076a123c20880d503960f640ca87ed025e1d5c0a782bd0f16360c1e590230a923bfc81281df21fa07ba885c4b506ee01ec1de83bf2046360c87c854901be3bfc81290fd0b26027c86f83dca2030ddc299851b004e00940448e0d007a0e4c8809005077a408c2a5902708e2117c8109109a02e130c22651018a2e009c00e9100a20f1fb4882c86b0f99440e7b5826f0405440620d83b4a1ff037c00e801500e201e46c150fd849e096c7cf80871c1943ee2a890250b260dec77f8553204e14cc28d807b004e00942018e0d04b60ffc81086e721ae20f43ab87ed07ba12d425b844d202d43e600e801500f143de3f6886b0f1543d61bb90ed1d0231ac637838f007a00dc879ce0d1b0643c604190ef829e05240e550ed8a86010423b8392a1d718f436f82b8a1d3151417281eea1cf1a440a38498a1cb0484871c78f0f03211c3c050e18146437e3f6886b0ed5437635686b30e6d436e04380bea1b316142e0c6b10d721cda2dec5c10a1216f286bc5930b7d040e043826f0485040608181010395435628285ff084d1c161298ee08e071c0c38c8704a14307ac17390a0a1a704ec0ab400784a6001a85cd0b90f35434643587ec8fb31d5c3ec50cf90d61e6a866c2bd025d432e012812ea1931f6c3f74007800e000c863c595045120e609e81ca90071d7c40147598eb220e2862c6e90b7d1eb63af87ac8fb71d643ed50c38fe2217c40050c18fea1e7a85fc37f072d42f62df90bb8fda42e6435883ca16f1cf430550b58c461622859c105025d1fd63b087f48f571eac3cec85f0f3942c6083812e8ef321443bc50af8282051401650ad828604fc01650ab827204dc01650a980d6081233ac08b04e2091a337c6750a3619ba542c313062a0c2454250a7a14e0d141988a00a14f2a7419c8a0aa14b0ce454d50a3a14611442328ff4a1473fdc22c9016a143041431a82b6a13f06cc0dd81a0a13b074c09d815ea12b05bc0b69094a13706d40de81a0a13340b41708f00a12f11c422c901e9b3f0ef41e583c71b3d1c86390871904660cb2849d09305ae0afc1698ef4a12b0414016852d0571424e84982cb05c23b9a849cf07058e3f4a848c06300ce072a847c04b025d423622984651d41) (ReplayFast.packedGroup 6 0xf761bd83dc87af0dec1eb444186fa1102846c46d2119476e0f491daa3830d9c8e0439786fe0e5a1bac36506e9463e0f3918ea2b7140c8ad518386ce460a8b8c0b322e1465e1c29196a2ab16648aa514581ae451289ac63f226943b61bb90eca25b150489650eb83d643aa3b3c3790ecd47ae2a690be84fb0dac13e44278a0a109a11fc1e9047d090e0f48242848307a412044d38a02134a1f5c38307d50c061b48300860b0da4182430786d20c1a223c385088d0cbe1b3832e86530d9c194432786ce0c9a102c1e7040908060f38200840f079c103424583d2091233ac1e90ce90ace0f582b2856f07ac15b444f870a113a224c385089107fe0f381fe876f0e041db449d8a06127224dc50309351266281849885ff0da417f430386d20c0a15dc1eb05750ad60f582b4857307ac15c424783d2091a1dac38107690ec61c083b087670e041d9444d870a113224ac5030929125e281849689b7140426d44d78a02135a26ac50109a9136628084d887730e041dc518d870a46328b5c1e922d5439e28190e6907f07ac41f464786d2191a101c56f040547a60208390a3cf04848f2d14d0721469e291866c8f2b218c3ca4159827a469c0ac480d905a20323d9c8630f6546968d28656a3c708b419351e182de066a8efc65723bb0e448d2c7d510b5397e72f91a4a3b709c40458242a3b31e0c42d51d780c6034c88851d58ada159435e51d38b861734298427b8e6e09ec0e543b980d615bc1dc51d183d61b5436782ba81a7035c069802c87230ddc1c851cf8a4a008c88851cd86d21a1c09d83028e4305dc3904f779eee1154237846b1d193dde7bb846308be3a3a7bbce9f08ee40fa279c6d309e61bfa225c3850895397e8e68e5f08ee3dda8e6c46308be39728e5c4632081472623b84632085471e0bc80cd039547162a4858a8f0f1f2c3c3416982d21b3421a84bca38707640ab51c18daa0ca28dfd1811e16392422e8f0e872f01241cb51bd8a0612ca8ddc5650b1546e62f885ef0a6146de1b4813b05fd21864318860a36b15942c351b384de09028d8c2770c2a0a4a8d7ce97209e115c82351ad9d6a414c2309074a3571c6c39186fa953f0ddc020811f229a0e42225c63f0895263654f89bf13620ccc4c651a982da02a40cd45d38e92174c37e51a78a0642a48c7868d093546967318f8708c23dfa8d1cbd919ce1184650444b8222112a8d0c4e116352a7e54f8a0d066a280a195c3670655467e0d881bb02ad46760dc81c702ad466e8c3919983a606ec0cf5197820e11328cad18b231d464e15d802d047246460bb832ca31f017c102518d8a02140c223518b8ada15a439b5189845a0ca2150c1e50541461e0e98156953f0cfc1a58a9ea30b0e14083844aa3071b541955181a302393422c8e50a30311cc2308f28a18f1d2486343758e960dd28bfc385089545f60ec815ea2f704ec18251798702158c1da517783ce1594100517586ca076c1ba5173818609b28b8c1d509ea45b2196c367065945be1b386d5065945b60b781a0a2d716b40498244a2d3457c8b251678bfa17e4298438d86ee0e328b2c1e300fa08aa82fd05f20960f1481a510584aa441282fc3cb077e417a8b1c3cb0a720e428b0c41d07d5457e867876aa2bb1c8c38c86c2a2b704f424c5159807a454a8abc1b1037605628aac1e3010208aa8a9c53f0725441629f859506ee078c03e803d045644141c947d590561f528a8c1b10376057a871d0e3023d1e0e4158782a29f188430a8736a29b1f5c3c2c7bf0f09452e6d58db908be36528a4c5210a461b82854c56f2151451e2a4856522394516394872503f609f28a1c74b0e0145062f38363018609aa425c86f10e2212a89fc5e70b6a18223b0c53d006a1d82862c53d218944f62a0859503c601f489682292277433c3c55139a23a1d1c39b5137810208a23d4c86b0f51416682c8215041e3b0a82ccf6304163bda0b0c1610a8a150482c41619e2614f478a415d82ba06cc0b051358222113a17bc36105ed1d5e01b838f00e61d5c3e75133806e0e3a101c1e700d609dc10151318a0642bc016816b03951e8643a87a0a25f076c894c13d02bd447636886cf0a6144460f38202a153079c854510986ca0dd2881c6d309e61c02880c167097d43f62f3860aa1f7012c080802ca1eb04ec0ed815ea1e70d9c36e90c78bde1cda41fc63f02220ada0d2c62f0a621a0c33841a3834606c40d247ed8a2a44442df47678aba01641d3475790da1d9a299c0ef00f10e76299839d20463bfc2a490250a96409c2a68ff700861d5c3b0c1df0eb70b8412c81ee8eaf1e443b087d50f1a1d6c41f839d204615347fb83771dfe010c2a590270a92409429986e904b20e4c2df87570b26403a3cdceff05c2409a1cec39d1b06086477f46c58daa1cda360c6c50e361b023afd1150f191d5e23b847108be3a048109017020e440a289c6e70b7d0e7686390270ebe0e747fb85511dfe409487e90f30ebe0e7487d8ff6873b431c81391010c52405c28985110ebe01ec01285330a3a146c87a902108e20e741c587cd0eae1fb43cd8e0d0112442480750f5a1ea0fbc807510d8fb21f3287ac75f218e409c8808629202e144c288807b004a14cc28e851b073a43d43e687570fda44261ee84b508991e6e1c390c70ae61e6c2aa51038a3a146c22f9108a203440c81285511fee)) (q (ReplayFast.packedGroup 6 0x2d3e94c8b4ea5df4a6459e52ed86ce0dac975c5ad0126091a971d2e3166d4ba62cc83daa59714dc168862b25954b9e1b4836b25cb15bc0358206a5c70da41b59176a5c3148400e8206a5bf15040f7875f21ad4a0603f928101454b762a590b4a5b71e443b880a2a5b315641d052d789064b5603083b6a5a702042cc83dca5a301fc05152cf866a0d3c55652cd8c361632965c69908de195a329c78f106e194a964c6330cd54b1e1a18a9aa58b00fc08f52c3822218fc15d52c1809e47aa95fd1150b714af6957809e8f57000c002822b0f560a8a95dc8490c154aa61b3836b25514ae61b3836b24214ade31580fb253e0c448ecc11f23b2195a95ac33514a14ace91680a2a56301f405152af8eda1e32956c199211d4aae4cb8995066e267a954c087047d4a9e1e2855900aa0e9a952c48323094a8e24192a18ac60eda94fc2a10f5e1e0c08f4c298aa60e5a609c30d14ad2f6e2a68396966f304c5ed8217042a30a459b836b06ca03dc94ec62305314a6e3199196a5330da41b5929780be07fa933c1b5037a499a94ad29514a60cdc5255295867a0d2454c521f8c7a487a949c0b303aa0682948c17b0dbe135a066c0cd019e00b203bc16d02d601dc03a802ca3e347c41b8528f8bba1c0217cc67f026a0be2946c7930f114a2e2a38390a51342b401682a7060543ee04381e921f54a1e27184e1161d37260c381891b914a160a3849ca50705ac0cd410b821e042c0e5528189c60f7293fc36702de072a93ec16f065949ee15e9265212549e62d18242a4ef05bc8c1458f8c6a19c22c6c58d0a2e163a93ac16f247949ce116832ca4e3011405f526fa4de05d4159526f907e0ad431e84d6a4db1c8c8758302a4d702f48b6526985fe1a2c15c5267817a066a932c1050565498e0a3849aa4c304f424d525f870a0e0c26a525d82de067a905c3e902f21362071c73d039a16d404c80e28ff7482c3fd525b8096436a92cc04b017d495e0f8821ea4ab1dcc3eb47598eb21f3a929c04722e600b2928c56b076d493e09d815aa49b14642948670a47f08cc91f524b84460cb2924c54b0ce1491e4238606a48b481c1c85243827a1272920c1f7247f0abc016523d845a45ba3aec7ad0eb948ee0b5816d005948e60b881a0a46f18cc8c251958af601c48ca523582de45ba919c5530ce148c638d87230e0148be2df922d8ee62112915c0bd0bba45b40d0870102da48a63689227848e099a912c6d50e01488e2e88700a4431a2439b521f8c721cda90ec1d722d9486e8f6840ea43300f405152178b56091a90ac11502b5484e3c581eea423168c120520f8aa642fa41cc5031071483609481250059482e4058480a41316c420752078f261f5a902c7a10ee9480e0e18156a40342b418240af8dbe136a053c0af014e00b28ffc13b060547f62b291fb80be44428fcc565222147de03880e48d9315bc1db44bf82ce138c36484bea3eb150412d912d0ebe16fa8f9c3e10c1b05ec36f84d88c0f18343858606a3e31dec3e351ef8a96162a8f1c8470c15477e36984d8a3af0e6c20c48558f9221528e3d17300f1458e8b180e4a36717b413651af8aca463a8cac0e522c6182a8c9c8030fa546260e1815ea2f7005c8bf517380b601740e545878a92161a304c11502ad06be0d7871681c7038c30491638efa21528b0c54323bd454e2a491b4a28f1b24416513f822218fc15c513d8026007c097513783d6464a13dc36b04f5446e025911aa2670e0c8b0511986ee44620acc1e702b1449e1b4917aa217079c8ca475786ee1d5a880c1e723ad43a67bb91aea18f1cf489f50958a8a442a289c53d0a2521e60f5909490ef0d9c8f148758a02471a0b4c4fb02d121ce01b916290e31b44863486f83ce46ca436c36322e521ae1b5918890c7079c8a3485f86ee454a42cc25b227921461bb9132909f166489b482d89f64402415c03f21d120762a291268f970114299410383d2040a1b8c35d06e109ae1b1826a844f078c113422b83c608aa114c1e304510f7e1bd83de87430de41d043a786f20e9a17cc36105f109b61b1826c87b70dec1ed41ef83be07ba151c1e505450e3e1bb838e87170ddc1c5439386ee0e4a1d1c37907450e961bc83a487530de41d4443d86fa10f2221c37d088510fe1be843e897f13ec25f441789fe105a3e4c7cb0f911e9e3e587a68f331f2c3cc477d8f961df20d7c82d035d1ff641687fc8fd320b440e477b905a1dea3dfc82d0fd100463df80108f7b1efc3de47938f7e1e4a3b9c7bf0ee51da63df87688f631efc3d848279056209a3b8c82b0ee120164158804908f214442747e790a21f9a3d2c8510f491e5e42887969017218c40547e590c61f9241dc87110dd205e4388816906721d4419481590ea2052403c875100d1fe643a87f88f6b21d43da4837908e2162412c8471049204e42388128f77211c3dd482390be208a3f8c85f0fe11ee642f87b88edb217c3b6481190da2042417c86b105d1d5643587548fff21ac3ff471790f21c5a41ac8770e2d20ce43987168b3720ec2cd451590661452418c8310a2920be41785148f1320dc28a4763906a14520d7c789035d00463b180108ebb1d7400847558eaa00428f6c41b07d51d6e0ef853d0eb50c761af831c898313ec26044bd89f612f223ec4fd08f911fe27e847e890313f4240441989fe10621ecc37b07b1) (q (ReplayFast.packedGroup 6 0x246421b8439018e4e0c6528559073e20bc3aa85e900fa105c3fe859aa707140c28283b315be01841e58b56930f025c0dc81c10bba06845fb8257130d482604b9208a6ff08645fd536d8a02139450f85dd1639342e9b28097037207042808bcf178a06745e484b71a16273c22c8bbd21c330a48ce4d0b83122f3a67dc53b007607ba66fc4b72641332e31a810505ce0ae264cc03b0fae1dcc10b8c6500fe028c0c48c7298ab151c9964c098d4220d6430883497a701642ae83a49743441c42f40c9819230225b4c5931002200c3f887d307ba000c42f40c99a1632645b48cfb1742337c22c937f1996032429f85930086217c3e891150dda09642df4ba196d233ec0648d0b1932140c2808385226a31549b38bd3008211cc07d885f0fae1e140c3811a96d303249bf8ccb1a1632642c98b690a02101c5d0807f007a4e0c27b817f27164db45e9936719be10d412e90e107b94e2e280938309ee05fc6858c99080e2e8401e937f199601fc064885f27131f5c3b9825d01454e0e2038ba10dc6342c64c803d26fe332c03f80c90a7e164c2d88b690e4e1c7c37e825d26ca16fc66f883d108643443ea83dd086a217a685c3ff270a337c9c18d0b019216c49bf8ccb0e4e1c7c2808cfb0df6116c25b93878dce2c229c2c5030a0211248c680170a3642fa9c1c553072e46749c0c55326d7013c85f4d078a0614149ad40c981922e842048d068193341c9bf8ccb0192101467d840119324d9466f84b708b24e0a3b7c50115b9032668380c9080a33ea064cd0b26fe332c03f8d07270a4dac0648bd3030a028c3b7878127014e1601e84011931032620080c926fe332c25b8d0b193211c49c1c50116094e0601c818508ea0b8c0914b3f84aa2cfa08fc11f0fad4dfe9bf83f317414dfe9be83f11a0e025c604825b04ce0fbc68380970e4e1c7c0dc81c119f61c040d086ed0312263a9bec5010a0a4dee04985ad07d54de631a82b8a6ef00e407e837d08c245348ac53758dc613da9b9c01d017d03269b38cde818f031c0648754a6e3140c280935ea6df1c9c38f870099df17442184b698a0614049b78b6919f62c4c677936719be12dc22c8ccb07da3262677cbd3233a11d42398d0b1852326263cc4090e012da61ff8c9926de4db45e9936719be114c6778c7902a62da410a8c08a6df140c580514da29a046a408c4ab0f9f20443e7536d88ee1184685936519bd478e8f18370a6d7095c60451e3a3c61f129b4d367172d4d769ae8ba0a6cf140c2809360a6cb18cc8c653638faa0e3a9b0c10708914d769ae8b88a6bf0e1489a535d842e2dea9adc06107654d6636f817b06594d5e2c98b5f8a7e2d7a364c06b0d914d563a686c28d8b1d243625353821645fa59bc07f166d20ae12d882aa6a309346b34d299a520b3c1688d249a5334a41728d3aa69f1444220534784ae4d1a872d0e522594d363c2811aa6970b8412b81eea6931b4c269527984de49e29a3c2df030643940f7534584864d0e2909110a68309bc888533f80fe027a99ec1d303354ce603f9338a67715641e2805507494ce62c983daa66f165412a9164a66b1b5437e411f8f0a047a871d0e322594cce09e8496a6630eec1c7532f8cd21bf2942c691250944ee03e824d045644ec996c04303dd42f603f8593217a0f6a3dcc1ef06b61ee43c6532b807600d468c5323846605dc19342a381fe0b1c151932303dd163e173858ea653464c1c953278986465a992c0430a8e0e4a991c7a90f154c8607f862d08814c7e37c931d8a9e19ca98dc0fb02314c4e00682a2969f2d3c0f752fb8b2a16fa978c7910f060462977c33713d11f263e48868a5c720dc42052e18e861a9443487c906e14a7e3a18370a5030d3c5024c758a323106294866a974703ec020929e96ff082463a4b6b8b2a16ea5b2c5230a36162a5afc393222e16ea32bc45f0cad2d4e2308392969f1e443ea839296930dac1b28298967f16542894b37896e0f72593cb2716ca4c4c59b821925324bec59f4b3d8ebe16ea593cb3d08062cdc94c8b6b169e2d249898b650a760864593931f0f1a44543c887710f16434459e83ff07da2d3c5a4931316ca14ec5af8b5321ae164c9404b6b96fe4c4c5b28b37253208645b54b7f88022cf25a7cb3d26262cdc12492e1169e2dfc126825b080231025bfcb3704924b849898b7f049e10045d14b4f88062cf659b8b3d169e4c6c9718b3704924b84989824d25dd2d3e9898b6504322d249898b650a764c7c5a4931316ca14ec59b92e70f221f545a792f1166d2cf659b8b3d26364bc259ecb3d16924c4c5b2853b263a4c7e16381eea63b4c4c5b2853b166e4b9c3c887d5169f2d3c1c74b3d966e4a6459b824925c24c4c98d8b3d049e10245b5531ba62608645b24b49966e4a6498980350076010c5a48403164d4b8e94c8b2696cb2cdc94c92e326262d9410a8c748f570c6c3d55319a45a435a98bc2010a2e07fc98ac013217d4c4e9718c05166e4a64598821b17cd4c46319917ea61f1bb496f530d8d6e057a985c529048d4c2635b8584a60f1a4c2c252e186ce0da41b5824125c208fa982c2f105d60d9c1b49303820a0aea980c30d151d4bfe2a786f90cd54bf6294866ca5f70d9c1b4836b03fe007c15d852304014be615a82b30a464bde00f8206969f0ef41e58b4ea5eb021c12352f380fa027a978d2991691) (ReplayFast.packedGroup 6 0x286437185bf10861f5448a898707492866007801109f21a5438b80c90a6a1e2423e807f0b2624544c3850109ee05fc05187730fae0e961ff8bef0ffa0e9459a815317fd245628087910f1a1dc448a498781921c5c23e85930f1208648968217057a0ffc62e8b47019214d438f872d02a631bc36183c70cde1b8c88c447d819211f45fb496d8796214248cc7d70fa21dcc48ad115014616fc406c17f26e91ff60648695001e004427c87170b2601fc3c485350a020f2c42891190fae1b8c3b980a30feb05fc27b4789807600f41ff8bee8e2f1c5c5b780c90432303238bcccf0e2e03240e3871f03721cb43b7805f02a644243618cf318fa0c14542869f14f11dbe023910e8e2f01fc1bd82bd26ce338c06481c70e5a31f438b82e7181a0c0c62b81df0a7600ec67d80ff0c5a0a8c3c5875506361ea40298c4305420bd44c38c2e8e2f1c9c38f85010dfa1a5e09584f68d2b13e412e8257181917a64e9809912d9165e34d8bea89f3101400744bb8b46091223ec21718c910ee2ad855908732f7c1dc8bf2874b0f1c1c740c7a4aa0e3a008c00f178a00441ff8bbd007a032429c83bd071e10145eb807f0fa2445428083a502fe13dc37180c6874b10145eb8bbd007a032429c83bd27120e3a008c00f0022003c5e28bc10192025c0dc81c10a0214e401e8057071e10145eb83a50dc60f560cd84f6874b1f4488a8539018f097486b40578a0614141e583b300c22cba008c3ff1779003e06485030a0a031c0088bcf178a003c21c805717820ee46838bb104262cba02bcbd9179e2ef424f805717b22f3c5de8471077a1dba02bc5e908e214dc01e83930fa620dc3e687d906f62c9428184f90a0212dc25d8bc9070a44d45da81e50c5610ec34a8697105e165c1ea8717101a1e2423e847f077a015c1d247898a06141457c45e98a0614142ad855917620ee45e0443b8c5629b221ccbd9179e2ef423880c90e3e1cb45e586bb0d322c32007cbd9019214dc9c28bc90c52116c21c8bc10ab2003a21cc5030a0a0ec42ab800f801e10042c98bd6813b005c85f4011818e004421c809d08764d9c38f872d0a021aec2f48789096e1144583478999ce119c58645e98a0233dc66b845b0bd1027600880c7013a10e49b3843b0a021fd467b8ce708a21e223fac0c90e4e1c7c280869919ae116c25b84010df64e1c67944b992321ff467b44398192334c25c84390d36319225cc71f0e5a10ec35d443999a64d9c65f845b019210e421d8cc288732b8c1e683c116ae341c652409d8022031c064843926ce1fd41bb8539007a027425c8cbf19a6116431483930f9a245441781df17ed245628185050ab6156460f83b9194912e6064853926ce24549bf84b8922b00f422c8b37220e0e4a25cd3670971027600880c708721fd40649367122a32fc673807f0b2616646718c3d09724d9c04e80df0c3e0984109829504de308204ec471007a14e41c987d70ee6062404e49158192245450c8b5704322fda50cc15308712456063843901922454608821902a62dca48ac511018e004421c87f508b200f4064853907261f4c41b891502a62864536c6eb0ca1286634d8219168d245621c8153018e00443fa8459019212dc2808b3507962b723fac0c91912328448a869b18b9003e25b837b166e1fcc3fa88030ec6003c220498784de07fa48acca126ce323422d84b70e3e1cb435e89148873004406380c90e3e1cb435d843919123284648869908ce245425b8921a6ce323248ac501160d10e639680c70e3e1aec00880c9122a10e448cc69b0d3231ba48ac0c919ee1cb438f86bb08721ff634f8c808f1312dc58244398872334c67b846526ce140467385e9896e2c1a21cc4711619105e08282b88023031c008437d81ee10c2008c0110076300a008cd0326ce336c31480c906fa14dc663807f06f61c7c281872d0a02105c67f859308761aec67584550d322c0c5838921087211ec3c485e9002110ee38f872d0d7a46f220bc4170802325220bc41726ce336c314837d0a6e331c03f837b0a02117c1c987cd0fae1dcc3c9882f0876300c3fe825714311ff628082490bba028c67d8355161110ee9b38cdb06f6140c28287fd07aa2bd21bec5030a0a156c2ac8c27077232c2063c0c926ca342c9c0837d19b63254063845319d6054c21d8b628bd317a4658443b8432300a063c0970192342c9c080c706fa3254207803d0a724d9466d807f0372070428083930f9a1ffc21d932118a60b9c5368c03034232641a889ce8877105c2a780c90a724d9466d837b0a0614143fe891715ea24541ea891901fe10ec629882f0c6a0b9c2ab86730b8e14c248cc0c90a061d542f48cb1077a2b6a3fec4390eaa17a4658847b00aa33ac0a98b628bd3014c28185050765105e0ef8c0286fb031c03f8097081e0df42f4841708b22fbc2cdc21718b9105e9b28c8d082e14e401e846526da166a2f4c07f26ca12dc2708c8d082e14e401e84650b37028c66b87730fae0e3c1e584b982a62d6a1bec0c700fe4d941be84b7191a14e401e83930fae1dcc20b84378312028a20bc25717f50e7e2d185de86fb140404b81b9038206240d089ce818f4d9465f8cc7191214e401e845907261f343ff9209199e153c0639321189e18d417386730312261a063ccc726ca32fc22c803d0a720e4c3e6837d0a06141425c8b0115ee)))) (q (q (ReplayFast.packedGroup 6 0x364a6d3cda71b7a0ef46cd448b80d2122c1db52f19d26307c75c52b780264dca920cef7248234f294cd11710bd495692a92991a7e0eec6a0529987860f2478452639a9a0efc79052559a8a3c341df8f18a4830efc77c4033806634fa904c7e710c947a61cd8480a3cf041415b51a3878a0f2c81d518d804a02fa8acc10b089d029633d86a88143029400180a0a27701848bc513582de0caa41ac8350d5144ce430884c940b44cc1a48331140944ce4fd833d141d446608482b683ab07540cd510b80c20ed2882c121001a028a872c01d04850a8e31682a2a1c700ec87250e18076438a7eed36526a53ac616e92b69ce307ac9204d0b8b4a44ca681c53f223113b622c84ec80af01f402b4b5380822d4a67fc03d266133de94c910a996311ac6584c3d8abe30f25a7c547169d2cde29c8b368d8b0d9c362482b83be20aa679c03d072533ae29f90d699c7076c0ab44f98a8e13e265fc255197d337e021932a99b70ddc8ac487386ee21ca427c1e3109d040e12f8102999f1d2c8ba488b999e222c47783351141222e19b834f1115333e47188ff0686223a663ced11c8211dc761496d8a7225b2661c54708e62d3a65fc07d0b2a08a2658c54307920e42652c101025d32663489262992b152c35b91ba98fb157c2b0873698cb15949a042f78cf60bda62bc22d26b1135e0b884d698a70b6416e8d4c989f01a41d94c43837606cc0ce4c3d8b3a15242984c3589e21132617c5670769309e399872b0a06051424d8c2180ca072a60fc47108ee3ac2609cc13059e0b3474d4c139ce20b947ee4c0d87960efc7c04b7f964e08345bf4be3a31642441024bd7a43e0ae25e7c1e7070215bc88e44ed896e337c276882310012ed651c80c312e92ece1988335133917de2fb8530971318d43354b4f80862d3a5bdc08704892dbe0eb910896af42ac0ab47af88ae11bc23687af19412cfe31582a0966f0ef48f44b0985be095c67d47afa6ca3232336c6350cd902763d78b37013a15cc0078b09171102763d78b37013a2cfc5ab840317dd2d5e3d7821916ae100c5a64b579852317259fcb570a76086401f936516de30a46468b3f17192dbe5ad80fd16dd2d5e08a90e117dd2cde10b821b17de30a459a47af877215cc29c83bd0f5e2cdc5ab821716f6003c01c8183013a03f416a91e696df4d1c5954b5797d615cc3d78b89001e00e429c809d166e2cfe07e9346966f1ebc1dc83bd0a724d942b98b97001e00e404e83910fae1e4c2b9800f0a724d945fd82df04ae4cb2597c18718052c9616482df17c91ebe3d78b09042e086c2998b3496131ebc5f58219168e14ce022805f0a652c1e043826f047d1ebe5ef821718291eb66098a408b3712dc9a78b36887711ec56d443989c6275a179c00107210276179936508720274230821718d1027621c809d0b350bce21c853b03be02741dc83790876140c28085050f5e306465082e508c632341c291350892463462480f9004a007c29186270a520fac6448219169a463c179911105421eb428a826f0b3230e23d7c439007e14ec04e81150772140c2808477077a468c6198385226a11248c68c5901f2007c2918627059a1ebc15082f304091ebe9b187ae8873027421c8bef08ee304221cc43926ca2fea21cc09d08c22fba04ec09d0a3646342a983ff087102761ff8115013a438421cc4391a06118c66d443988ea1174673409d8a06140404e844887730ee421c4b03a6fa1c9c38f81c10a021414380832d0b420ae457ac02507d510e62818505087129b698a83b294334bc40f743b9842e0ee24c3c5030a0a0ec248cc115233910ee2ad85590772085c21d43b98a06141463083b9182910ee28185050875245604382428f130b4c1638c448e2f003c204935c89f3010c1c7404d809a42fa25ccbad0e2e032223ecbc926be2ed21fac3c1077a3242008cccf096e338a007c00f07e2004202bc251086d004600780c9097211f427c937d176614d41fa8bbd007a015c008838e89f3032425c847d001e4df45d98bcf09f2165412a8535007a015c376911888fb12e423e800f26fa03245f183ef18061e241f68bee8f13165412a807d0a6a0ddc01e878918224d9c5fd845922b244143e687d70fa20c643ff8773222a332c05185bf17ca138c99047fd89c62c12008c59504aa01f401e80108eb31d641c7478986ee11c459f911722b112e6606847d819211f425c821718f91c5e10b8bb88d2b025c13344f987da2ef202bc057077a2f0225cc4f90b2a003c9be847d097200ec064853b0d2a05fc95887730fae21142dd82170af60e3c1f68c5c8d2b003c23e84f90b2a4df425c80c90a76025c393871f0382099c19683ed07de1c0438b81890d2a32542df8355068644ea38bc03b256226044c78771067a1e448964695907a21148678793266e0cec89644f9801e13e406445978b7a1d7c89644f9a6fa085c61a44b984b60934621447d87e2003a1d2c39324aa028a008c5011231003e1d2800f002213e434a871708fa164c03f8789019214d49b389150b2e085c10687fd01921c7c281872d0a0a054c35d8c81097231bc6348c1508aa0ee4581847b18c11ff610c875b16e5165e1d2800f00224d9c0648bfb1822165c4c38b3507fe11f43fe8bee930f304438f872d02a62ffc35d845516190e96007801109f21a5438b847d0f1201fc2c980c90a6a) (ReplayFast.packedGroup 6 0x157ca15942f0df952567088e09077a381a995c06126552ba65748aeea85f19a4a174a8995120c4418b8a7ea227444c8114a8995120c3455f4c2f884230baa15c60f2855524e2bc857d15d93e267c4821704223b227c4cf3304123e22a48c25b1da9523e88b838aa91b084410b8eca9ee73dcc1068f06a9173db4814820d1e012ba65748adea913157c2a685889bf337e412d82551dad37e66fc824f1bad24b610f87950f85249e493892d086a247a7e0cf3f1f8238eaa43c25d04a609646e85485811e0c7c086817ca907157c3005481a1d23ddc23684531d4d51fe2a88396a8fb017ca20547b872651e6273947790461f42a3ac091099a05f270bc4631c2d51a66e782511d795196a349464a8e741e42308eb8a8d3092c12b8df8a86f51a4a1b8e56a8d3117c23b8e4ca3bb150c020847723ba196aa2fd469152b0c3418b8a9483ab04ac0ea5455a8be515410c820b1f1d51c62b48200a8df269419a8a7ca8db23b419a889e83ab455c0ea4f9d8b2616547ce546b84ae380a6adcd5b1e0a51ac6a54d5ba8da51ac1048d5aa8db36241058f70a8d708541078ecea89b3c14709824d1f45508ea11825504b634e2a07d40f1f263cfc1058dbaa81f503c6a5820d1ab5503e10c944ca7ff4ffca07546995a20c44541546788e20e4a68dcd1b077a347a833c3cb077e419a588c57d0af62c42974c08125d1260618d8980a8cb3b5c1288dd6a8c7095c1258de89a2b092c68a546188e211646d7545f9aae351c1068db6a8bb07741ba545b842a082c7b9545988e22d3aa2bc20f1da1515679c82131d95514e85591c2a48b31542a38043248951462298f2ea89f150c7a0544d9d9e084c79f544b9cf23a2422f8e7ea8930c5c18889f4a88f03f42308a9ea40f315490384f8a87b117c8b04d379d9a35646a48d37042234f26acd43d042e08246ac543da87a361a766d4470436083c10a8ecca88f3dbc76082131e053dbe10c820b1edd511629f85391e7d510e29d85410a8e4152a20c569222150fe2b48277222150f61068d4ea87700dc8b05439a87211dc230901ea8733ffc2318ff49e8f3dc41278f469a6350e46968d3108be34d2a1cd43908ee11846d754399b36118c6c8543788c23cbaa1ac62b0cb150ce3148658a8633c2c72484631e2950be332858aa85b12942538916a857157ca14c5490b112ba62518ae8a84f360c77f820b1ed5509692184b2a65f1c9438e86fd265e19848dc54239a2a093c6884fc1849a3f029a8cd2126a2352aa10cf1304963eaaa0fd0ab02bd5076229846b1b5d506e020847722c14fde31f93f6a83300fc696522f8b2a095403e922f013d505e29f8160a81f503c4de5415866a23aaa09c6690aa95036a0689b5140e0cfc54c54118e4a1c74380540f953a0cfc505540da81a0d2c19a89fca81b261419989aaa817055c0ae813d09654a3e3a1928f06e150260858448a80f15dc3054ea19d42117c74854058e8a0dc2a01c3bf1c494ffe9ff89af0666262aa00c6650d794ffe1a5833514014ff69fe8337069e26ba9fecab5066a277a9f3c22d24f9258e49f89628e6706ec0e1809521551cc639987310b4e091c9f3808b03954a3e3e486a692af44fc94249418e4a1c7427a928e927f24fc4a0834312ad4fee19d833d138128d606280c3146924fe19b834f127d4fe62ec8530a7ef044422653f59b160efc7ff53f3a79612729f8c12b230d4fbe09582f0a7870a949e1832aa6db01649b653ed875a01b29f5d00520460ef47fb53e986762a629f3c08f27b54f964de8a9d06862b4a9f1c86101494f8619b89aaa7bf18d415b53dd8e862b3a067c0cf00d94f6e2d38246a7b3159c1d853d18a2e4f429ebc2c91fa54f561988347069226ca9e9c32b048d4f4628c8600a79f15dc6db9063a0c60efc82853cd810a020c0e553cb80ca0ed29e4c5a704854f1e04781caa77b42ac9de802ca78b0a948c193c383760c0a89ad1330d4d0ab61569134a783157c2c453bf820a4ab29dec12702ad4eee9dd897f066a279a9ddc347066226029dcc3030602050c88853b78b3a177a9dac2a506554ece0f381eb06014ec62d38914a75f1c9438e86fc9d4b157c2c245f78bf617da74acea508a63a529d6c35513054eae27b840ea753126424a814507694e9e0f583850c7e14c245ac8b3116a14c29d2c2a90605029618780a4a74704ec8be53a1855247fa9cfc2d11ddd1c2651184a514391aae78e83bf1e211a9e35587090d4d4e762538ac4a73705c422653998e3a1cac33386bca72f05c40ce539589de13629c4c49b271212529c9d17f09b51fee5798ae50c9a29a209ac0cb026a1fea9c8c64f14f11fee1cd867f0ff54e3e6068f7aa71b0d3c4c54d9f854a191a23fc13508fd34a66948d9e8ff71fec20c538b886a11fa9c4c14108994cb60dd8306a0bf1364269817522fd304e609932c9b27417c6c9538787960f14784538380860e4a9bfc31f03954dd608681caa6e71bb4374902c96af147c28e8b56a6db15741d4536382f605cc226535f828e0c12830d04d077a41829aecfc11f560ef47d753539c76387c1de8e26a69f38ec69083c51c4d41966dd9055077e419295fd2bf0f194d1e09592589a5334a469a82cd1af14cbe392871d265d4d061728477169d4cc60338204a65b3c8472582d11dd54cae02e849ca62b01ac8884d9f9a5235326c9cdb11b3e)) (q (ReplayFast.packedGroup 6 0x3aea842c46d08ee4212a82c1e900c20e040229504860f1a1c183559b97120ba2accc041071d565e78186991e0d4c4e18d93130455565609e868509621262ac9c22d04f956462d1826316f5212e1888a3a8c0b1bbc4258604ab1f04ec99851e5a3ca04727eccfd91e29563626193f6ab17076c869558988363e9aac3c58329a15616ab98298ab07536c22654f9a9f21f7aac0c5230a361612abfc6230b1955f62a98672aaf718cc261844caaf30b7c1638e76aaef191c8e684b2aaeb1a1c89350b9854a47322dfc2530b7e42e48aa55738e9e45d24abc9570c8d55c628c85290ce54aae95593d527f626a2ab7c6ed21ad10de03f8436aadb11c4679556b8082047aab4c09d29a548862819220a9d7487c15d51d98c5203f48ec54c784ea44429a5c54526954d0e2a38cf2834f011ca7540e784de4d0c08140e181c2069c07347c58e821f0c3e28861108e531c3544587a94e161a0eec74f03ba4422ab3c5170a4619ca872c20103fe1484872556589ea1c0a9e3c23f01164f1aab1c6d30e01481690280e4aac31a1c361555f898a111aa25ce8708c23ff2a1cd43928955576290852905724ee2aadd3f72509087e2bc821ea9cf03fca734e038e5651f41824de59bca092c701555983d2099aaabd53505d5555612e8dd49fb30b447ec82cd1d2d554e2a3853b1ff5513e29c944e813700ec0f792af013555467fb901708c23a02aa6c5210a321612a5dc1e929754dd664c931526bd3eae1b4813f26ea387e34383029bf337e47d58f13049a387a8f7c293085e0a42837c41b2275413601c81830145411635b91ee9d2b011c652818f21dd17b62f68ead209a118483745ed9d2a11b422b9044826b17b409a552f8cca54ba601d22d25612d8e5b18c0298e71414077955096c75534311850518e60df45b14c73842a31caaa8c6230861553e2a4861b0bbd5536064821718e511063148440902f1a1424a4809902e2022aa5c6230d8555261b585fd0e6d551e2b183b082eb05e40ba5545aa4e168426c55438fb20e82aa0c45919b954fe12f9358aa7705ec057844b2a7554f60bd953b8dbe0caaa9ccce108c2326aa9bc56325a954d628f852f0cd554ce2a5866aaa63326c6148b6c8b430e0c2a785a082eb05d4016552f8e8e1afaa96c5f3278154ae0e1849c815f05ec057552989f62c12a93c6d70db614c2a19c54508b61bac1709432a327150c8c955258ac21a24298552389fe2bdaa90c26f2629542627f84fb2a11547e952852325ad33a62388ce8aa3b53dca8dc1850fe6546641284e88b4316842985517807a53dc883838eaa2b0b845a746118906328a1efc6110e6d020627f84fb010216641ef45b78b2653ec85d85b6a9db53eca769500aa274a9467055118092527aa87c4fb09e22baaa86c2592189448612e9120aa1742f4327912caa131f743ec87f10f9a0f64001838ea9ef13fc27d94f6aa0313eca80519388be0e448c9950789f613f4314843caa0b021c0165503803e45faa7fc4fb09fa117c31494ff10bd540637384e6a9ff464c21e54fd90261f7aa7dc4ff09f6164c1eb52d989fe13f496c54f9902612aaa7bc07f07b153d68c994f0a9e7061427454f189f613f407e843ea9df0f64a76d0d1104153ae083802ca9d301541d154e78c5a0a82a4ec4f529395396263844d08921a2493054e388b22d3a03ac07522f953862c983dca98b12c4a62538786d21a1c39b50918e8a530a7d3c06b29c138c62c185810a61388e34286bc9c33424410342d185a20b941678e6e9ac33e9c7d483c51ac1350670c8e23077a38c2355cd41270e1aaaa70c56f076935066a48d3f077a3502a6fc68d09350b4672482d11dd14e4629085190b151fee3fd939114be192c57154dd9ae635bc1dd8d6ca72319249c854db8c7618dc39b54d988b63c2aa6bc45f1e5153562b28204a9a718c43178736a3ef1b5419751b383a247da637c0cb236531ae6378c6b0395534634186810a614fe62e493f889e71d1c33284f2a99f1d3c5b751d38e9a474c340865d0d7947c60e891f0a99b405c813845f1fed47c68f880e4a9971d1c37d54c9808e527aa63c7110c15374e6e082d11ba55316342849aa987179c0619194a98315ac39b54bf98fa1612a57d295295d4fd68ab819c8aa3154485f500da7ea403283cc45908e241e2a5ec129024a0dac06981cb02da4832a5dc1e704f952e68b5827ca26b15dc89a9406a96f01941d954b58bce501aa59c33d06922a6aa58c12b034552be5608331154d501e3a094068d4315dc3504c418a9e31042ef51d78ff2475aa56c633088d4296291858493ff4294a5689ef066227faa56c34506662932852ca09214a295aa39d47320ad52aea5589eb140e0d2450a54aba956294c1a68a68a9570d141a98ac0915f128449148ad915a22bc01654a98c6a0aeaa53c5170a42177a350c6a10c15529679f94a384a63b8aa50c1bd033d4bbe4f392ef13e5527e0308078a93b1774381549b8b3e177a091c5830b02447204ec09d019104760918005023952662b18588a613157c98453e5a7fa4f92a4bcb191642138c4ed51338af6181a03bc1d9025601dc0cd46a1a2661a8267fc53f19fd46461199190a88b151ca2254178b62505a9eec74127b94e9634593a4996300dc65853a18d164e82156c6d905594d7e348935ea62b15bc98a522b89ea48aaa17c7250e3a) (q (ReplayFast.packedGroup 6 0x47c443e51b3926a0d8c947830f11b91a961c08385027a12743918677121a10a435295ff06962492352c90d051a23ec2e986430d4a219c3bd8913121221f406291b28d4b24d447d874306c60c5c352493987020e1409e849d0e461c6c486922307020e1409e849d0e561c6c1c184312a56109c0de893920b70d7447549398862578c48680270a5645bc38085dd0485243649c890d06ba14b428e852b0a4a416c47d8349069e0d3444e88b5017a589a82dc3850702076c884871b284938ae15291fe920f1f348764905920a10d4483492b82de14b4015892b24ed386e12192349257573c15b49258a5a14742958525116920ce39186fe86bf187c37e435d86ba20cc44e435d86be574c1ae891c86bf2474278835d86be24d4365892b09f60d74497833712490d76324873b06ba2422419c34306bf24e4af2835e8d9b0dfc1c185dd2bb119e6a31946886bf0d7c18c802b0046009c214842f0cf257c447d80dd06ca57d4486817d0966076c41c46798ba20c641bf83830cf2103c19a96288cf30db4484891d080e416ca0a435f925e24ac1af86cd09f657dcaee89350cf220cc4248e1a88ff10d423f4e1babba501c4844da19c3638ac22f8e389b2b36546d083bd1b6d54ae1c08383070a1c8c392952a91bf236c2bb88de98130a94174435d8cf20d741b195dd0aee3022492d5d711f519e61c083850cf219ecafd4923864e0ca40d889178e324422486c36327a9128e05e81a286c7127cb0f84a306c624e2251c92309462474486889d122e00ac1bf801b070a57b4495843509c24104492846b025e199483a4363894624341b1889cac6b1b5437f492592460dfc1c29634921b128c4868924ac6b4234748963388ae4102486c9232ba62434095891d1246127c1bf83851256235421a96332aea473caf8831321464062b19c923070a23741849019093e0dfc1c290a2921b248cae9837f070a2474846892b086a3a3423490408947128c49248af88a23a32251c8af121a128c48148af894a22baa0ad4151139248e2038922ab3b56742358453203d58c60e9819b2c5f06ec0ad562d83a64782b15c7cf07191cfe39f91f086c70d3cb03435d86ba0d8caf888c4ac471d1430555dd8bca179c48995e3118950b606285e52329248eb118923122f245caee8904924750b4b148923127158a627a889c924758ac49184a31269248eb159629124558aeab988fb06920cdcb13c89d11aa23ac0e9812b23c150b6b13942d094658a62528902a85b589cb11942d1209589e296851d0a56149449a957311f60cd41a78347069623ac49c88d5116a1b543a386650bba1bf2b12c2572489588e24f961eac4301fc12685990455587e1c08385266558761448078ac37070439b54e781de49c242ec25b1c191ec630f829a8caf150c31594e70f62217432b56198d0e0c02b0bc16f064d585678c83bd1e65584e27e84fb08854a360ef85410b264a340f7561180f2583aaf3c289239d4f56b0780f72bce583a95ad3d52569583eb078d832c2236c410b8d44ac23147429290b4ac1f583c28e85251dfe086485a9022ac1f14742928215043642d4799560d8a7e2142b05c53f04aa16ec88b8850ac131c8c38c86beac0f55cc47d560585360a541b695f0ac073abc2309070ac031c8c37e55ff999e23eaa95d52b084d520624f9480abd757ac49c55f1abe20a1447d55fd84ea072a483c383070a23940578906abf723749428924abf306c488455f1abe223eaafbc9350e8224baafac1d706e957ce84d827cabe30a1caf18430a26744cc03891629a2b345468855ef9e7a3bc41628f00abdb0e0c1c29348abd72274271892aabd30a9417555e78046006c03c55e587060e1436984ef09a5578e2ff83810706036c21355e1836a09f2aefc91d113a416caebc75116dd5746835904908be41fa82dd5d12bae574c296851d07020e1449588fb1272416c492928511ba577c3358935061e192481655df870a565282dc381070a10d482d839b0852244aaeec385094e128449a95dbab2a2492ae8c61f2ba11c16aed87051e7557463a487010daa5742aedc24b04b23ef2aecc0bd081d574647d95d9017a5742aecc8eb0a5a14742958525066622d2aebd5d30a5a1474295837f0a4a0e0c49584df12721d242e8840f0e0202f436a88b511d6575c19988faabaf1d245b755d58d6e4922ae9c17124bd40de1e29036aba30dfc1c1840ea307460c36a82e70dfd435606d90d4ab9f074c095819eab9b0a9470f543f8d0e0da41818301038e050ca1f8736ab9718ec22355c983a649fa9eac34f25554ad695593d525694e5e0e99396ab8f04f4258815aaaf3571c1709578ab8f571c72b82cb1c89571e16482e31de9571639b84cb2b05570e264817ca41348241e755c19d0a3fec230901aab7f199c36055bd860a56ee2b5869125a956e6877819cab6f02441f54fd98ad61a1496a42d185a23f622cec59d0b3e1cdaadac54f0c6619caad9ceaf1c9e0b3c73a55b18bb6172c298537f85f64dfaad7c7470d8556b63338554a5fb146497e55ab9e1a3c9c2308e4eab531d1c33954458c661132a21c08b011a16ba789c72b0e3a1b0a29ad443288a3c4c29a8f10ab4f19743318530ab4b3ccc34d8f36aac31d3cab055a383a652f40ad55a186aa2a82acfc74b266956767fa84551ffd421674b84671d213ab68428ead08d6) (ReplayFast.packedGroup 6 0x22a645588ff0682238a453c3170af20a3a451c1eb03d20c9c19481bd0e4a52ea404c0db0bfe52ea0b4c80902d1221644288a3115222f4199834d1176229c46348859172221445488bd1182231c45383351175230645488bd118222e645c88c3817a1754aac48c1869e221245cc8a9117a22e4463834f066e221445d81eb03d2585a45cc1e9117202d445fc5dd04cd22e64548298916f02f413348b182560ba2456c751221122a645488bb03d622b445c82eb199e231c1a18885299e54d2456c8a911760cec19e88852bea231a454c1eb03d2248a1afc17b06bd229e0f581e9238122962fc827c8ff31d0c8f844198e461c6cafc832a87370e6c3fc880708321c448f4489f89061b2244ac0410a863ac2448c5ab122922362f2828e852709bc14948878d5e1ad439b4883a21a0e3a43fcaf1138a138c575487d8d9221eeadd912690f311cc23090188f4717d470146dd8d0615c2352c04101fa45341c8452d95460cf4572452b9eee43a4a4096028a4b06d4a50451d809201e2228c2131d8d10b600d86d90dba38c21c2c0371a050e0e235845520810e06233846508a2411a1bfc4e109ca2c721b1c34314b9073e0e781cd12bd0d7e0f581e90dbe0cba1aec1cf039a21ea17cc2f906920d1c4ea42f994e20d3c4cd428f8e8a478a00dc36327aa006c301835f0a3a0dfc29283850b12242448e857b1ff6406c29684611b0e054c74242898a860e42015c0f70535009e1e28ff0804738441de8e08803700ac01380230706006c484828f085a0a2446e88c503e623141af835d070a244c63787a30f660be4aed428f80f21a92015c02b00460e0c29282050a3a21fc2c480f71a6d00ae48480270036008c06f80790a4a0d7c28e837f070235ec6be83bd216a361a013c027121201c443e402786ba0e14aca8383051e23740118525040a0a241c0842d00de0d7c013802b041607cc46188c107363be2147c06f00460e0c29282050a3a0dfc1c0890b0b1221e410586aa80570d7c1bf83811eca0efc7b1402780461494102828906be00ac013852b0036236c45f81f3051e22b41218d371d82186c7a34879a71e30341e28f748d4b0d7c1bf83811af635f41de86231b0d19fe6be83bd1b0d14b61af838109e70efc1e5900887070d741b18023003655d427983830a5a583caf380788a5b0d7434391cd2aea13cc1c08385250a0d7c296802b239e17d433f89030d4a21e415c88cf06320d24482890f18d21b1243cc35d2aea04ec27995cd11211a961ae9575239e008c00d961c8cff0d74aba91cf0046006cb0e887906ba55d48e785f50e9a1a1c8e6813b09e607c41b4835f0a5a00ac1bf8381070a467c8c386a5233a1cdc44182b921d619fc36284f72bd650e48068e8305c62342441c35d06be14b4295837f070a573444194390cca1b8492f8405080e0a0ca25826f290e249243cc35d2aea04ec279802b003621e409795cd2829220e44a833511cd21e61ae81530d4a0544aba91cf0bea1a1c8e6813b09e607c41c0836906be14b4015802306fe006c9f8887905720a0c33f900d1106117c62e95fc910722c41a288d08cff0d74296851d0d6e0274362867289e757c48e74383921619fc1c08385250a0d7c1b1851d06fe14941c184f30b124faa279c35f06ba0dfc1c0838502a6247c493943920063fd435b83bd20350e0e1ae91cd0a5a00ac1c18385015e23b415c8337066a24ec279889e8cff0d748e68381070a4a14296802b0706242c3528927015e19fc15c46a586be0dfc1c0838520063fd41df8d808cff04ec1ae95cd27e251b21afc88306be0d743529575239e578c140843088ff19fc23f488386ba0d7c14191cf2aea1a9647d830d11b90d7e47d835d116e0d7c189830d114a229c332868705e24f1409588a9066a220a1afc8fb06960d14199830d116e223445b86d511aa0d741af88c9110e55d4352923486bf1d34332835e911b0d74465888d0cca4fba45bc8fb06ba22dc4978313061a235c47083330276573447848b791f60d7445b8313061a2294453813b2b9a0cdc45448d591f60d7428e85250b122354189830d114a229c343813b2b9a23ac4548337116d235628e852b11aa177c47248d58a3a14942c488d491cb581428e85250b12239246ac8fb06ba0c4c18688d511ba24d634388ea91cb03dc472837f07021aac12b825901e64d3a497c34d11f52436213843091f7581c1ae48e591f60d74011801b00f2581c1ae8313061a233c46d91cd02760a94448d3f111ca0cd444848fb921a0d7446d81d9061a23ec495c74f22112436486835d0d0e147429291cd2aea0c4c8e788cf054a2394144858911d60cdc487490d86ba077447d48eb8e8e500246fc1b3221122d6a119350913b0f2c7d646cd8d0e0c12352c26f239d0d7648486a506ba227449a852d0a3a14ac292842f2bee24bc2bb86cd116a24341a595fe8d9b577449a836307020e1414593d511f612ccb119285109a4f8c46e435d8d4a24341ae917111d51a961b18381070a1a9446f93d509664a14486835d09ea1b3449588a891bf2424124817f121a13d4aef890d004e14ac21895e31c36416a352c89d06c6008c00d86a509665842352c90d126a14741c08383070a4a1409e849d0e361cac39189390d4a57dc2028431084e416c06081bd036a1bf419586430b1e333c0ab88fb00de073c8d988df061e))))) (q (q (q (ReplayFast.packedGroup 6 0x286c38f834d16de2b12602c5030a022c5c58e8435161d2fde26e81b903820684393871f18f12dfe5fb84b717f52a8e34395750d8615948fd911102ba427489e46cf889a18cc36786fe94b3295435f45bf96fe16fa46fd3e11369106620c93c306061c6446f461d8e9e237c70f43df8c3a0f7a52ac6670cbe14c242bc62b0a7a1ba42ca865910ae433c3d49312922b4d6415d4141922a050424b4a3b8d0a1afa516cea9211a3a424ddd2fb21764b4a4dbc3bb1c4926462a58672928315242ef493b80d2308249cc17b0dbe4ed249bc8a1033924be04985ad0485249e0b781d3033d24960e9919f0335247e0f8918b0aca027248ec0d90059246e28084ef21ba46ac39b4915892a326434482b6922745ac14192ea921f149c2b2856300da00b2485c6d30df904d65168a5314aa28ec09a8a58921326444d089b7026a26ea482c9571f4e4d7a481c72b0e3a1af247fc53110e2161247ed163280d23ee2b2858888ff159ca60416982d211fa00dc01b2b4523de00d95a691e7006cad848f180364fe2477c01b2b0d069e00d81a691db006caa248e98036549a473c01b2a4905d600d817491cb006c91d41238036048a471c01b23a5238600d94d091bb006ca5e48db8036480246cc01b1c61235e00d941e80ef006c03b48d38036514a466c01b265d1cce00d87329197006c91f48c780364ef22fbc01b0bed231600d8c3c819b006c06648c380364a2245fc01b241922ce00d90fa9157006c8b348a9803639c2450c01b24a5029e00d80a6912f006c8804893803646e2447c01b226d218e00d88629117006c89c4889803644c20d2c01b0349221600d911c9103006c856481f803642aa3d3c01b215d00b600d802c8a63006c29847a59ba6379a289c5110a251e1e28f8527216919e60f581e72c3118162bc87c48bd73a141068e46871b00f41c645bf964e30141088be68a5f37ac1068e10837f06fcb0d430783d6079c183438388ce0e0a276c36d256913063a7943e897b2c9cab4440b83a242421fdc54b261102960528d5886bf18ecaaf435d8da64e52151c03b26950a462a1956c844b151ca274075827201d20f9c26124f1034e00d82691012034a058c6331fb9029610a8f6e81370cc49fd40298e86029200cc0b111660a44404822500320a8c0f381e90166521c33c81f307e21004a32802904ae03dc1058d1480530a8c04d84f5252605c40bf86e30a5e07ac01481e91da63b6c77084ed089a3b72148c1eb03d2026c8e088e881630a8c00c80b1013607a445f401986ba006440482690522230c151435d813600643a48b6f05470a8c47b81eb03d2026c8e088c48547333c04d41f383d251ac772409b83e6026c124888503d607a41a683571152585c44741f3813622140f581e911fe0ccc1a588a111dd026e49b809b110a07ac44581f311c60cf445888cc83e70cdc474409b813624da05ac5990b7d026e0f581e9064e05bc4638885101222240f980b5111e0c3404d81eb03d20c9c0b7835f06ba101c0f38f6c813722140f581e9064e05bc4638889016a223c186880906be22040f9816306521b1c18c826707e2079c6f5888f0692202444b81eb03ce07a41fd84bd0076102c7a58f5700fa459428485eb0546026c260886d0f4e207a205c03b03ce07a48aa807f06ba3d3c2058f4925b631521aec35d112d12f60f381e91d7a455476243fb912e22040f3879f0ee20fec20584bd06ba3b2a25ec4bd11010fee3cf877107f612f601d84bc87f7079c0f48ebd1d86062e01e92b0816b202444281eb03d20c9c0b788c7111207cc19486c706be0c640f3834f06aa22ac47984e3016a062c13383fb07f2181475e8ec51b9e45543cf840b0ee23b0c01e84bc8c0b0d540f386050f0e433c3c58c55081637b2302c34f11560d54404803b0baa12f447e87710bce1cf43c88cfb269618123c3c1e703d237a48aa8dee897b202413481e703d2175414c80df25e6027c03f8f4a87f707a41a788ab04ce0d7c47984e306aa20240f5832702de231c44481f30632079c7a78ecb1be201f401d83fb0f161e4486787712c4245948a385eb10361e94436809e87f7079c7658c5508023de20c5c8ab04ca0c640f381e91d9e3d447c883fb1f064554867878b081a31547be40b586be22141a788f309c622ac1aa81e90b62099c25e80b5031512f61af83190a5e07ac01481e703d23af47a28f4f0a8210347a48043054611347a6418b910a22ac0f485b104ce079c0c584071d95062e2ca8885115607a42d88267012e0c640f581e70a82062c7ae840d1eaa31543c590cf22aa0fec7ab418b86be221447988cd03d607a4193816306521b1c18c8893097a207c3c3818b022a0ba2449c62d0f560a8a444c8d9069e22221aec4df112502d605a835c918f07ac0f381e906520c9c391932c9147075c91c48a1ac2e228244dc51f0a4e1622442c937110a234cab988ca910b07ac0f4833d06aa23a4b0b889a9013221445188e9101223dc1998337066a22cc49b88c7113520264428285101123567c4911291a3083c76448cf8af2182a465c1eb199e555a464c13d298920264428809050e10c2463c1e703d213d44a080bd2be5031606291f0918b226c19a88e891833dc4817820d1e0922f67b5820d20450086494889b09c2246a00cc51f0a4e162400c802100f2079c69b48bb818a1fe245cd24710c9) (ReplayFast.packedGroup 6 0x248457483d514c91ebe0e083870f5e260624f87270a062ba43af8a5e923f31cc0e4471794da0ee448c847b0e2e12e400793688e2f07041dc83bb123211ec48f8aa301921c9c59b87d3106e26045958c110d321c5a595c1c107720eec3939624954703249b2809d152308345fd4981972e4d949b88ba925962e121dcc9810392341c06483b9041a2fca4c0c1c1039200445b1850522762a445368b91080a32dc4c08cda952307041c3892108a62f924c0c1c90a0a44ec39387d70f2644b45f94919923207041dd850315d1247e0e083871242114c3d79365130124660e083bb093e1c9c2818a610ebf00445b181c703721cb4280952f09ee04ac0ad41c195462fbc5368b8d03823284393801116c614142a2891908620fbc202860319123274896825b0ebe44aa48cc0f70391237e95e8cfa8d2f44b401d92bc8c13148c28d858883832a8c0e08a6d171907069b28aa3191a07240e385030e5a14143048c9103822ef4007913b0a96321423d86970b1e0c0c6248c5d235e306417a8a908d2f2a8c6489365191a14140e4913b190a11ec393850314e60f560088b630a02199434b41c1954600445b18115012e06e40e0850111be0f5464e48df9546182464887af26ca323407e872721c22fba304caa317ee3174064821717dd07260e485030c122d4c259919d0d6e04540078a6d165518260e381b902be1c7c3968609123e4e14a1286bd25824672304c1c916e618243938503169a46749b38b5b16fe12cc3148693184107260e482150c13071c0dc815f038e06e430488de8e2f1c5ca0d48df92321a4c59a8727175a2cbc5f580c911be1adc9608bf318222fbc38b845f077e50ea48cc72d17d6032446f8919175a4d9ca124beb966a086c0e443d58df20f525f2d36519512d1e137826688fb140c280847c965f2fec9b38bac92431ebc4908ca117b2114c9b38ce692431ebc235845512422ef20e4c1c7037218245f58b470392071c28181b903822cbc63584b317724d9c63480350e4e1a4c5f286b711be4b046408c6118ba18a41df943c97cb08640644b7f96e62d6c22f8b4c96a7071c0dc815e965f071c0dc849f02bd29b6008840716c5261e2918670923f140c28289870a2e29b23c4c53916a51c9e3c4872719020b845f54735804a0912393c789165e31140e3872d0e4e02740f8830521422dfa393c1c703721c9c5fb815a8e4f152c3c48b2f188a18d40f582bd0e6a1c9c0e3871f03821cb48508ccb123e0c12597c789058e2faa551c01107fe2d8a3c4cbe50f120324108809c8f132f943c48bf717fe2cba3c4cbe50a960af439a8727038e1c7c0e0872d0f124ecc18183050c6a332c48fc58f123e14c419686b704762a8a5ffc49f17ca071c0dc872d181a07c41828bfe981b2f9404e854b16fe2f9415e87350e4e071c38f81c10e5a1e249d98303060a18d42c78ccb123e14c4551823b06592ffe3c4815a97cb0b4c16b8c1097bf011c0974789a1421e2415f8be48b3743443ff859a9797093c97d4b7f96fe0b7c1698bb896ff2fac16a8bac965f2ffc16c8bca964b4c6421b4b0384de097c14a49cf808247924c4c47b0ecd1106a70800d0881237e28185052a8d1ff62a282cf28691c5e314862b0e2e2fea32cc6590a22431238bd37117c91a9646f89ca87ef14e40208392804355ac8764011981a008404e80c904223034010809d019200441098b4680230084064898918ba14e4606936518d200441fb8d0702a6318425c83bd030e1a92008cc0d00420274064801117be1c5c34f820d17d51c5e6068021013a071c06481c9037207041088c6a8023303401083f70ffa1994537865d013a03249b2801109ba1404106936f0e2e2c945978b0316fe273a5efc3f71619008650e8c0d038e06e498683f70e3e06e48848ac5004207c439681c7060a287459d8b4704162faa59dc317260100860108a1d8c4614141be402180422cec606854b237630340e381b92619008660681c703724c34606854b0a02004401087350e4e071c38f81b90e5a46742c78303143a247c1028013003a46f446b4a1d982a08545ef49898ffa1374393871f08021c021fbc7270ffa1c7c26e83f70e0126060078b9687ef30349b283f718f21ff4606936507ee17742a7801109ba1c9c38f81b9038211cc2328bc919ae44244c093ff23060cac847858f143a2e5a4c0c71f03721ff4606936507ee11cc5e491090bba004439381c1020a0cac9ff43f78802117422c83f70ffa17740088501191212dc5f7898108122e324c0c257031226221fbc7fd0bba3034008872703824df41fe83f7065a30e45de8b8d199609440c489811891303638f872709ba1ff460686fa8ffb004461e87fd161d30f6280837f187a137c4ef4c3d8a020dfc4ec4c0d987a374c68a93671ab211d46064d5997b211cc6ac4dd388b611646acc40119413456673847118f310046464c3d89ba1c9c38f87fd0dfe2c3a3fec01113a214043fe4c218a8646949c14c0d97b2116c2388bc9270a2ef2602c4a516012fde35b91bc943b1adc0074011838213740dc81a1017a00445fb85030a02287450f843514352fde5fb8011180a0d3461084df1819308638f8501184100465fb84dd037207040cf9367034202f461e83f3081200443768a2504b22fea61ec71f0a02287c58e834d18432dbc5664c0d838213740dc81a1017a)) (q (ReplayFast.packedGroup 6 0x222c8bf4ed3801e0eda762cb8d03fd3af697b82b6888f417c2234eb19be2072a750ca550d79346e03182049a33346468d83cb280537b67828ded1d0d3a663a387889c2b11ec1024d199c2a38741e28d18828320fc0a04e9588e611dc7df4e9188e611dc79e4e8d88e62d8a745cb6308ee46b22cfc59f1ce31b642984e4fa4421a342984e339c6258525f9d5b317e64e7c79b49b7936e38541e08e1c936f0f1c4db4e319c623c241e08f109c630f1c1dd8f1c9c5b23dc4814e2781322782712c46108ee38b270dc88b1c33042c8bf4dc79b8a373422f8dc69c17382c23984751ffd382e7fc8477205938262388e829bf711dc23a90489a6711b4237846920a534be23f83b49a5b34b47498d33077e3a62696cd2d07960ef46974d2d9a5a0f147454df18d1e1a2c2984def848a14a415d45a98b52072a6f6c2cd1fa137a677b8f03077a3be259ac1d3166936967998f0d077a3c626cccd451e660f2c78645f99e1a393c2398f30892706d40e18bb102ad0ab62fc88ab055a0912034c0690925358e04580dc9ac341948d18d99077a369244ecd611bd222746b14de9877a0efc6b24dd989060eca6e9c3bd2015356647086bc9a2b052c0a881c89a0f341c39188ea9a1f07c4593871f05fa16742984d078cca33de3a386fc99cf081447288810391335e39187190d7932b666b8cad1369335e1a6834b1395065e0cb81910391334e0e98838997723841fa4cb78dea21c2656c357158132a60a68155039132969aa86c10a9e2382650c8e5039103c6082802c81d303c407481c8993b45a4979413fa6f20ad409f8c7c9923207c88f4c8d99021e42644c8e909a532160c386ed133d320601c87830ee2441263ec6cd060a15842c24c79a03206147054c7380764cfa635d4fd095131a640984a88d2f096c34b4c618d0a4ea2606cc0d14f13176048808d0eb9316618f826698931c7c15b4c45a24e55d42b0858a987b29ec1a78a5a89a313446194be397c630f4713824d1f5d30f6127825b1bf530e630a93c0986716a41f54c19899e06fa60ac6ed0b7930461928244925b24b41b84831864a091a3bfc6d302f9048607e81850072166c3bf81208a2b01fc34b44418a7a164c1bd84b70c5220c428a87f110061102606cbf714c92ffe12c8bfb84ae38ca5fbc4a514e52fcead982e5059a3fa25f7cdd51e0206147234beb87d213525f2c2cd05b23f2a5f1cdd91e3e095476c4bd99dc2378412a8f3a97af3f3407d8e828e131c245094bc982ee05cc0164bc58d7e1a0415b4493892649425e0c1b524052ef61b4813b03912ee69ac93f69763049c09680d2975b076406881c887370e6c95d4419854a10625d4c61917371524a4c4b9788ca12aa5c8c0d304f924be137892e971b019c03181c8970b4d7c2254b7f8ebe2dde0c681c896e71a1425886be96c72d8c5b98ea708e23a325b9c45908b63a5a5b1cea11d692d6e04781c896a7075c8f04b4d8a8a00fc75848638a92218ca4d4b3f8cd624ec31786310e4d24ee852866a801f003c49d447f801e11fa49bc00f126d23fe00788fe87bf003c1ef4887801e221a59ac00f2b711676007859c965f003cae24b2b801e560a551c00f2b91006e007801a953f003c9bf45c1801e1702548c00f278d29b600794ea943b003caa44981801e3a52490c00f1f55247e00794089233003c5eb48dd801e52fa459c00f11b9228600793cc9117003ca6d4871801e534a3fac00f1c311ebe00791c68f13003c9c3475f801e32923aec00f21dd1cde0078be28e5b003c63e4727801e453a362c00f0d891c7e007921e8e2f003c93f4505801e22ca085c00f0215140e00788a08a03003c8b9427b801e09ea25cc00f223511f6007887088f7003c8c54435801e33da1fac00f11150f5600790dc8773003c87942a1801e43c20f2c00f21b1040600781008397003c39b41c9801e072a0e3c1d31886056a0e0c00f29b645620dcc8e10d7d047e00781e70de21bd42e3918b0a61032601d80391c8d02762b192d680232094273400f813a06e400885050a060724007935b03821c9c38f872d0972032402083bd237a1af49b28ca908c203f408f8788837300440a981c8813b28740e440118772003c0e083870a0a140c0e4935b195a0fd450e80c8801f0ee40088503096606e40e3921514da2e6cabf800e80231a4c0e081c90e4e00445b1871f0e5a027435f815303ca0a84a23853f0a86101468742a183821c9c5ec845f0c5229b41ea41e583921cb438f809d0d7e054c35e86930a0a140c9ad81c106ee1c9c0e38501086a4dc42248447060603e401286270a5246bc1f582a117b22ee45e0847d17622f1453681e505ea01645bb8b3f007a11ea150c5050a0607249ad81c106ee1c9c020941b1976320462c8c3319a629b40f282f500b22ea4150847b80fe1d7221ac1c10e4e00445b1850119ce2f242a191dd008211dc37187f523c902761dc81c103921c9c38f872d26ca10d406486c3013a14e40a984b9288e2a4221ad3650e4e140c28086b719ae1d7c5308a63086a297a1eacb77007a45821dcc7170e5a127c38f81c107720eec48c847b07aa4d943d786bf03820e1c9b289210e4e140c280858d16ca186422780f9153e14fc2a18d0e8f5f07041c383d526ca24849b3891f0e4e2ddc5ec847d007a18ac8b0869d17710f560e083870e4e140c3d78bc91302) (q (ReplayFast.packedGroup 6 0x38c46d253698a2e148cad45009a0124faa9b3ce851e060b347e753658a9e167437885dea6a307e436e534f8de61b4c9a5cc33081d4cbe90a9284a65b30648e752f18e8e1cb2945d3df0c6a2a160868109150a0ad2533ca790afa15e45334c1f8e8e1af22d4d2f1183e4a2a2d2c5a50b514c668429284a61b22ac701530b8f123852984c35706962972804d3091ff60eec804530987820f1c7f84dc58086371256ac57d0af62b5260fd2f1183e11cc84453018e8e35628b0d161140d1bfe3a386fe9d630da475846bb8bb21aea97ece2f03063aa297bd17f0a554bbe18f92dba6160aea96bc5ab110d4b4e264840ea5971a1c461468f8d1e47ea95fc5210a321622755d04b1d5611dc8414dc1807a37026e2c03b007e371295ec16f23594aee0308c2ea56b4ad497546418e561c9432085f6a56b54f49bd507188b241c254cc34f15311aee3a386baa0f726b44ea83371371417628d85dea09341ec82483bd20b94a362bd857d13c1256e4a2834312b54a2e82b847520a14a268a4847aa183164c5f349e7909e4304969497f92fe27cc1a189e69eef0b849034f498366066a719c3871c65047e2eb811e90af0b2c42b48b383a622ca03bc01900ed26564ca93ba931f3ddc4c74995868a26526fdc46f1bf52f2e2a08bca922b18d448a489588ee22525f5c7411e9105e60bc8beaa50304ec9f8527f8e9658d293cc0432515438631e90e0a4bf17342e19253803214c223dc1f108f549462b681caa48f1654b0551d988c6476254fc369153d48fe08794e4a473074c9fa48cb83d6232a461d3b31185233600c88cca10b191c0fc93a69f770b7c1708e889a5311946944d33a47234cc8424e679cce11dc7dd5239a092413c23a8e8e9cff39fc73c84571fe93d469618235274d2cee00c8f50958f2cec5408311158d34a62358d289cff114c2368e7ea447488c823d23906920d3c4ce488186064ecc4404c3d987a26727b7cf6f03ce0bfa746c45d1d1a411a91dc521003a444291cca5b06aa26f2911c9df15a60d1c53d521f95920d544dc52158c7e4d8c89f48dba766236a2dcd1170b7148361e18ff0a40704340e44a598b021d344778a58980b30145865201803203324dfc74d0d7926864df831113412ece9008bb314b60cec54e4bb397660d1c5275201937a2ecc4d751e98e76192c351436386c6292204dc09b2b4147963d38498a3c70cd45534f5191263d428eec90b02f9472e09186fca35b023c1234e8ba35a3a2c8e58b62a3a72664529834f14d1473e0858b2aa38f224c0e551bd877a40a2727ce4f0395451e4c79146a3732814977498f931e4eb45074badab1e07645c68bad222146ce3a48700a2c7458c50551a58d560b7c69646bb91c21aec37881caa3470c548b88a0ca33b2e34888518b868627ea8c1c871249145ce50d8a13094e288a8b8c313062e29e28b4c3352501459e36a86fca20b44146835163a71a28928b0ca15069e26124c7c349068e263a8acc6b705e13d163918f44a29f04b4093802ca29b01f434b514793d227cc1a7897e9687127c894870896632c9c5a1820f04122cc289cd449141a0c344fc4be78a7e523c2dd4b43964e2d0c1058be6a26f41646bd5131a62a56f288eceff204608646c148df8076237a88dd2bf03dd355610a82091aa94416471868311d544062f785f114aa240a87dc691096543ce0f8820108f72c9c23d437b86f64a32454c32b047222a2878c0190342068c02388e4a1df05d426a4ee19bc20944770499f84ae092c6ff412188ba048204ac1bb012a22024cbcf77132e0d344cf50e9867e265a870c323021a0aea4cac333069626520b9c32d02e6312419450dd8a9e19aa86cc6df272537f686c8dfd0496377a86cc25104ae3b7a857c54f215d42ee6c28759a0520864780457f8a721d642bf50af90e219aa856c0431ba942ae7d08e11049a3c0a6e0c0411b8142967b18ef7041a3fea848c211042e3b0a832c2091f2914be2978dd4950b0d9c0e4484b950a212a830c2592945359e6b38d4aa0b7012c3af4d678496359a820cc290d7934e612c82531a713de6656816f1ef13b9615e866e9bcb379412882571dc92ffe5ff8ddea017145c291866a9e973d2c46b4fb984963ee27d1c24b1f45400e26484f69383207c016810102b526ce7c189b313520d044e04fe98b56072a5fdcbfb1e693f7668b8d3d04b63622709c2571c253f4612d8f3295730c4c55c4fc1a90e3f027dfc21b042a3f046f182551dc53ebe799821b1a89133e0dd849d099e1132425ca79062e212a7d6d44d1f5a0954a484fad9baa093c6fb485da04a217477f4fab86420baa7c8c1d9118e470a4d9c333069a26ca7c1c34b06ae0cfc5504f7d80da23927bccf7915820d0454c46fd8e921bf27bcc34d06662a9a7bbc34506a20d4c4e04f718c7a0baa7b7cdf106053d966f891fe8aa3013c2a840d7836a070c06b815f02b6011c03c402188ee00827abc48d03953d462d78530836f06dc0e281569e9f023c1224f4d8a923c7a7a5c04b02b91aa63a086a89e931cec5904f478a86151ca0b8f429d6b21c43384d299a663ad2609cc1305a20efc69448c7825a231a738c72b0e3a1afa1dcc36703960ee47384f458b5e239a79dcffd1b120efc80546bb91c21aea798d06121013c7e2ce85de9e3b475435e8687040d3c262b885309df3153c97e85de9db3) (ReplayFast.packedGroup 6 0xd5c1a089b0a8a7138c58d541b806e010c69e4e13a836384aa27d19106520aac196802d037606f4036544d9ff635ec10c8ef6a8930a0c98a543b8c4634da436c86d041e0392a0fd59d29992cf62a08b3d03dd4fd66c582e51a554eb677482c51e294ea69d482db058a34ea9d4cd79058235329cacfc31dee0b3c7ff537d846a14c2981c2eb26060bc2906d3a9241a35ea2dcc53f0b720e429b4cabb062e2bba513c57b144d4cc62a9804ca5e316ac370529388f64672248c4911c3144767d3911ca4bf37c48c4c1f9224d42ae92f829a9b1b013c3af479ba6fa1e6a5d6c3cd1b1922b60ed88ac951304f464c94df040926362b1842691df07a47d18a55273d1cdeab9829a89731c8c3408b3a865f07a402580872552207c25c423d95123eb206bc1b5231103464c6836501a21b048ae8d3701ae05748a8909d03a604ac0af873726d24cc206bd0ab23de03440ae898d0d8234dc137915d22a208f414d93a301ad08f685591ef01a205744c686c11a6e09bc8ae8f1322a21d343c480d7a1420cbc9ff40d1931a0d9406885b10a92186c9ca92bf0b125824978954e81a342ac1b291512892057485591ef003226341b291512aea035c138827301a2074c094812b02be207c11e8239010e4994477829b0c124a4c9d684f513e2264484948ef8e9a160c2c088ef273e1afa068c98d02ba42ac06b92c101a1035e06b842f152a077206bd1ef0536035c9fa40d1a83e05741b2898d21560344aba88d123de00648a892cf01be10bc03a917d03b2182409e81371f7250ec15b89f1175a511e5038347130950ee6ad88d102ba0af4463807b0472344ca06541f86ca05744c690ab275a03468f7804b283e10bc03a81d901a22a54a23541fa3de0a6c06b90db27eb185413e53ada83e196a855d57313193ee62b18ed29a2749549d686971eea08246894bada4aa4eb47ba82c129b92a56738854b278126360ae8fb90aa23ee4a26898d027645f43d8498daafe3ebc8b9915106ca55fca2691ef289609d47d790a9152a3ee4137943b289e10bc5d68523294e047c8b790ab27ea2632a27d44d0f623ee2a1dc4091f7355fc7d7944d23de512c1378fb9287645ca7dcd57f1f5e45cca26944f027645f414d91ef289607e484e957f1f5e09bc7df8fb919322ba46d2889d049e358255fd171157e0c54529544faafe3ebc8b9915106ca55fca2691ef289609d47d790a9152a09bca29944e952b334c54a545381e63efaa27d44d23de512c137957f1f7e42a47d792b7040a15b49308a95952a40245744a9595122b1c2538a9515a1513600c957f06ca45440ed90f502be22b4a2590e521523b149988285289a0dd4a53544d9f5e2d0c7df8f4b01124354218544baafe34daa1ed43d1a2d51262b28bad259d468e8b891a313d1511e28293eaa87f08246a8423d847a09f2a1ece11043237524fcc315061227e2a1dc4031f7d50de2ff90d501b652e2a1acf03240e3feaa18ceff240e3fda996d32d0391502606c91f888df502473c846f1ffd509e396853091a32344a13523b9be20c1288ed35f0762313c2b58304848317fc1204fb9885e4adc21483b49f5f44746d8cfaf042e36c26aacd5504b23ee26aacd551e69090606d827c847f09bc87291ef0832090491d823e9f7f3efc7d653f58d3a1a7c9fa50e584de4392a11cdf106013dd610783c307923dd20eed3eb0e9e077488495e10529507e6ad941f04ba34441078dcea7734ee48bb541f8412085412d8d129d9708541078ecaa837094c12c8ed4a82f14e429f902ea82b152c35686b30cca3c7aa04c46b08da3a227d1c5a70b560f52709cfa31e09196e32d8e131e094b1e0798b02a15742ac96382191baa500e1288ed4a803042415d53fb84de3eb29fcd52f0e8e1994b0053eb85364fac8f753f59e8208546de53eb81d609f2634c7d30d3231a232dc2592aa9195632d850b0ca936c610a8db0a7c757d414d53e1882e424a76fc08704e64f226aac2531dbd23466aa88d0a7ab396c1058d2aa79b362c9e3d45b1e0d3efe7df88b4a73f1acc356939ea78b138c4b853bd8c621bcc4c853bb8d924ed687390a9092a125c2b69330a7671a149aa53ada26e4ea61e483bb1af94e7e1fa887113210d961b2836b23dd4e56598854b0d661ab49e08589039615949b28d5aa7274dd40ff931504020514a6f53878e9e4e1a6a2cd850dce3622468c8d11a894e3e69e82591b114e36086832ca70f1d3414d537d85a60b5c79b537182120ae2967c62305354b1e69e82571a2d4a56562837f1379487e527833714f50be617c921f14ad423694a8ac106aa26d274fc0fb01fa3f7a516c687258d22be8468a2d08d222ba516d08d2c6628b2747ce8f1d3e11647544d299a5234ca71dc2571c753f467e89080a58f22ac9be505d8a52417255ecabf0af22af2825d04b169e3cca83dd2cf20f64b1c564529586920d1c4e54bffa6e20eda19eca9d067a2b4a534d295295e29a25fdcbfb04ba2ffa967d2cf20f54e16a1b943088ab11542378e4c9e1322ac13e82311be23c229c1c5dd0ba20a6a9bfca83159a2b2c0b48a9c9bcb521c6f2537da6a20fd235dc5c90d753c3678a8f0d08aa3c2a447c109111d4dc68a4847e9e9306ec7a4536f9226099a901c17509b5469e16f8c549d1b145c8d34e8b805a042608492029c6317c42b84b639d162d8c23a8e8c9b4b)))) (q (q (ReplayFast.packedGroup 6 0x13fc57c4a1da3f63a8c94b48f191ee238450e45c98dea1bc42e4854f1eca37c431a88f0a8d3114c726473b8e3652fa377c73b0ddd4f860fe88c29c43402c9648e20a4a30804a38914924a105960b2831ca793343c7b2427984f2358a81fc8e1137d364681f8d90a6a306d40e18bb102b542eeacd82f0a133482c79ed0bb154e36dc10b8d46994b186c65242d7a1320b5c1698f3ca5df34a4984909306ce1c7a93dc2151a61137e5378a7b09be29d27d8c07d00fe3ec2750c2d328d119e69f08fba855b19e475041d583d20ab203bc07703a934a693d8fba940b127c69448af893e22ba42bc08f25dd17962fe93508a2b096c28a44d184a6215a1a9c3531409024604884d081e307ac078413f8c6a04fa1cdc5e50735339e0f38ce692371d1c48d4f458e563d12267c723099d22a6454832c9d431a1c75042ad855a4f22220c45b0881343e0f58d0e96ff012c5bf4b3f8a962cfa476c54f11d94216842935ea1b305ec86c510580324412905d4eb13a13b861378d3689c7289450f84e3131502562ed85cb05523b8404a44bb8c1a1b4c90584ba9bb7376c4ee53099f76479c8494095812a48ea749d4391d26084472f4ee183fa23ca4cfc99f1dc1457e0c481871b85451e20281a2954301f4958915f045126a647281a086730d444ca83391351265e8a39309132d0d4e1a2833906a62a829c6c2b7271a0ad2984d309228d536ea6d8351068e282aa6dc98b068a26f2a69c10529a5536684b8ffea9a7479ca3082b2a8a7333c14d540384ae500aa28c46b28a14dfe19081ca821b0adc15a810d22dd43a64ca8a4921d227a28a5c41723ce04ec5514fbb9bc20b4c16b82d51cad37867dd8f0705c6391a397c71b0e5d167e2cf832c95932b248a54d1d9c6a378410c8d1c92c7034c14c4951862e0c444a8495d82120aca49fc963127e257419a8946a65b4dfc562451d80be1472972d0a921aa53628f1c68922b51cc63988426844b478c1128f150a6e3c42955c487090a4cb2571c36705652b86570857915c536764c0819a9adf0ef46b74d8f9b3a36a41de8d8e91cf239c93052398de21bd446e4ddba8a62c8a6e8c01929a648e2329c88b0ca5213e8678ddb109e37428b6c1a122da46b2560c0370082349205bc17b09ed02a605480b700592a6e5258a53066a266254cc6c921ce4b9245cca5715360cec4dc46a5837a06d40cd44ed8aee22e21b1c6a515822a6418c83430d49026e1b192ab09da026aa6cd31503fe51c40318426a4d729a493591d286c713b41b192aa8c0318040e5491d81aa2472a6bc331135553360848a6ca97f1c742b848338e3620ca58ac4a709422c52a0ec299297e10c2478c47b11e14abe95781ee9f0f5074229846b1f0e082c7974d3b9de63afc1098d3a9eaf06540c781c88c0311ec3004653a32e13147ab90508a8b151432981eea9672acc568833513b952c685482031d61518631e927ca51307241919370a3c708942a2853b20ad41e613294b0a0874a248884f0f9e1e53348215073a2963c3c10c8d90a0e30fc439950519116461281fd079207d0e0e1c08382a087536478a503fa086116c82b4ac1a3c62b02787cf3d29ae3c3a6c8d08920a2117c8394ac9a8c2364422d8d9a956b52fc14c4aada9662b241988aac87030e0455a8471207d2ad61c09071209d18ee13e8298869318ec19ec33d06920cc455a485590aa501245cc8b90d5153460e994d0a43f1c6ca6d5075958a27441a78b0e8c77487c52d4329a6b24fdc1944383aba20e0c829845320e90ca619483270c764d8a4b7c95912a625c40b4896ea1fb15e487e54fd82e21352a75c9df09be2762486c3f11219539678a8d9b04163dfaa6dc7230e56393aa69c1a102da22faa68c1a322da105a602cc0515d151d60879474a99b11c422c8f2e90ab215430354c5a7ee315c89f504d801a413276dd2b1014601fc76d472f8e461cac3978e4e950b2a1415b54c187e252fe12090a921a940fe22d903e97732ee4961547388fe14c28e4cd110436378a81ec1f72079419e1528e2b0e460ca281ec13b1166461a736ce6d0b753a8e28b85210a46105c7b24aa7842a086c79c433f867e0d5c55343b188520ec2749d47323923a8c22f8e929b4f369c833903d078a415aa5ec9d1013225aa39ac08f18210c862d583210e6a29b2a51c2110436355a712c5931679388647484da9c2f528c4924dc79b8e389470b8e20934f12cc06849a193420c5c18689a6a2c7458ca5e8ad306ae26f2a5ec34d0696277aa5dd1ef0c2e09f27becf7d034152e60458d14a95f52bc09594a29be337c489354af8256249294cd2990b79528e05b80a92943207c8c34b5b81162d6a8c6c017231927e64fc8a7906222792547c31506122a3aa4dc0b90156207aa48c14b24b3228492c5247a48e34f233fccad22c1009e01384f30cfd2cbe2428b2e9efb426c7be5465a41a360ca328ff6a91f358444e824f0d5517be2f786c49c5b45fca1c45ef803217bc2f88e2ca90f067c203819aa8db4dcc81986eb20554bc619092f089731a0c25c4d67930a0d0c4fe4d399a72359a9f6c14527d93dc67b89302a8d7165459e546985c23ffaa32c3bf20094fb606c93eca3a742348e94e099c1639e47048e88a5534aa47f48b7a804f3fec0138d7aa8c716545af4e6da22e0e3a04ac1c301290b2e16582e31cd92ade19f8ab69363) (ReplayFast.packedGroup 6 0x3cc05b48f18dee1bcc0df41619e8e0582469c1e700d600b2399c5531711167e51284e513150d964cc89eb0696294a0f9c0190b3d05a62708168816f07cc05b80eb085e0d9405b81f311e2168caa783f1080a12ec20092b903d203ac0ec8157281604f435b891f0e662d8c02888d323de08e417889fe91e307cc05b80eb085e23c41b2c9fd0d621ae4ab9836523de4afc68a8273011e30440e549fd885e1632478c1f3016e0764a0586b70d621ae40ec940b2ae623c24c2d3d1278123c60ec81b721a607a446f83ff00a2234c8f7827304724dfc1768fbb21d1237e38182f1131d1cce142927f242107ce05b80eb06ca1ccc46f8d15011e07cc69b47338e6602dcab9842f052634da46fc0b703b2434c8728d368feb3fe443c8e828e670d9405b80eb03b2502c68a916b1dc20d9468a808f029647bc548824302f60dd428c852909ee19ac207814b1a2a013c548831f05d61d7a11ec1f1164e434c8cf87f4816f10bc11e80b7075f1adc2c640b7847a0d9407581d9085e02dc0ee8c4106ea47bc2178c41080a076400c83750de21bd42a7940b0966052c9c081011a2a163c8e08647281a237c25990a909060ebc12088a52b4d07762a783650d6a1abc9b28f1f0b3a0064ab988f123dd02de11e836501d6077468a851527023efc06f8733193a28444c28a1509ca0d0c79e80b713f932766b080271a322274355807d0b2a337c10b8697042a0b0464e8d77143f0c64665473381be3efc3718a130a6a351a28ac42b1f4e34da0eec42f047a07648698157281603ac1b281dd0a2a07647df8157233e434c3998d372b1e3b14ab38269050a0af4a6e916083bb04f48548c4f0842077228ac1d902ae04f409b9311233e434c06f83ff07da10ac26a8c4f0e663efc69b958f1d8a559c14282bd2132287c28a9160943f4a1c50f473383b2502c8cf90d30cca4a2c8fb8bb3050a133e7628d36847b0d9407587331a2a10bc7c7823d2582163447d8549099e55cc8d885c10856267e04892d324a9133e217858d06ca51748d885c10daa4ffa11ecf8f047a55b420080df099e284c04fc2251a322274ac186ab00fa337c957809e899f3e3c11e84cf2ada1014399840106ca03ac68a9587133e21fc0bd833e899f08f426787470d7a101441944cf847a10047c781d90856133a46fc0272b0e44e2267c4b303ce3e9c2eb85c70e5e50941ba832923de4c64a068bb905d6566a11ec42b1f1e3e9c06f823d229a3efc509423d9f1e3e9c6ac873306ca03ac0ec80df009e1d7c85f82bd0a3608f42588cd71f7e461446f423d86ca076439980eb009e1d7c6ac84b3047a191c1528de52aa908f6399804f217e146c1b280eb1a2a076408084b3099e145c3af82bd1ab23e3c21780df04020a1413b8753047a4aac46fc8df142535667c7836501d61ccc2158d151f4e3e440f380df229a15546ac84b31f6e191c68e82a5199e50326acc7471206335c6ac86fb07de16ba7dbcccf047a284a7c8c3ff0e0508f67db823c9f1f0d9407587331a2a052c2178f8f245e34dc2c692bf0f0e12c4aa78f9104824cbeab991ee9f2310bc2c681d92a8e033c92a88751f2255cc4c7525589ee55aa917c733258234da7d8d35f2aea12ca7c7cccf085e4fac3928df9120650ac67b49f586260c244fa4df98b1a34da6f7d4a31b6e083c7c7473385e207640ab8def1bf21e1c20083f10e6537e60ec940b02ae10bc4818df90e9e1d1c9f594a72b1d37e60ec940b19ae240c0ab813921a60d94075930b04fa49526f7c1d9281610bcab98dee8f4b1e9410582151bd537be0ab813921a656a43928cd729aa4faa4c3c517130d351e3558cdf245d2f8e36f8dee916b1b4c82f47659f8222d46fc8be3006e1d921d7c01d075e0fc40be888509a53476997864691bf0ffc1f684d309c6145668e85151f62237c78d83c51a8d37be94883ef09b51cce02887328213023c084831f1bdd45ae8b5817b08564deaad8c109063e29b23b2c3c500aa01cc3b287d9254e11e425951ddab3e4772ad4ccf7131d569e2598d2f2b471cbc24e54dd9a321aac44e88591ac1511e89393e98e3644224dad3e91369355e18f895c9357511c1a2835113690cfe6ab833f13960d044d5525583b210bc8f78375294e3dd61008d369aaf359c50a4d5391a249549068f75041253746a98d511aae0b04a715493a9262bbaad0c2091ef5289e2be8a26ab37009cac389f8a29b1aac44e8d191ac2560c8a655878d5622741268d18ab07009c35582db1b4d55b6035856f08560ed24c1c9fb0676260aab5c42f0856103c95f95b6aad334fc1e68f10a7b31b2413e824127b148be6b08d19245e2272aafc7230e324d9219cc33921d1555e8148e85030a3842834d55729153ede7e088b5078a2f8a56ad0291b0a0f1480346518a6e194228ace351e72421c28a9068957b2b5455e4ab7a9262adc58f44d19f6e420c2688fe6aab309746f146518d32194242bc1c90212215a6edd4931bb5555e79c82091f1d10e643f8ddb094a2c5c21c8b12956f15ec57741138386044c48e49e3972247ba4d8c9b1156e278aaaac98b144a0d0c500414199320502624c5390715265e2418b62931f263c4cb4ae395c63122aa4c3651e3d55164498294a8e71674a3944519e5611446a1552b81060372a93c09913c5549622e8ff4a9d7193459154bf9ffe0b3c7e14af989fa)) (q (ReplayFast.packedGroup 6 0x3fe480c84532041172622c93248aa3301458a8ae88a3f07a440f84d08a2b04a409281e9005a2394a5c44d1848a090c0698aa2899f1adc59f4487970a2ee21cdc4f5034501e600b801f00f10dbe02d80dc86730f2419c4113837a044a19cc3bb1b450bfe373865525c6435a149c4d121010a2e3ff843e83bb179c89a41d99b924bf20e2c6e715c903ae19d834713f503364ca8339130643a2059c4871c31027e241842680f71c7c97881ca80ef462c507406981ee2cc403440758d6e05da034c07b016603dc21780690b1a182403d81d92ae603ac04f93a300ee05740af807522524b0484f92a129aa386427a8991261223441b787ad241a299204fc0eb085e01a403d892502520494960814b1a2a0bfc0b68171121e16242a4956a80d303dc079809f00f601a41ff81d900ea374204fc1c500f604ac034936b0a3604a4092851f019a452c1ff93810aa234540b890930e061802034c07b038a04ac0ec809f03ba0a2c03a815f22520edc034839b130d0a2e03d81c5025204940ee80eb1a2a05b44698d3683bb01ec0ec828b013e01ec0e28125025204ac0ec842f02960bfc0758d15154600647be84cf0526533c0ee91ef04ee10ac2078091110d0a4e00c866f2bea47bc149903d2b36429c53244cf80f60494095814b15464de468a817102da04a40ec82ff0502133c8e686b524564942267c0190cde261c10088810b9248c204fc09f00f60764145d09d22a2034414084ce850b129c53c409f8a2a01ec0e2812903b204ac092842b01d6006404f814b1546241425882ff085e037c7be86ff2bea0a2c1428a91040234a4a53876513e11bfe4258027156e2b7c7fd903108e240a204fc07b038a04a4092814b05fe076425980eb1a2a2a8c0b8891f013e1a3e3648d36813f335c37f807b299e0064094812b03b23df404f91ef207a34a426f907313fd027e66b86ff00f6533c092812b03b2037c12482810d1e1a1caae916d013e49aa347cd290c03137c79e42ffa4023d5a0e2c92500f504c673f9550812b0bfc34791fe80f703dc03d81c5012a45f203dc0f7012a01ec06840a78d8256bc339407b83b202540af81372252454403a842f02623ee4300889b014e01ea1b7c8d12b3a0dbc7c38215287d01ee04a815d025a10bc03a81d902be163409d94d5258218243c3807b04c241c203dc09503b2057c145815d025a235c03d82bd01be23446ad877f0cca0b9c9918d1306c51dfe09d960923224c0a3abc9910de60f52300c09503b2057406b905b05161d7c140801502be04dc21781310c1204ec15b9151258210ac30082610bba0c9c04d4601930a163495f86090c0258249e982668c0326449a783d48263025403a81d902be04ec1408130873756bcab3436fa8a23c32191c47f076d0c1e1e483c71a9106de54d89b5068e535a0bbd5812491033e56482151e1d032e5ed9040816f085c10a8d96812b03ac07980b705020764217842b01960254067836912424734aba8687177a05dc95f86b911f647e43008549003a267c191877e82ef03ac0ec80cf01ee03cc215911d012a55d48e690d30276032c05b82810516092406f8177036e0a9449a8362836f0da489e94412222148c9448e9923a505de25891cd08960e6c15e9575239a04ec18390d306d244f4a2091110a463a8c9448a9f110e027a067c1b7029602542588693019602dc140828b01ee10ac07581d9085e0dbc30487872a8e1adc35c9177019e1d5c4639303260a05dc68a47578492127c8f38b310ebe00bc3ab909323a62a6c2ee93348eaf1d5c84988308f5b1eb4189830915011d5e920900d0eae18ac16790470a891d5e7a9820b1ad50dbe0db80950962032c05b8281051603dc079824901be0dbc15e8d370d9207fc10080530a4646141cd875715760c345434757a89a50d490385390eae34f21cdc0270d56346410a82171b5a365ca718c551e7a1e441f7877118e6363a0dbc095019602dc14080f701d607648cf81b71d8a0e6c8ac8d36873702dc140919f03b206dc762842b0962470c627813705160924217849f1a6e182435b8e19150a0e6c43a890924f64e12484cab914bd21d66098831826a1e961868a44873744dc716839b1bc229921cdd24118262d3a04ac0cb016e03dc079842b01d6076400c84b3281604f41cd83690c8e44745298bbd1a3a4a1443a817b025a51d426380f1081e098404a439b885e076407b80b705020a2ca05839b057a517c217858d019602dc07b842b049234dc55b8fa7004e50d21cdc58d06df44f4098c1ff1a6d032e07580f3016e0a0407b81d9080220c406590d3239a2ef49b58c590a32351a065c83109620ffc20080b705020a2c07b80f3085603ac24f81d9085e35642b9860925821adc8bb91c302620bc45428f1f0f4a04d4186836f147e290c5158a47147a032c1cd47a586260c2453f93a90626083c10a87a51d9624240c28e409e3f356c6f093730e0629ea6acc0f7016e0a040ec8d3716623b14100919f0a2e4daa418c401016e0a0407b80f301d60764259940b26d614644188647177a31646a3483183b2502c9b58517085e16347ba408f811e06fc2d58830939330cc9d549c7a51a27242bc89c69a8f46b413346a78aee1a9a64ec44b05d93046a1c8b899cbe08249c24b119cc23e142308f7a95c32c4457040b781ee02da529d55b0c8d27f61a389ee816f) (q (ReplayFast.packedGroup 6 0x3ae489d906f08223a7499c87f70f263eec62a4e7f878e13e410687cd1cc643447d3958908224ce474e4e778412395a739c2c1098139be3238d0f26bd397e0d1898a9c5b153c035856f076e12241da92e703ce1ad42ce85310c6248842ff93149c0b070c1818d1a9beb1b2412094b727b11e9e3d395a29bc3086c10a94a48603367c3648300984f0a1c0ff46418c82109a4c6cea5131a16124cfc02d001e1e9c613899e9ba33744a6c902c9ba3374480c845f1ff1374684b845b1fe9089e18d82269b3b441cb064d638e9a1afa6add23128220fd2572d59515c916fe07985be978b01a414c4b498d6e1bfa52ec0690b7f2d2431185be94a3097c90e827f048d291e5248b6f2bae1c745234a49a9760a6a307d53d01360e9627881a286a700f41d2434d8a9e183c91c40d58a92529c06a858481eb473c22680f500f105060a0844a852f074c14b433386a60d3452e89f3066629421a6c6e323720d041a68a489137226cad54b3582de0d9c3d7804523c10a5e0ad82972c61249e10482171621235e44d82d9058239bc2298e72852f0064a4d427984be09c48f7419f89ea067a046c08d124d0666895807f256502360948125011a05bc1b381d3033208e413c875d0106426a13cc279011a04ac84e8d6284f3074c1b3816f011a049409482390332021c0458233166a034211cc0190a06235a0ccc12902560494046816f06ce074c00c9573178a09e46b18dd1065620fc85082b723c61b047388199052e247438b8fb90272356c2134199833204a4095812502de0d9c0e9801901a608e46ce88d6852f04ac6b1812903a601a400c8de10e2e207c11982969bc301a406b808b06dd37461b3872522ba582436c87569ac705bca698326978b04a4092808d02de0d9c0e98069003255d484e8bbd171a034c48e8d6323fa457493e42798e9a09e4195842da1422f1213cc42d22b9035635c86b11e99023613c842902de0d9c0e980690032023406a80db0482345438b822d29362d4c14d40d584f210a40b7836703a601a400c80d51a2a1c5ca4d8b530531035613c801901aa036445f8bc104f2036400c80d5117e05bc1b381d314864782046c279011a05bc0e9801925ca47345de82af123a04a405c91e084f305bc1b381d300d210c43a6892702a6049409581291a2a50ec5c6889704f248d46e44927924e101cb164dc9aace47520ced091214902360b7836703a601a400c83f307de06740a9812502523454069891d011a03742188063287523be3118fa311de108413994829b8b362c1678d6a9b47083412c8da29b8305d42264da384ae37d26cdc257058e481a6c7c03b049a4bca6bcc595224a2daa6adc1eb25da024c7454d59a6f23eea6a3c6932afd34c688280190cca472a406d15d1e264c2a081c25f02050f7689687910ee21e2c868803b0b2601fc1ee91f5014612d440648918a82093401d82d30eda1e340f7410384de040c11f90e511224ec4ab88e992499125690f8494970b06d40e1815a8cab1bac32a4b3f8b1a46eca1d46d781ee527a260cef509823d841048fd283cb158c08392a50906112428d86d72a8e10840f244c1967e2e146a38fed09820a0c8d791cd0b192cfe59f8d7889833f4c5c2826f1f3209a459f8d7900be13047f78d31221d13066a38fed235e03dc2b2861b238a0a6c43184c0980b05446024d479dea085c7e94d319dea01140238e051cee0b6442c4b85970a3fb477a82191af2079c8fd8517252e14847b24d1380d232de8f78c4f915a0a52609c069024a4632602c06929212e162b28201239a55fa59fcef5042a3f4a598c5650c3650a23cec56321691db603e879d0eda445499b80a306864bea58acb151b7a366c1e38db4962b2c541e483cb21052c5682b83cd209d2ba62a586b713da54ca0d2c1cb110e49340d24ae5a49a19c40d2863323c90b2e16593d71d112ae69af931512ad2a7ea1d8298950302f45404a9b9cfa3f1c1668efa952322ac9ed4a8187364e04a4e4a7f8c6a0b9c8a54309817a0c2231dc25f0c751e9638d960086130c242a5949c8613188c2c685dd2ae601a43118b490612099c1cd8019053208c4137827104e608bc47083f50ac652744f6909f00da22fa184c62301ee2d241cd804701ee0c243818195031e1eba184c623073603dc3a3910304ce29fc00c866525361adc32e8fa32bea14c40a482990abe159463e927513da1e94540831306122a0a540c601158a0cc455547a5abea1e943008a6e8f4b1e9452d48dd8dee1bcc33288dc94ff153405e936b073527b637b86f310e2509a4f5c7430d45252669893850416397a45dd1a313da29e44a489e913d622ea52fd3d921a9291e5c882949487011407787ae8ecb1d941c94a3f81660722515d4770725283e48e8d148df7335c37d49ffa23a4a124fdd2b1245a4bea4f5c94900e227aa4daca7106ae266a4cfc49b092e1c6c39184d916552656034861f0a2e03441f884311306076c14a90d525aa527c09e8985808e056a4c1c0690f6124eea45948d20d124d6acb869f0d3a3d02490c61f121f01a414a4909a2fe0e0a469c2410861231e0a488b29137226c236946891373c2c22b8e488c1f1d242a586f10b86183c65b942690eb20fc948926e906301a414d44418ab611023c3c59504551dfe7fc92071e01031e01e80c724311d966e28dc08dff152c49d4601a146) (ReplayFast.packedGroup 6 0x3a208fca5d023d246e52e891a801f2974007447f94ba11fa49bca5d126d23fe52e88fe87bf29741ef488794ba221a2ceca5d0b392cae52e8b2a8b8329742e04a6d94ba29b24c0ca5d1301247e52e891e9233297448c48a194ba2282445ca5d111521c652e88708f5f29743d7475f94ba1d7a41cca5d10711d7652e875c8e5b2974396472794ba1c9a38fca5d0e3d042e52e810a8a072974281450194ba140223eca5d08f90fd652e83f49113297444443d594ba0f52080ca5d0201072e52e81ca839329740e44e1b8de619ba52cc27728f9284652e8e1a92cb25945088099138528fe5e78e6c91b3297451f45a787c243521bfca5d0e921b4c39642ab80c21f2a121cb652a65075617390b2805f097c034808711b24d1c01740b9a4164a1c1bf8b04805f236401790bb017223640178c7516f6402c2a58069010e49c403492b705d20a941028d36817323640178c7516f6021c05c851f05560ba2017ca5d010e07a4333802f03a6526c046812b03aa056c96b8244805f00bc034808724b649c40ae86b50d5e297412185a71fd1090e52e86670cbe021c0f4824311564dfc17448d980d2021c33795672ae20a9c5bd808d24b64adc938815d0d6a0814a1d91750535213e2398fec8d7f070c9f9458394ba2d6c123410d821a47021b4c01521950a9e15386870b06307c33191cd0c6a0064aba95af09621b241b4932e854f0a9c017957306651696ab988308b0755cc84b42ad808e42ca153c02f2ae602344c741bfa63a335a017d57314ba06fc34388310e9a4e8409d957500d2006417886650cce224c3c4802f26aa057430d8a59223e017c28e87cb0b4a1b6c9d5402faaea00bc0fc91ee805f29748e684b10d0e20c4aba81bf05e21adc3a680192742199c44987890cca180c71582ad1a1e16442d285ab1e1a0a9c851802f0d920af4034817f250202e48fd851d1bca09a450985350b064d4c2dd8b3d109e20f22c1c53515424d742dd8b3d10861dc476d42a782760064851928100be32820dfca5d0d0e20c43a691cd054e38ac9d095750032332c096812b0d7a1afc8ea88970b0623649608c051a2a224c23e85a50b3a06fc47493aaa14726cc85150b1825658c2851c98b00ef45a403b509d8ada4f82507ca5d024a04a40c78a0ea13329740a78502a12f01a496750958cc219a42984ca194ba074c650401b8276006a848c017055e2202058ca5d090602c283fc0490dad41ce52e806902aa1eba398d2eb0e61395e1f084268f7711ac236843a8f6f061472b435b84ba4312115c31b058e1504376859506b61edc3dd90cf0f1e08ac00181ee8f730b7c01f87b8a0e309841cf5069a9a242ca82bc2671f8d413e29f838ea083093c5b54fef94ba460a7f6c47108753f4e20382669f8f03dc39b858c9f6f1adc0684eb99d720a524d5c27723f10d964d583649c7f38fc12b825d1e8538fe6f382591c7d3e9616982bf05aa391249ac9352b4a3bfa7d1c5ff05313e6631a807905753e4637491f49f1f18cc95241c1837a05c40e04ed78de61bdc23d4eb38aca4ee2734c52f231e50f2652c54f194a224c4434e5589064c42721c4f9071e14e478145eb8bd6396a6e5cdcb04b2092c7344dcb9caa094c7214db59dae508241acdb51b960624759436186c219ec41a4db5830e060c71b465984ba19626d9cdb50dd236ca17fc53d05fd3e1e207842926f53df6034949f247e1eba6fdcd331bf62814239907e8cb31ba429e86588f53433c3d48f7c9f0b0c6c05a4f7d8c564c4a7bdc07908993dd612c8e529daf09641298ed69a97344412e8d4a84db179c13648cf8e82233a7b0c523274208127a6c0491cd53d1e29888850b3a1c025bfc837212916fe2df8b7e980b16fc6024a9183d22a4278fc53f2255297e06d8a5e9e23076ca234ea38256452a25dc5dd09751ca63948ea286431c64190449183661242197c069065d14162df8504854316fc1504f0d80c6531a753c5a31d4d2c9e00c81f1164e1d248e34b77809602fc0c985bf16ed223e00c944e86d70dac4474f098a964e7a516c0191e110da61b48a2c827f152c09f4e6d83ce52c2597cb2f1db10d9e29f8e6c82e70d9c0b94eb58aa63ad2785c6f1269d246e369891a897713bc25d4ea38c7a4a22747c5bf24b1149e2938ea286431c94190449183861242553c8af1d1d1d6655387589deb14c41f38b3a9dc7447464c49a98032074c4d44ecba8ea103a75dc04f21612bce3a0873d15e5383e8af8e0f03063a0a75cd45d23dd09466f182511dc5175e2eb88851c9d3abeadf90be8b3f167c50d4ea784c2476a752c25f23b53a76ad08f109d37093c7d24e999cee4ce274bc4b302b53a268a782f08b5f457478985ae948b29e41888a449caf00e41c787d70f0a031c08dc00d023534d620d910a88773a2421d8d35042a395a73fc4b10d9112de25b89ba9cef14ec868883d0af644aa6e6c045293d10ee21d8eb91b9a395a735c05f221d398e024910e9b9b085c744443b88762f6c74b443b8c4603dc2c6843b1cc6561221dc6230b1a182407b80791d5e10ec07b8ba9293e395c75d80451cfe373221dc3871d3623241dd917f1d4e520421d4e6384d2188c2c6860901ee01e41c384b11d1245fca9b843121aa0fc41f983ef1d7637345b18cdb0f9a433c65f8e6b04de39dc7314e8b87de435273fceaf01ee096ca888e971cfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e02040cc370102321a34ec21917d917464459051232e121426281ca873f10041cf80ef0d3a10245c594f70fee1e4c1518bec8a6f325c1e28b4a876323ec60b439f873e1a7440e80ef0a8614dc672951708be11c42028b7119b22d846578483076217442d284b296c30efc375c15316c114de1cf869d0a6e207420480ef16ea1bac2388ba68dd71bac5d3c40517391bae27f84fb09fa1bac3e687d30fb243443ff882507b20f5ca8384e7001214345ca86e307520ec45c746eb8a8613fc27d839300060f643f986198dd620945d3439f8d3a100440e840901de26542028c3f0a8633a46728b99173a1f3c5cf8619073e31269928b788f9f13f434c83c709521f3c6244ce988d633a261fc4fb1716323c649846729ee1fcc412818909d10bce17983a28d3b14dc20083f1103a10240778b93190e2f0c34e840519891a7614884710f9a1f6461f8ca318fe2d540a9869c987f33d423882910f9a1ffca838cbd0dc600f41d8899519822e04664861929310ec695284830a460ec482e453788020fc420480ef09f637ac29b8c8708ee34325c0c4fd187d14de0778401081220741f88b810a6e37ac6848df3170214dc6f58d091b2539d627d94f29bd713ec5c58477080a43b45ce87d3104a061c2744b819cea37ac5c58b93173e152430c840521da2e741cfc7cd0fa643444128081174e2e04371839e9bd739d427d8deb190e343620290ed198a34343e94e7588ee37ce23a8405192537ae6c9854319c9364e27d840529ee546c6494d0d830a5462684c47719c9340627d8b552a3a2d8267ac4fb052211c4a3c4ce5a9ee441c679469d89fa150c01e83930f9a1f4c868881329ee318c6608ca30d3a0eec2544cd1877a0a24634d10d25b130fe1e38c6905112076204881d01dd30c63c98828903b0984124840507e21004618881d17162e1c5ce82d328b1207601d8cd11972331440e8c3e99a330dc643881d9bd6207265cc4712a2930c65bc8bed17c230042a1807d1861327e64f8b330436301a64fc217042a2d9a618c471181f06241a94ba789f6139a5b8c47108ee2f32077cc0f01de34346188b710802327c1f88cd108122e9ca7b90d10f9a25b468486190fde1f6c63f8cb9080a34046c993430b920f244278ce503ca33d2618c0ef1a1a51fc64f8c31181e37cc6688405081234045d394f721a21f349a185c908ca213c672951f19e937ce07783f11a1930c66078cb901de3434a3f8c9f09fe13f420483f1174e3344a7b8d930fde0ef43ed8d090a92186447d936d186137ae87b80809b27151ca8b40ef81de303a67fc03d209d31fe27f84fd00aa0efc1d140ef81de085463f40ef96e203dc5b880ef174e00ec12d854109fe364c6848bdb193e33fc1f78cd1267242f43fb87730f264b441aa8c5499ff2f6c64f80ef174e096c2d884fd1a02103c8378cb91bd633d42328cff077620426f5c15318fe10ec16c8cc29b2737ac64f820d1b2537ae0778ba704b6150427f8deb1a020fbc6688e992a2d37ae0778ba704b61c5427d81a9035a1c34376818909d620a441287730fa6210405084f91b9f46542de4d938a3a30c2077c0ef07e63342077c04501de13fc27d84fd0b260f5c3f787db293e1f2c65c805300be0ea42ae8c308e531c8c394830293db4e445b280192a66152c924942f13d9358e1dd83c704123e025d6d2631e292ab6981809a82ef05dc3374a7182a62cfa526caad14ae293419b8a708337097c95e819a943300fc50c4a8f8032034c1178bac88af2a3c16542cd8876130422b82cd1e5d064602281910f5d2f9612c824b26b9235e098889b11ae0b045f28e7486730ce46c94bad903e072219ccbad078e0ce25d6cbad07860f046cb4bad975a40e2531c6090d02358a318c6ad1322152c35986312a5a072a2e9c6652a5e4fe4b0485d30d0650a2530c0451e95261609e81d3194226148944a4b866a2932325c64b206105de0bb87491fdd0d3600c834c947b48c42b88f4693333da46f58e5b1ece04847b6416994c226645318a4b02d228f2297cdcf0a5d0676852819d1d39378e6f18209042e3e4a6e7cdcf0412085c6f94ecf810602146544de39e7e08447674dcf9bc608446e74a5d808a064483941c194ba07022ebca5d0bad3df652e8f7c9e8f29747a34ca594ba329288fca5d280123be52e88ee81eb297407a499f94ba267a11cca5d0471035652e80d49ab729746ad434d94ba0d3262eca5d18b9079652e81e496b729745ad41a594ba06924f6ca5d13d9290e52e8a4295d3297457448dd94ba237224aca5d0929203652e880c899f2974267432394ba0c8a28aca5d0a29442e52e95b09aaf29746ab410994ba04226c6ca5d1b1902ce52e80b2a0b7297482d407b94ba01ea3abca5d0ead257652e895ca20b2974a3950cb94ba4672857ca5d215d215e52e8856a18b2974928505194ba4142329ca5d0ca53d5e52e8f56a16b2974a664b2f94ba2cba35dca5d0d75065e52e819686432974190509794ba5052248ca5d09213ad652e8eb49fdb29749494bff94ba2ffa784ca5d1e113b6652e8ed89fd329749b84fb994ba3ee276dca5d2abd386652e8e189da729749854e4f94ba393a4e0ca5d13813b1652e8ed29a2b297468a4ca994ba32a2697ca5d1a5d385652e8e149cdb29747624cd394ba334a65dca5d19752e3652e8b8c99cf297467340e994ba) (ReplayFast.packedGroup 6 0x5544508c7b005a0b7407c80208f9f209c3e7885b17fa2eac0a98b3290b70e7c07780430c9a2f545b6815319e11f3e1cf87cf16da302c2998c2d041231ea3e7c0ef0a86540432687cf1042209402190d10fa653ec1c583bb180e2ccc5fa906f17e1209e077829100aa2e7423886511047010c5bc465987e63312326c5430c991946077854300aa0e7c5d28b9d0c9b28aca8040818112021c04045458fb231fa289c03700822cb2179c4ff09fa0eec255880f10261f643e982f288b71b5c65a430f974253ea171c15317310a4602a839f080e0fbc5d28b930b2653ec868883d00aa2de402a839f174a543407741e590560b94646405581de0a4429e81e500aa00f4a7f839319ca1f4c412950105c632f41f78cd885c7079402a803d01de0a4429e83930f9a1f6467284fd05c60c3c1f78bc315be116c6608b010906054c6518c7f16a9116e29e8ce507920eec5aa8ca3008e1b5a187c03d0a7a0e4c3e988252a021f5c3c982a318010b8e077829103ca015401e853d07261f4488a87d3106e0b8c32c405583ca0a44077830f08b60fb41ff8055022a193202ac0ef05220794187845b07fe0fb46629501104e216c41288410dce15145e192c100aa33245fa8cc104b6144c328464d97ea33145e19501186220aa2a2c45b061e079414880ef0a8a32f4a838801104654041ff8cc48a8b0fb422d44c380d225aa22dc30f190e0794a9483e12a450c3e0f280ef052213fc99c87f3104a54041878c9309f62c1427786e9161d0c3e1ff84ff26721fcc41295011006541c66c8c0109fe4ce43fb87930ee600ec12d882b225a4b445e682bd02fe3aea0f2c29101de13fc22d81e5061e33a464983ed180211ac662430f83ca0a44077830f07fe130c1f78c86898713fc2c9933921a220f41ad446ba6721fdc3c9853d04b6542a187c53d09fe11ac12e83ef19821ba485e41e581de0a4429e84ff09862e040f2830f07de2764643430f9702079407782910a7a13fc01e94ff08ee17cc2a2864d07de0c3c5ee49d984ba42f2326cba7194e2f1c32684f509fe13ec1f7842b09de32f44b889d9013242f2326caf1077e054c5ac454589fe0fbc24185448be713ec27e8b1709de2c4a212c4ff09fa4db2187cb8103ca130c08383ef174e13ec0a98019141e1094096891d1a2a131c575936109ee465c24184b10852333c9d0958116362b34549830f004d10960a98ba701de19342e88421084a17ca326c4fd0c9a12c43a38b168c9b193427794eb14f5193627d8a750c9a2c6a2f9c4fb084e34542f984c715d64d8453a919709625604ac14ba789fe13ec57f84ef15f50796261845b01de0a4429e8c9316e200f4a7f8cd90dd6079401e9517071e33143e684e90fb231fc6574b8181de1ba414841e5877e0f2c6578cf90c46079247ec9710d2f465458c44c388b60a4407784c30c9e0ffc27f8c01225a1e2c86893391701130e14880ef0a7a116c27f83ff07da30044378cc488b703bc148853d09fe1b9c238845b08ea130c02a8c8b07da15165fc886f1979130e23384710dce14f427f8c8f07da2ff44378cc080ab0a4407786e709ba14f404b84ff00aa130c2a28bab07da2e9a2a2c4ff07da4dac28d92a517e221bc65144c3873e320c274840e80ab1b9c26e853d09862fb4373825b00761c5427f81a9035a13f462d82db225a47d43c5878d0a1a14443ec91150a8a0e841d485bd0012015447e869697c31e4c3ad44c387da13fc2618bdd97562e9e5e1886f84b642f2261c4ff09fa4b049b585190a36465c30684c317ea301c99c90bd0ab21fbc12482550fb62f841d4886f00b22f72261c4ff04b642f4664815304322d52148c39f01de13fc27d84fd0522326c2618cf1174e0ffc67e845b08ea33845ea936b07da4b0428d8ccd1a0a4a9403f83d918d632d25d3c39f098633c41488c9b187e32d41f68ccd174e01fc1cf80ef09fe13ec34c83d917aa1fcc0278803217e541c28d9512987f0e7c61f8d05098633c41488c9b07fe33f467a83ed199933d61cf84ff09f613f403f869907b22f54635c7ef0fb64a9c0a98b6c8d3301fc27f84fb0d3130fe1cf8291193613fc27d92c117aa0ffc67e83ed199a01fc34cd4ef1ce9130e1cf8291193603bc67a84c3196a1a6468283ed0a9a30fc666469989fa0f0434c8c6b25b1342627f84fd07860154a7c83a299eb0e7c0778467174d130e1cf829119360fb466684c320fe2db261fc07f073e0a4464d84ff09f630fa261c07f073e0a4464d84ff09f6130c1e68d050a9a30fe1ec87f3104a4dac5ea8e75174f0ffc67e44c389fa12ac40790d129ed0a461cf80ef0a8600f41488cf108d620746728d05199a0a242618cb4851303bc23584fd0776204414444c389fe41bc20d8b6d07922b5a148c0ef0a860e7c2618cb50522338424184e9199a3394684847117aa461467e93610a46131c0a88ec489d3120c20d8af885230e7c077854308be3394a838ccd10060fbc3e9829119f9130e01e80ef0a860e7c2618ce108be4ca4a8344c3873e2e9c1df8b6d01de150c2748cfd098611dc61f44c389f6339458284c3199913a61cf80ef09f60a4423887d3104a33d42744ba7873e00f4077854309f6545c8c98ccd19c22e9c67e829108e21f343e987d9104a31fc2748b6d19eb061461fc15317a92e9e27d84c315d52e061f68cc496c331a4827481d88d6)) (q (ReplayFast.packedGroup 6 0x2ff2050c35f00aa008423f8c9305e6325c2a5862311f6305c0508c8729ee1fdc3f787730fb6109464185630b0a2fb4477803b0b6d02866498715035206b4386818907e2326c376825d076220a441287731082373c05045b780ae30da2d0d3b7110e3102274c3230912072a23fc4e908fd162e37c888721b91516396858a89d301541af83ef190e2fb4273c4ff2672434441e87f70ee61c540d481ad0e1a150412d8c73232a44aa1afc54509ce0d7c5dd84e900a915161af84fb074a2baa273c35f07fe068c273450fa9ee437c96844e780aa139c274c1831389139e1ff83ed080213fc5e68bd51786271456f84e51756150443744ad88d2342223fc4051935117e2a5879c886f1dcc21b445b84322fc21d8c4fb03121bb4275435f87620d7a04ec4ff09fa02741d18b4b00a61dba1d8c0210a960a4462d8bed0412188c1d8444397da0fde10a8c5a86bf0a441a6cc9705e72fb410b8c5a85234e0401040efa5b202745b34055804203bc5ba805527022e2a02ac05509fe13f41488b9d08ca0d345c783bb05e62e5c2839543101d0d3602a8291173a119427e834d172e204c3e9927916f10d3602a8465078e0f245cf8b2910460d7a148c06900aa03bc5ba8291171e0d341e494c916510d3602a84fb09fa0d345cf853907ee203c40990d10ffe1f4c2218b9508a60e44002843e888703bc5ba80210c664c9c5c994fb080a2e921fbc34d173e015427e84af0d3e2e1a1a6c291171e0b8e2b192dd00410a4602a80ef16ea13fc27e83bb05222ca402382e3101e1f641d18053221d0b8e0778b7505222ca45c3814f008e01541dd83990042006424f84fd095612bc22986930d3e2e545cf92370c66041c91f854b24c220e499392ff0472022c7a2429196f208545c340ff8c5a03fcb094055973201541718b2880ab2e640108055099e2e7c1488ba512da084c3e68b7d0fb2434463f94fb171e56245c942e381de054c5ba40558dc60b8c5bc84fb00864c9402a87d300222e72171c291174a00841c384fb07ee0d342a59413173e2de41718b9508b22e742778a7505a62e1a1fbc02109f613f431386330c6a2e545c1845901fe2e7422183ef10020fdc5c9434d81de2dd4010834d173e1adc538434d8dc60a445d2853f004213fc27d82e3172a11645ce83ef09de1bcc5c9892915f616dc2fb8aeb110e15dc58d42e385222e9429f80ef16ea4a945c783bd25b21f643e6885102a62ca2148c0ef16ea00842a7829105c61be437886f5173a006422c8b95246e18cc9528485171e3d1c396847b173e2df429c83bd084a54241f88b9285c700842678b9f16f2085c5c3429185220b8c0778b75004248dc2418b8f099e2e7c1de8ade85c70a440778b75004248dc2418b8f09f61b8c37c8b9d02a6139c594854510410a46010854f01de2dd427f84fb09fa2e5462487cd0fb243443ff843d264210fc288850f0c4e2e0c00583d703d60b9c2c78ccb07522e4c2d086730d6a1b5423f8b8e81df045401080ef173a0b8c1488b9f0a96133c35b86e3069a2e941c98b8b18520fb45bc8b930a8216dc034860308622f044c6439389f611cc020853f28f50a460778b9d07262e3c22d8b8b08e60a4222dc02109fe30a4594840107da4cec5d28b930fba0fde3f894fa87270b8c0778b9d00420e4c22e8473172a2e2c319848322f6483a1c9c39316520fdc5c583ed08022e4c5bc8adf174a53ec12c8e7687ef0f2c56f439385c603bc5ce802109fa30a45c5847307ee1f343ff94f1172a120c58042e381de2e7427e8b9908d20b8c5c5804107262e7c1cfc539078e20441c8439397320b8c5c5804101de2e74234839306be2e3c1dd8ade87272e641718b8b01de2e742348b2907922b7a1afd06f17260c3c5d48ba485c703bc5ce8469004213f46148553165234245c783ed217e2e4c200801315be2e941e694fb173e1fcc2b19179102610a498384ac81df03bc1ff8b8a81df03bc0108461008211b45ca8b990c660b8c5cf854b099e1adc37986f709661cb400c848511fd0b8e0108539080a0fbc5d28b9329f643443e6838f12da0ef45948b8f2576120c1af888709650a461de8c69166d03be1ff8b8b008201561f78b93080a0c3c5d2402180aa008414880ef07fe2e72077c05505220b8c5ba839f174a0084077847529da0fb45c942e385c6008402a839f05222e9407783ff07da2e74a768b9285c7008402a829101de2de41c98b2907fe2e7423382e2872701541488021258208645cf42918806008204ec4ff09fa53a2010c055073e03bc010809d1716326c5f682910f161d82148d0d107e60a26a7d8c86813b02740108291073e03bc238845f19d233f466c8c010ec21e2c3ec90d118fe53ec65784e919890276148809d004200dc328839f07e60a2467e830f19890a260778543072618643e9409d852201541cf80ef1716326c1448c9280430a4402a839f01de00845c58c9b19260274144d4ed07e6321a04ec02116960a4464980ef08ce11d464781531775008614880ef004211c45b886eb19d100864138291073e008467e8c0100860c3c32c4021904e0e7c07787cf008219345b68045004233c4144845a80430e7c07780410c9a00846828533185a011404e8cb5084a1f64483409d80320a4427d906f013a01848778b048043011407780410c9a00641cf881d19a233c465a8061029a) (q (ReplayFast.packedGroup 6 0x6d62048054835b01545ae8533184506a635b8b3e828311b42328bcc8163120c9ad84230161028623094f080ab015427d8aeb09fe2bec2158971035206b438a870d08521a5a02ac389080a0fbc0a0805501422f0c5ea847f0889028626682f3071213bc20283ef036a0154050803d09fe13f44eb89cd138a27444ef835d0852276c2da83e90a1e118465e42f3871213bc20283ef036a028401084ff09fa10cc24789d7139a27144e889df06ba10a44ed83e908da0e945a482f2891f0e2420283ef0282015424784e7099b060c02a448f871210141f78055030611160a080a100aa2f0c5ea853f2a2d0e2622284ff085206d41c489cc888b01a40da8715035206b438685750713050402a818303122f320dac141228e06d4214817f01420e1c01084fb09fa0e241f784f109ea543c5898b19163a2c141f4846d08c20e9426782f31a0a54e41de848319690bce02a80a1007a16d42878cc9197a0bcc30843a580aa028401e8cf1074a33021f4c14100aa028401e8bc317aa0e962da850e871306d4215842901420e1c38a84fb035206b4386840f07c223f4575435d828202841c3802117aa54e4236844519e239542678cb506170ef468241b589f613fc57d83a5028305040508387036a103c01083e9071218cc8c2830b08560064266842906ba1c540d481ad0e1a123c275953d09ae15d64e28943232a276a275d0a105ce3264258866e891f0fa41c4814101420e1c0da840f098e0084319918506160064266835d0846123c0e484eb2a7a0b9c0ed922289d70fa41c4814101420e1c0da840f098e0c2c21180210c66461424781c90842194c00c84cd06ba0dcc9f241b5804205041f483890c6646141858019099a0d742a7840521ba17dc3068685036a30643a793e4836b00841c4835d07d20504202860d06160064319854f0bee461426688ed09b20eac38c8427036a44249f244cd820e1332185c35d00420e241f4814101420e1c27f8aff061618342078aa92b6a0d0c09589cc861713fc1f4802109e2273426b8355061629aa25dc4ff004218cc0b89363139a0d0c554435d80420e24319918507d20504050838709fe1b4c1ae84ef0376103c2a786f50bba171c25d80190e5e14c472791050e5a537c2fb8153142e561c56c44cd82e2334c094891c871305041f484cd01420e1c01083892692134c20787190e4a5654857438987d205040578055014200f427f840509de13c426b89d1138a22644e689df135e10a44ed83890682143a1c4c0a1071200841f48141015e332c1bb8cbd199a313422980ff0c5a16cc66088050ec6133c2ba8cc889af1c5427f81a9035a1c3426b8aa9085610a45528959232a2ac226bc3e909de1c5427f81a9035a1c341a18aff085610a45788977232a2c82266c0af09fa2abc26b85f309e2133226bc0af09fa2abc9a494fd162e13361a189d687d313ec58284ff15f613f458980212536190c38a87130e1a565458d83e9093e2bac21486a116310fa627d84fd1626008494d95951636050402a90e721422bac2538cc119aa3144a7b83b1a18603fa185c2e72a7905060a0958909f613fc2758afb07d2244403484310616453c030943a861713ac0348431028213ec27f8afb07de0fc41d8802114d60c2c57f866f2ace0d542588c61279627342668cd286171d24ab14141828213ac27f84fb15f60fc41f38af707622b6430c806902a650ec21841418762232401083f107de0ec427584ff15ee13ec57d83e907ce05045458ad90c32244457e80690296054c0a8843112d20c2ca1284cb099a34545c680dd229e09ec3a4866e8617180c27d84ff15f60f9c48883b100aa028401e838700421c8c242872f09ae4a442a585b7139a009c355809912260c2ca35889c8c3313fc48880211192498457e872f094e152c6788cab05e633b20a0c3b10282191a275c02109d60f8494d44eb88360ec499983e108360fbc1d880a109f610a41f18b19248613ec5758b0512520e1c01086850e5e2c6c0a9854b0aee55049e743b189f613f457c83e1162505061f780212142332c0a084fb09fa186494884eb07622b9a30cc02109fe4a6c1f08ad88b6f00842a7854b1a0a0f2c5b6458585ce18d4834414180420fbc66590a109f613f40a0929109d6106c9428b1289d713fc27d8afa82830084050838705ce04140f5929b242a0f841f48141036a140c0da8021214218d48c2814705ce057c95295d5193e009a0a0c021214218d48c2814705ce48540e48151223a050222eca7f03a90ec620d928486bf1acc4c893bd0e5a23da179c055014200f41de8b60814301541af80a105e600841f68401076230a4010938108ba139e5e18bd508ff139c5d5445d87fe1174680821918021a645fa445d8042154c85f801708ba331460084e719f91176010846908ba11fc2c2863322fe16dc24184eb078a54c42738b548b6f33042738cf08b0b32f42738ce089d732d42738ca288ff00845998bfd17f20f14319917f09062fc21d8ccc91a0a139c60342f381420fb401080a12702015417983ff07622f5466688350072143c12b8c0a8763100405042f381420d7c02a80210aa64e041ff82f30c4623ec0108bc3198a307401c81870762097441088290fb21dcc21292b1194630ec2b188ef0b090bce01084ff09f64ce427387f31756300441281850d3213ac23486e3099e) (ReplayFast.packedGroup 6 0x3aa2029ccd71da5008657889c509ca2b7a007c6630c3e1d3421780190cba224c010915d0806003c29a828d0506092436983f3093e1bcc36a88850cca12c4029943b289202040ff801300c902068e685271232466c07c81b7234a06dc79e86ab1a5a061c50c4065803e018c0fe9379084e02f409780650f5a3e9409a8169061a34b479e81871325019601381b680a70064022949f0f96017c51e400f80421bcc36a86d1085e0064331888522ba1c8c3a6865d11264aa4029804502a63b3c9388525054e32a40b58a47001e4a5a029c2a70cca198c00c80210de6100c442943b0ade014c055919b032606345c688be80bb009c02ace131425014ea1d915d0daa10bc60292b7184e0d948d290e88043198c32e874d0032224c0e5861f080e48c2008c6f11949003e02287cb21f201e402e914509a24ada004c2191a550016534961723a5000600082e3001100060008bf100020024010800519561adc00789ed195d003e00080550012100c6418043000a32ac0da8cb500421adc2a5800f194e18cc07795330ce2328c37182bd04b24b7a007c001000a32ac00480550806320c01086b70a9617243e687ff014203fc5df858f1895002600080091966116c0074009801e01bc0048c9f18ed00260048219001d002604e80530022003c02a84ff09f613f46038bf918020f2c00484591756012c56b890115b62b741d6841b21dd014e0078053180e086c5f44053800a003c0378faf113e0292008c00f074a1a7464b400f801e00140008055004213ec0088c6d168a317c04e83f318e2054c6318155176e1024058847318f6319c5b494f08023327c008800100ca085c5f840118002015465982ab16cd003e010800f18520d32007c05500424cc45a5400988c253d4439400580120014020846d001e0f24008400f80a6003c59940538102003c010805316ce152c5a2862311f6082459c4053800a002423683c900a50206002800908da010427e839e801f003c032c2ab00a9003e0008c5f001e2d4402a8533183608245f8401189fa58ac255400f80020014004846d0792014c5f840098002015400483a500aa003c1558b4a801f0e94221400580aa0084002800f26622eea007c005001e053c1488bed07ee2d2a007c0050022015400c80650102063400788be81030014034801900aa012c24f8065103e00440108e8f049202741488bed01020fcc14484090c66461494d8107190e434464d899f005a20f42a090d7075a12ea040c0550096008464582890fe6200c07f81d5188d019602a8021010602240428bbd1072428491b8065081a020464583b1188d019627d84fd09aa2c4a008c00100aa00262018c82800b0014004805500424a6c025806508ba00440d8819303b654f402a809d07e6477c9f2409d880e0152032c0550032041c025800101062474016952300ca11942038cae802301540108633230a01a400c929b0096127c0008011037602140ba84c70b7e2ddc15e8249225201845f88caf08ca2d3a008c0210c6620e48c2400980aa03cc0048b2d0792015456f8407028100260008bbf1b9a0152002c4fb09fa00245e38453002202745e883c7061612ac002828b101d02760008bbf0ac641bca9b8bab17865654021830f238a2f52008c009178e114c27e8513165a00441e48bd105e6351c25440118012144c5e383c7061500260d6809d093e00241e4801106ba0e24021805507e610245aa830f16d90e2600c805500960a84000805509fe13ec27e83f3264a1f3486887ff087e003407c83d9005a0184651435d80aa012c0008021194e2d6466e80612a6e0a842a58019229e2b92004c1ad00860154185800900a713f4029430b89fa114c18541ad813a127c27e8c0717f2114c0d68b33006e0f24185c4ab05e713ec27e880f10261ffc3e9843d0a160e420d6c00117e20154025806122760a8400c814f0846270204ec3c7013a2fe42298ade813b010c1e3853909fa0e3c3e98813095612bc229869f18cd014e408927880230154229800988ca101c66c400180220e9402a84070002323c64982890fde1f6c212809d182e2eec2568388800301541f98407036a004400087dd0fe200241dd8cf129f63302004c7d90f9a014c0048cc080a71f743f884ff09f6542428483d680133334662853f08ca0e2a000c05507e6004427f84fb09fa31fc21281ad07760e8c1d080090002141c1c787cd21a20f645aa853318390046185802105e6133c37181b500aa13ec203805307d233f464a8153185a2f54212847300221f7a029c055080e014c18583bf00420bcc26786e301de0d7421584250fba1fc4a7d8b55198a054c1c98bc288572ce4612815307262eba185c02105e61adc2a583a505121fbc3ed84252376305a179c05300aa0bcc20483a506150bce1d2834d00aa014c21580ef077a3324a7d87ef0fb61094179442b88560ef41df8b6688570e9429b43e9874a0fa40da8c9a87d3014c1df81b516d90c2e1858c9a87871adcabf428980aa10241f982891935014e02983a500aa008420483f31936321ca7d87ef0fb6109496c8c17192a325a029c0530fba1f643f887cd09f206d460594fb09f22fd4077c3f300a9014e02a84ff09fa0e8c02987cb09fe13f41d085570042411407743a58806015204ec425182e027402a83c3071314cc5a5435d992a0082179c5331855)))) (q (q (ReplayFast.packedGroup 6 0x455473e420389ce3a141de8e7b040617aa273c0f70baa50ac5cd858d2ae60a6421880db1219080e101952121524c542b7958f00d2512413f8df52706172c2ed84e71cde56543a944e7a74e3dba26bc24d059a3992268c0f70a3a17aa267c1d724b9133610c8e84806f00f401b80431a2112ee3dd8e66897312e416993f4897334f46298d24895f15bc0358ce6895b15942a48d0e802300642568c1f00221e92256c0190c36472a255c0b10e0506569188195106512a637986f70395004647185c30b9a148c0089300891f08b414d447f836258ba22ecf732061116e7a9820d1f9d115e225935f107d11561088ed0859b187c2d182611d4e0b3422a84570bbe153c17882eb1a2a0c7c7a7445588aa115e0348261199e1ec222ac26100d21ec4166861f052a09bc2d18ea720ba177ca5389410a9e10141f88f1103b64c2421890d509162d6c0e4824502f60c9e26f893a859b098403487b10c3e168c4ca8ccf0bbd07b638c832a82b3111402f8443235e463c0ac8ccf05e2402c3a7880c82b3076c222815b0386110c0ac918f0a4638642b68517037646bc1438a85014e261c13f826f064e303438482cd03da115422b43278a2e148c053898717e60dd419394a71aaa25fa222c05f0edd0b3624f8443252e463c291827503b605640ed8e19093e110c1788c0d150a0b3422b444383b6493a21fced72acd10f6027863503aa0b9c27a957c88573a2c21843e987da109a0d3c069003204f4894915b02b6018487c81a686c323c480141c1902e18cc9c4405d884e4354a04400f801e017445685330c2e01140e0800f085e0d8403c89e286c31d342178309010e011400c8279065e023495486af19210706007840708060fa43a6842f0032185c215804521f21f2c05f881f11920a9c02d808d03a62ddc0e490b503820bbc5b183608857003c02ec05d2875064e0c985be86c355e4537402f83ee4b2a007c25f0c460fcc201861f0e9a003c2aa84b90d79003e146825f0c2e188c05e83f307d2187c007836108561abc017442b8dba006491185af14a90d86311800f08060fcc20383e90a66187c29a825f017a092479e80210172009c6b086ab113a12d43768217042a26ec6d4410380c654aa02ec5330c46185c312861f07d2100c20383f30856003c21780d1087a14cc0688103299e0174443836105d20a9c87095ce887b10ac007842f231a4adc60287cb0962467c98884d5086702e479e442b885e006435e86c119ae014c2128687086a004c00e828306c2528405f405d80ba52aca478082884b1af466b83f78d0e43ca017c6230c4a1af4007802f0c2e21c40e584b12876449c02281531d9e0fdc146907321c20ba4a1d842f00f2101c1f980bd013643641fdc0b912750fde022842f24e201e43e5805b148d089e2ca8226876712c41d943e988523e9ca1d913b26b612c41f443f58c2e072a1f4d3551fb250ea183c3072ad10f9e61486c087b3348412c8d1087af016c2134285850a29ba1d8c37706f240d21d2c78f0a2243fa1d1c03528310e860e9940a873f51b44f943938b361dac968439192864f144bb4389893a108c35f4361829605444508019180a2ddc03188be86bb0f9c644434d992a10bc35b854b02a641145b28079048617c42b08987188a1b1415d82e8861f1adc1fd954d2b022ba2185c54328cd0c26043927085e750dc14a42e3a22e2f2a157c9fd14110a466e5824b08c23eca145c025055e091a144cd15195201420cfc54b0e5a16220b4c63502d219a414482b902d6332c0e9819e851305bc91a81690a2e18d40f58289020a57d40e98ea30252022c44b82710a062a7a144c16f246a05a4334851903a64cf47528bbd251507ee7d8924e82d313d405881690b1e068a0b4c0b10c6a19c431a8168834b1bc437a819503960f7c2ee890f0bfe01a467741958df2065483c861f00d2514a0cac62f0a9e19c4058c663032a1bc400c80b10b8623841ef40b180d21d1c33281950de207ec05880190cc6069435d93e283f7065432e8663035e01a42ee8294836b006444941af84d220244554195811a1d1c32e86630cca57d40d7819503463d2437986a5003201a40e9933d124a58c47f4816d0d5e06941818a91086a099c5244195835e006432e86630e8e06d40ca8069025207ec37981cb115655120fdc1d32bea00643a387011ab626a40d086d11e9e45148f74195836a006433187230e561abc4709231032a063c09281290472510c0d68f56836b06bc00c866304ce074c0928129036a1abc4709231046e063c11c41b583a606bc133830915021d1c88180190cba198c33280a7029614545ad8a9103960fd437986d1245207ec90d8a3c835f00640da80bd03260634afa81af0a0209ee46391ee835f034435b81ae836b06d429995f5051203cc14541b5836a57d400c865d0cc609ec144828b085e3ae445593ea85173edc007829a8513006470b427b836a02f407695f509ea149452441b58032198c12f8b7b0a4213d46ad41af801e16920d6c149029603420b4c12b03a648c48cc852524ba466c450911f008a230c02f830482834894954400180020d8209ac001035d03fe85389f081df074c5ad851e81630f547f740a181e2220204ec1291941020e8d18083054e27d2044c27b1fd9020e4f491a3061a0a9c4f24081a05a3c041678fcc80cb28146998dfb109e) (ReplayFast.packedGroup 6 0x340c2209430851710ec6c181df01da0e746e685330f96402402d86230b1a4f040f4d5730c75077e21d8d8301ee077c14f8eff0876360c0f4804909a24024a9088bc83d30a7c77f88bd07620a0c30181df04c240940f48eff1c1a00ec124843b1b060e7402f91fb252e14842918f650516232c48982b9201e0af471244d19dfe092421d8d830092011ca1884cd85be00221d8c29f03be07a477f843b1b0622f403c90f900be09bc0168299252e011c221429f83be07a477f82490876360c1ce80f70c462f6c03c90f911f6182495f8df10b1a4f04a4c8ff711ce55cc14c822d04e20aec7e582c7169e45fc098941f0c021d740a48f572b860f520efceff1c1a00ec0ef82490876360c1ce8f9f01ee006426690230c462f6c03c88fb0b12182495f8df10b1a52647fb8f6b0aae40141d8854700b21344812829f0f161f3441e912d264a4bec15e864f0dc62644813429f8b2a01f4867882f0eaa4cdc14f831905763f2a268c3f12ae65072266c57304ce10ec6c1947f080a40848898ff70876360c02f8eff049210ec6c1910f008e002425ec2df198511d60218efe88c701e45ef443b80de10ec811839d0c4623ec4684441857a0b1c16f86ed1f9600249df9020887715cc0378fae87f315047fe43db8fea21e4a9243c9a40e3e6c7fe88591c0d0eee2d384308727371469e41778aca079c78481768327064c133438b80862b02019c041007e00ca1c2d0c929c10dee8a4872c86cf310c8c3430f8b821512087c10f27350c2e1599461056d0bd616f82e108750b9601f825905be4c3a16dc24f28d50b4616d8e7283cb25440f242c3853608c414c4203896245fa07dcb8904060b0c07d8f551cba2d347bf40fbaafe1a4c16980430a8e03ec2608e5923b23d6207dc2d305a210ec07d92c50f021f4c99242d1aafe1a4c3158c20858739047618ed1112a3afa101c20904063ba416882f51481080e104820308763cbc260862d05ea0b0c5d142038412080c7228e4d2afe0bd416286930cad080e2a1820900820b7444a8eed2afe1a4c8ec41e592c20c344aa412198062daa079c40301e603dc28e8bdb0a5d03ce07b851d17b651fc61480f307fe04841f688c100120b9401c825b10561e443b881e519024b4423a901083cb00240e2c185127504861ff947f1e0a30a4079809717b600247818f0117de11d437383970a360484614809701ee2f6ca3f81c513aa270c8d58c1f0afa274a0e2d3971ef50486614812101ee14745ed80f307fe0fb400481e5203211d40e241e5801200e404b80fd0c52118c0f2825b05ca438c4cc81852aae156c1bd901083cb3c047818ec11df6078422041c5812e31e477e825b03c904860048c2901e651fc80e83ff07da40ac80a812105ca3c1208fc039030a0e4a079cfbb05e20ffc8168009080610040d190330e063212004c00901e60ffc73c40f3801203cc2028e8681e7002407984071b8503ce004811f1a56071407b86230b1a55cc14c842b20de526473e854b0b2603ca0e2ce4704ba002474281c5077a39ec1f78e7d00fe164c73b83db08223e9c2f541c5823e34ac723825d007a14fc00484f9240e1f442f582bd1f761db4732826f087e47ea08fce47099a002408f83ef1cf9047e723862304ba006429f807f0b2603cc08f9207018e0d541c2411f80120f241878e8081e7391c21d8fbb1f210026079830b038a39ec00482031a56047c837840e8407071473d800906ce03cc6e182031c8e383c0d1898b04162e6c72d952104cd00267238e850012071473d838b023e03cc185840e871756242f54367838a39ec0798dc3061639e410180c90c06187c3118e871d0a0d9c1e38e810c463a142f5857d0d9251242588a2286cf0d9c2f585932b1239f20e2ce47061639e474180f31b86080c0e286030c3e188c7438e85077a13e43e89115182907160798dc3061639e41018e47038a0ef41dd8e851d0255fc35b8e091f762d3a0e2c0f31b86080c1858e7907f234ac07b8e47023e481c7dd838b0bd6071474380f31d06383c0d182670dda272c1378ccf05310e2e1858e791c8e13e43e687d90a960e2a1fcce791c8e0efc903821904163a1472d88fb0a963eea185ce4707f2188c18543f99d0a1344004430b8a9a23ec5ed93d48407391c12d84d71d0d07160798e0f1cbd03ce20481c51c8e03cc1e18e85001214cc2f541c5880639e472380431d063a1c21d830b17c21f5a079c2031d0a391c0798e81080639e40e283c9077634ac6e68e7a838b188c2c68e831cf23a042328e87264a1f343ec838b0a9610ecb0494cb03890e2e31188fb0b12396c2b18e7b17a6104421842039d06100c73c8e8108ca3a1c29f83c707161f4488a820307e655bc73e42039c8e0964743411f823e080c2f58bdb1cf2391c16684e11cc9047e10184fb07f2296430f820309f613f40f884ff097a047c62044ff8dea310227ec2031db6017c76980f7270d13ee07b91af0c3647f48a9886304ee4e1c3c444eb8dea072a270c0430a8e0fc420284090c3e243c73e8e831b8609a403f8599049a08a44f38aa10f3e13843ea8cf287f3080c2738e6507f210246e144e780d209bc65b43f99c8e3a1429d84051d06391c126807d28fe39e47048c0e8407080ca3f8e78840709946e182611cca01f4723803b09ce3a1429d82490406031c72192071c1e1f3419d83f9219e)) (q (ReplayFast.packedGroup 6 0x6ec936424d9c6e09347de419f90e24c72047d11d0d920eac7374081803201e487c909880cb026c116826680bb01743118bdb0d721acc04782cb00ca1d1c07b871d0862067c3a7808105f10b2e07b805d0e3a1ae43118431011e067c23f80810e9e1d1c38c83ef09ee136c9c38299298a183a0ecc46f000503eeaba80fa833f11fc5c281c719a60fbca9b8426811f020431180f700ba1acc35c874f0e8e1c6c30490f900f22f6c00c8047029e140c1be910f034e0fbc89e890902de2932040c62301ee017435986b90e9e1d1c38d860900f22f6c040814f02560df40d383ef121241d2040c0f70c46017421886b30d721d3c3a3871d0e322f6c5c2847f010256542959537084e0fbc0e39387053249cc83d408181ee017431186b30c1243e403c801922fe23240308e8880bb03dc040805d0c4601e40ec8667278223ecaba808f170a0a4c14c829b04fa0ba41168a6c811f188c30480f700f202040ec866729324f0400c92bf14aa19940cf86ad21f2053c281914f2ae6023c8a2929c811f023c19283bb0dc1076607b808100ba43e403c80192c1239c43c491af03b2053c28182eb037a442cab9827d2539076617880818c4603dc218805d0c124afc87c807917b60064040854b033e18c41af93c111f61bc436a80b1123655d409f840f2ae61b3c0be841f0eba3f1c12482cb115e17b446b91bf154e07642a08e9f14310b2e3d68e0f14de26b419889b881030204311805d0c125824738878901f74c24537408181ee188c02e860900f22f6c040837d14760fbc484408196e64bda02ec6230c1203dc03c8bdb02a61adc0a68203086201742ff8e0323fa0bc415b80fa80bb1adc0a982f101ee01e4311860904061adc0a98bdb0b820b2c36f86d5011a13dc5b180b9096254dc21884fd083e0174537957515c6020227ec0f7195224341929056859703dc31180790c12080c35b815309fa0ae48e682ca81f73eec07d8a6e859746bc5ed82cb01f703eca1c42cba35e2f6c53780fb059513f635b84eb82a60bc21bec047221e054c1be8a9507ad00de34185811c6100c601b8cdf1a7e00c46eb40c987765214175403f8012032401f8dd487d303dc03c41df80320fa4218408183be0202270c6af0d6a552226bc6b72a651346a018df704963752128c2510496095c700444380d2313a21ec43d0b09110685d866e875f3c4c36e434d869a0eba21cc6b50dee4b221c0d1eb0d810a4eab981db05262e1423f94871072110a18dc2f31c763cfa179c2592ab10afe7ba8eb6852722b4034843103b6442438e844102be011c14983d7221d0a4e0ed91090e3611040af8047063655cc456858d08720afc0348431199e006420f83ed07ca0fc420d83e307de0f844e0926100be13448588551243a4124337936105e649941c08a5115c20a4a268c1db115a01a421895730836442438d92610885110645680690862006409e8441103e0f942684441887255cc22084438aa2110a268c13d038622b4034843103b6442438e84270d9206ec7dc81491a6d10e645680690862076c884871d0e3255cc6678019080e10241f984d109ae06ec0e18139027a052440f949b09b21414056844308721c145a144d783b6057c3e583d780c20f5a268c01514c111060949630857f110415f9630891701a423a89c0888755cc456848b0b1a110c22081db22121c746678069052a43e4938843101b6134421583bb084e24341f68d412092138c6ed8fd089a322b4ab9800303b6442438d81a70b1a1b247c4448b8886034223ac43107ca109a221c1db088609fc87a91511cda55cc4568df88887076c8849573115a1634220871d199e01a400c90f900f2110c0238503293e06f40348431084e0fbc1f083ed08e9110e0ed9573115a163413f800308fe110c7368f8888eb02e482443e9923a0fa2220c1db22121c6c0d395730882333c2a8800315de2714578831106862a1c7158aa48883333c5328af106aa27120d3c13d034e126a15fc1db22121c6c094831b024a04ac03482bf0566534c0b782390f5e08cc06842bfaae622b42c681db22121c6c0958ccf0cde1fec2608441225e154453282bf000511060948069221e527c02f92610aa23e34001821121050dfe0ae80192c62011464842438d6e4114121944506fe163221dc5630915103676b900a87630b34120439d8de213aa18dd0f51cd6449a14fc13b22310a2e0e789bc83bf0b44af741598e361c8c395927d1231000e21d8d8303be017c731843b1b06077c02f87cb02b20e7421d8d830006077c07b828b052a09bc7cf8269204a23ec8118ff71dfe151c0218e0d197e1e7c86787d5107a0e3c2bd904082b3077c21d8d8305163fdc0018eff008603dc1f884e708121ec414a900f1f3e3834134824d0b322a840bf81588517187c21d8d830006077c311828b008a21742148fa72012284a145c1df087639ac6c141df800610ec6c18eff117a001e3118fc68007000c14f9020800710ec6c1828b17b6408c0ef825f1f3e09948128eff04921bb45e5883d1082433c41b83b1000600fc0038787001209a418c831b1f96041466590272866083480b8f6b0c7e4e4c8bf43b19dfe077c12f8f9f04ca40945e588450f2610ec6c18541049207bc15e82df058e00247e580bd05590a7e145840d03bd0a2e0ef825f1f3e099481285951dfe09247fb84750516) (q (ReplayFast.packedGroup 6 0x640368e17052605340e991090e3609fc045809d060a027e29991fb04ce14840cd409d813a01b4afa95730cde3eea04ec06903a601b400c8e1704fe4a5c14991090e3a0a34ab9858d2bea128c93384b30cde29bc1ff83ef0862027c749408b80da006414981bf1c2d01b60e98069025604a4077819500da55cc146808b0b1a57d413f9109052619bc132871d09662ae49328405114626a484d815f00d62432045c08b017a03ba045c19501a603bc03682670cea074c00c8125037a022c2819573051a553404e8d3681a703bc036827f025603bc06981bb0326034c0b8816d031e0654095806d013a3c4493280ef051a55cc8d692172a9a49348a1815fa1260c9a069c195025601b404e8f1124ca55cc3ae8cd31a2a57d43379093181a234204ec0ef00da065409281290256074c05e826704fe027495e81ed048d0276290820127d25572036c09d0c3e0274077806d017a06b40ca812b03a600641418a1d01a645b484f85210a52057c10084172aed034e45b80ee813b01b404e80ef024a04a409581d300d200644b180d3053209dc1378193029604e424540d3978a01b404e806904ee2432036c06d00d2034c469829881a701b4077861f116d01b611b9381024a074c077812903422a3c0b89445035a08bc0c6828304c2006447281bb0462034c0ca812b081e47b403681530466125c49d88d5033a154423280b1149908de0d080ef025204940d681d3151e05c413081bb032a04ac381823723d60bcc6948326846f074c09280ef0252068454781ad045e06340b882610e060a0c00c88e5037608c406981950256103c8f6806d05e634a426f893b046701742c641a181de097c0e981ad22da03bc1198069058606840b88519025242fc7c3423384c6168c8b641ad880a06b20f6ca8f16b604ec73641ad831e04ac09292ad01de04a40e9801904ce2a3c0d68b8d1cda22fc09d8b5a835b01a400c81250252063c0e980ef02564ab413381ad046e140c5478a9e835b01a4077812b024a4ab40e9818f0252099c5478299032a19d44c0943a832b06b4077816f011a0494094812b03a600640ca828d22121c6c39081ed117e140c5c688db056e560469b41ad81de05bc09281290256074c06993e710ee2ef436c8a84832b03bc03482990c3e22dc034829901de05bc09281d3003208cc45f8503171a50ea077c125025206b40778195154509365ec824d049e096c6ff42f3a4d2449a077c1ad03a6049409480ef039206560698d1281df04a40e9801911ca065422191090e3603bc07fc1f7224d03be07f812b032a55cc33795d702e206340c784af035a04940949265212629e426f83331bca196c71f80ef0d3655341799086866727e41cf4195866603fe25781ad0256049409481d300d20064afa91ef0536034c45984fd0e9216fc7ab801d032a14146f280fe866704ac19944af895e06b409281290b4603ba257c0690f6255cc0d681250252074c03480190526333c22195d7221212cc06988b320ba1c6c5238cd3003a043c257942485f30be418245818d560b4c013441b8836103a04ec6c9027a0494094801900d63e9c48e809c868b0d1c1a2898a8a17146c28540eb86a203aa2bac541208101de7c180768ae7186c84b41a5834a05a21d1c0430745158601290908a8b184ca44445d837a1172084c1bd021102ce0e180b2892318dc24840f5911603d22a1c0191de9078e0f18d788a7718ec14d45398e96477229bc5c70bad14c61c387648a5709544fd451d82f62f8a28ad5351c41144e16894be8a1f378c4604301854a0c02284c019229d141e3a386fa812b04ec04a447b8eae49220f3c1e720790c1e1838d9888bb06c46ab410983620422059c1b3016511561ec825108ee06721d9c61f005706fc1d9802a8883060c29743d988ba141c10b845484a30024128821704223902128ce53041239820dfc153076606fc7dd82f12ae622b4667858714ce51fc2028409059a16a412889ee876706fc0a9815507663eec495828d0b1a51fc20282f114ce16a453743b380d200640df83b309620f6421883f1059a297c14c43d98b8a173c1ec43b38766054c2208009037e3eeca3f82490baa16345338f031ff64d0481844418bb605340aa80690766212c2ea85dd0b961d4c00c923b053209d452c87291d610f66311903e876706fc2754375910e19aa0dfc1530a9e06fc35a86f5088106fe07b8019069a05340a981bf0a9e187c1ba86af0d9a167421883b322ea3e8c43881cb0a6219cc2b884231952438417443b38bba16921bac0f702aa054c2a784410bba0dd43d8439d87661b720dfc54f00d206fc23d839d0d6a1abc30f9548873b06fc034847b00be153c28441bf8a26153c02f850f192a0f6444386af073a06fc0348079040638b435a81530baa10c4202890d07e206f406d92e509aa3024821451380be153c2ee85088a1f079c291850b040911ee02f86f10dea385423d80190a9e333c855850b8a5218d47b245098cde3d843354507a0ca3d02282c273048a1b440e544ff8e8243f227ed277085e05a48b344db947e50ea237c1db28150f660d7944086fb0f6412b8d4a861f05340aa827119521c5c7a785190b560c3a0a0d2310a4a05045244239800611b400440ab817a02ac64881d3031a304c11c435f936e3502192c409080e1c0217cd1b70d16105a165c4d509a6) (ReplayFast.packedGroup 6 0x460410a87f480170684074863500821e1408c80f900164c44a228485098a037c039807509ae152c59340738f261e14020811901f203a408781a1001601cca22811509de069489f8635016639541c381eb19c626cc1b18c550d5507ae05993f0834b511431a82a509de080c33740df8f0a010408c80f901d2043c0d0800b00e64d7c9884073a88a131448a829504de51c410088870819002e0d0810f01d218d40208785023203e4005811d08c21e4c3b4811503d64f7c14a807318aa093412487230e56162c11f8259052101ce85486350082350c77e8f17077e086c0398f2b01be01d426b86b722ee069414389a0852b0a5469b41eb83d60a540528450852b50ec03a41eb8c6a0bf41268d431dfa086c0f58f2a849b09346c0821703d636b2126c219042a406c0f5c07509ae1bcc39341a1821e04540ae4161842a000a087c0e900821e1408c80f90016003408e846d067a1e4c3b98115070e043ca228161034217e462a81eb04b2092c83e8fb52b220ff430641eb84ae38ba0d0d445262218d426281a1049a07ac5fd868525fd093662a92191bbd07ae5fd8dfd0a9e1be41ef907083434c4402281a100be1b5c54441a1a62207acabd9445096a18d40d08f231d923ccc2ad824d24c254149af8914849b11e4342848d25fe3c647198f35070a0e9a0f5c0ed008a152c36b8c9924c22ee43468491170a021c7a8819724e1068607680452622315412486d719322ee49308b85061212440cb41618f0a03a4020811901f2043ca2293110c6a0cf43c9834d090a058462a8249034213140f580ed0a66121c61a830883d70d341d981eb0a1e44b429741eb84920ecc52c888703961bdc6f2823f0cdd068612483b3127614cc126823f125e485487584d882c303a41a68387076614d40208785023203e40878e55262211e4005833d02c23c6c79c8559077a0e6a0b0c7850082046407c80e9021e18d41a683b3288a00343b984c70406055465485010f9613bc8058f0d0a1e118c297410f81d201043c2811901f2003408e846108da0cf43c98773022a043c7938f291dfa0d3479581eb04223b1c02f8161049248646ee8045015a00b20b0ca5902c24f7c9bc843f23f60a9c17e826f0cde23c48b7416187663cb411f8edd04a648644c58a5d1bb9043e092810f07660d3480e821720ed043e62a82490c6a0e1c83585ed25fe4c7c2b9906d042e000a074c0410f0a046407c800b001a047423b833d0f261dcc08a8387097603a41d981a1021e4e14092c25918a9043e23b84bb076606840928161225a043a127c4c50e4d043e23b83b30342093c12493f70c7e010407b8295098e043c71c83091d290a5622584830766068483980450336122a0b0d3f7096a112c241863f08ee0ecc0d0838702c23a44790958d1e4a538486887cd2b320ef47a082032afd04969fb84bb08ee315490c8e911bce131c022907281d31e4c3c2811d0976010408c800d08c211dc1c380e918aa35347488f2f2b1a112c9fb8f250906121425a84c5175a3c1c107821b1da23d042b28727285212bc7a140e98f261e1408e84bb00820464005846108ee1da41c3824901d235347488f2f0c7e112c9fb8483090a13142638bad00e6037c783820f04363b447a087270aca0a6c14a8f0d04ee23641b981ca81d31e4c3c2811d0976010408c800b08c211dc19e876901d236bc10a901e81d311dc12481eb008204541c3863f08964fdc0598483090a03a47048d8b201a1314a2d821900e640c406f8727052a04941378e9b206503a610b8209042a36f46dc8d5d098a131c39381251b7e44b41278d231ad203a45814125824a454a25dc46d08ee3cdc62a824901a211dc2368f3700060e1c08a8c55049211b423b821704123aac7c6805f09f63194756824f097512be6ce94e08917112c23c853f1c5238f41de855911060e9a231c25d2431110e0768308873f0e7c6b78d76873f0efc1e58fda87370e9c3ec87cd2b310cf6239811c86670fcc21343278c3e3792161c22d20cd071e03681c6856b074c03691a906fd098e2419503254501d62a5807511ba2d2211bc5290562091a117c5ab0e6907b69888c9c837f01b40348462835b1d3c71141a183423d0a085c1c9021637020d0d0330342085c0cd908a83431f2c02f8f97041240ca0cdc6230465065669284771a99064e98182b4831f0af433c418d8ac647120b6d1c9042e085468f415f820a01b409741418b2a16e2095c117001104a60368e16824b23142e0409f824a282c0778ad1013e025c034895f157615f403880e10eee1e54abf84090252088412c902e825301a40778ad1024a027c14d86250c2e1024abf806d03a60c54a2f8a5b25020644299893b1bc605043768ad2824b02f404f40ef813e01a407780bd053503be007809f813e2b44036933d02da0dfc7a49187076604941a68c2902e2074c9419445158a2aec259857d2b82517c7d88a532a423f041338a0a813f01b499e816d06fe3d2404f8a5b230e0ecc24f812501de05c40d184dd03a6478400c95c70d5e199c32f86b5265a4734153930d00f6099a092c06d013e0bc452d40ef80da0e6a04fc06d034613d403681d323c20cf204ec71712b9022e036809d05d201b403481d30032385c04e91090e36022c13f809f224e03bc59a807923524b6c13340ef966a0644178852505d2034e31a911e813b))))) (q (q (q (ReplayFast.packedGroup 6 0x183212bc5510966000a127c25b07b9083e6e3824f115a083a127c2572709083e0419438823f0964374811e832b3b645958485049d03de07b8455182255fca1d842f0e9a01e45b986151db103de22a8c11074e0e3410780f7077606541048d5108ee349a0cac1951a7d03de30480f700f20ee48bf868524c20aac11943bb841e0eeca72420f842a083c66343bb832a0e6e1048d5c871b115460883a70c1200240ec839b071a0ee603c8202874f163422a439b801203dc1c6d13708ee4f321c2c57b29250dee49784d086ef009c53243758bb2504a1b9c02709a2284a0e0c6850381033e0678dd0869b09bc398433d809e10f208ec06902390c8e8d08b0c8537013c0af429584ce007490b4237846e4df415c4291a2920dd2140c3031ede387c9188c7481370cac04d41e18c561eac0f0921284c740c46c582191e0d093627b83ef2405092e8de900684870ecc6bd905916625132105c4051ff107a676d854f0b41078612587a882db05b4a1e4177829e011c0a9801918ba107c4e040c980d2333c14d85dd037e01a4023910f00be333c0bb8299029e1ebca4f807900da4ebc0648b9082ef01a4023949f037e053c03c910f00be01b40ea8ccf05360784379829910d60eec0bb41e18cca16343348661199e01a400c8299035e2e441308231246215c484a417780f21ebc87c817c82cf0f8c213413fa8ae4f1a091d2c90cd618bc24c40d780d20f0c2a5812301ae05745c2847f008a14cc3d78c3903b6188c29d40d7824601a42a5804b0c4623ecabf80d7221e30e439b805b03d1035e2a5862311f655fc09185890786035c034855f03d20342091c6230a9652641e1812303360572091c1e1033601b49c080190786152c0688c39167e09242e98ccf0416232409183d508f648dc0bb86d5027e059a0f0c19b00320f0c2a580d118722cfc35986ad03c2159447d83b90506332c75941e18786057431186ff2aea4284359915100d2152c068858903c20a6443b81a906f507861e18292835301a41dd41679aa606da09ac9eb0f924a7a099c1d11295047e2a0911a81fb1bdc33740c787b60022019c0331c9101fe68a812702f901d617e82e880b348c423e403980ea10146c4811f007201fc68b80c700b101d608f8003007235ec03f8d17007a03f41248d8508ca01d46c483f1018e35fc1c684370fad01d608f803900fe345c2d88075081d047e2a581a880730ffc1f68d851afe0f0c01c407f9af6102420383f31b1236146bf853f1a7a01fc07ec3c301a101fe12f8d5f05ca1bb47c280b50012287c6b5403980064e0420184010012345c6c484690072061403f80d104924b4407e876b1b024344a7091eb096a005ca2240c788be519203ac54b07da01d4a3285632b1250ec2c440758c4601d41f88d8880eb35ec67f87cd0fb2152c47d8d4f167e30e42c486b707aa158c0018d7d13121d9c6c084790996572a02cc3ef1afe188c2a588fb1a9e07846bd8cff0f9a434403f94e12672164c3e891150fae1dcc3ec853f007a0ddc5a08b3f187201d42c483d501a2155c2b186c7049220bc6be80c7267e3c7c6758415082601643b38167039a1cf43aa81330cfa04d207ec0fd023d086e2a383f88427054408040fb850203ea091c01902460f52105c5230a52146c65d8b648057084c0159573158a082c5558337161d084eab98ac504162aac19a89d084172b7c5859573158a1d144b581d1081615eca168071146e2bdc08781f1125a0c4c1868a6f21722a320f5c06d230d017602e80450dae0cca0dcc7070e1e182a0d2c0610645068659784cb15e9033606686d5131d058625c82d3175a0b7472583bf1c9103ee08e802b19ee1c0c36a96090c12101c119842b07fe10ec2b1826304ce09bc3668f7101f612c489e83b681f7252407d411d999e4e0a015c019023a0494afa829b025200ac15a412589ea12aa08ec0b10c3e5592087c48f048103e6394878881d306f4a4340dfa62a42a4364908521cd02ce2fb890c81131d3c0dc40738a8e096c8968a190f2200343b89218801701043c2811d2636046423b846d08c203e400584c100e602247ef931101663bbc0018647042e46bc7f340b38f0a0474020931b001611b40448f5b1dde0824001408980e61e1408e847700824c6c00584c1023203e4230833d022a0d3404480df069a0ecc9888e5508f20104059845b0412085c7af40b3870e14d47798ebf1dd60ef4441876681130d3407c80e90c664c44a2280b3090a02247788feb042e2f5a044c4c5098e055465480891c0a145c21c40e9869a037e7f18eed042e3f22039c785023a11dc020931b0016130408c80f908c211b419e80df00e63f7c6b880e9192a3f8c10c8eec81d335c47ac82131fc61adc4f640738f2601043c2931b067a04742368461023203e400584770982037c31980e900e6043c97f8243281e049469d410f8d6e34da039c785023a010408c80f908ee4c6c00584c1262211b419e846101be511426280e900e61ad4443864704ee43ca039c633288a13140748e5526221214039839f098e13bc80589c523fe346c669407380e6135a074cd7302c23bba06fcfe51aea3f843199311288a1214778821904163fac7ae84d70a961adc8da86d3164d01ce35b854b164e46d2005c0410f0a046407c80e90342045408e833d08c2043c005807304863cf2039c3871b56) (ReplayFast.packedGroup 6 0x1b400d817f0c3e10bc30180ab00f203140a6816b012213d42788191085202743a68623011a0ffc1f7819726f2559c01f85351bda387c54d81991cd1065e03c957902e3240c48c409d829a10bc03c81d300da006c33782572af24fdc4ff82b7013a148c31c86be812305ac062842f00f243e40e9806d00360244521816f00a50246214806d01e6074c00d80190c3e24dc11e840f02de024468583eb0a520ae4abc8887249905ae036801b02d605c40798e0914dd05c600d80ab018a29bc278816b00da27c40e980bd23c210bc03c80f3085250e4224844d096224142918b65231e11520b5c06d00de006c05580c5093e27c40b581d3017a4784146814d085e01e46148a6f26f219bc2588e1f050610a418484dd09e203ba0b5c4f509450316217807921f201b400481d302fe006430f847f170a056c0018c910a022614a4d8c430092154427a84f10e9a188c04686c1101a51145ff8535033a04c4804852d139d014e6ac8112803702ac029801b041e575c03681d3018a07ec89c40c580a6575c10780ab1446282c3a1842f00de10a40624133a82e5662029c08d0e9a10bc03c820f054e0064311910114da22c200dc20f2bae006430f805f14b247bc13a8f61003605346548ca1154605c402481330e9a0a9c31181252b5a014c1488204826710bcaeb820f015607c4037816b1426288c50587430afa04cc496416b80be575c10791ef04ea006c0558ca91ec2575c89c817102d612cc226842913fd006e0e995d7041e47bc00c805f04f6056c00d86232b1e15b49aa822f032e44e2117c1d3041e006402f95d704f6056c311958f0ada4d548f7823f04ea261429980030c3e3eb4384420f841e074c036861f085e0a0c2998b3523f6099c99e85212359083e15a842f00da074c59a82f105d23ec42178f9881df083c077822f12de25aa117ca3503a203948f8873f0eea1c2c5788aff23ae2c5a107c0ef061a2a5c19b8a7c81ef0fbc59d40bf83065252055c087032e188c05f88ad01ee04ec366887b26d202ac30f8fb104b903de45680870c4602fc124861f01ee01240238de523de185c312827104f20e5446482bf02aa32a4508822f0212221c177820f0f590afe30f88ad049258c419086c084f3021c30f80f71bca22b412491ef04e2189402380490026188c05f9369109609e465482bf04b903de45680870c4602fc30f842f015603dc0a9830f26d2527c12e430f8c3e021c0a9806d115a188c1ca81bf04ba341c65640f781ee021c30f86171bca02ac456862304920c3c193847f045e221a193c42f293e187c124933d20e60c8612e867f0cca0d92187c42f293e187c0438de5015622b431180bf04924da413c907304b90afe1748321085234ba12ecbfb06360f1c1e0835f04ba40ea07bc0ab115a065c05f82bf05e203dc3d642bf8c46187c043831b017e22b40cb815317f61b049b483c7033902ae45682490c3e02ac036938107fe1c0c8b140ab810e187c456824907fe068c61488de810f100c0558087032e187c31188ad017e04ec366936910f63ec45f28da48157092421780ab01d343e493840ab915a02fc055800f109502ae0e98087049210bc15082e905e218d4055872324fa03a488f40ab849202fc4568623001e4da421782a105e20ba430f80871b6a10bc30f816903a60924150804500322b1c8058bb901560f1c6aa814d1d9e12cc9958389111102ae15f906108c241da043c249008a10bc86d8087017e065c00c80ab115a0a84007832f1f6209e6425810905d1065e02f87cb049210bc193805f04de43e49a240bf8492187c1c080bf0a6609e470940bf84920e0421782a1008a006430f90f90f9614cc155881f017e22b4709837f00b6065c1878ca900b21464026861f1ef237a412c850e877713bc45a43959fb210a49aa84b126b50e0630f865a865f01b400c907319210c3e21780790a3d0c267049311018d0b6616c82da84f3021c76f88ad085e006431091ef04f20cbca1d804506120c3c64840c59416252c0628a16854301b4150927086cf1d6c08f878f0a222dfa164d5730b190a06173866905010a7e0368366847b01b49cb41d59b2a418c1e59036834b01b41d04157839612240d241139f4a002416f82c91dcd0366175938105d101ee03d815101b101ee1ff840107da01ec036938101b212c49b592c102a6146c66b850720be10ca06cd381009e0e0203dc3db00d20fb4218807b01b2044c61483dc822712c408986c902ae10ec69b411380f601a421883ed01b2435421385fb02260f0c614823d1a6d044e1ff806907da10c403d80d9084e1c942588019072a0f74320919f09b2247a06cc4b107fe00645e08049072e30a45ed81130a360eea03dc07b00da013c85992c126d656fc25881050a36080c0ea8cd72732145cab983ff00d20fb421881df09a61b24762957507bd01ee1ed83ff00d20064258844b08620fb406c83c30d5e1ad42a986351852055c8699573053e17dc1f388eb00f62ad21f3d19f09a90f7ea428ab481b30364034843107ba0fb42588157233e0f7c7dc8545084d0f7e03484310272240c21383b70a460bc414f439580d210c41ee919f0962145c2a683951d8a240c23a8b5687bb0fb4258839717b6240c28b842707ae0eda06cc069086203640e18e6302ad0f6e0ae8bdb07cd0eee66b8446874f07e49e4438d880e)) (q (ReplayFast.packedGroup 6 0x48e30f82e28033006430f816b106100661d9861f05262f1400c82610c3e03dea6082e2803300640a480d70bb6172c1d99575086e03dc06f85e5064d00661d982930bba176c2e5861f0ea6048c1db8a59003203da091c3b30526048ca2f8002824715441d985dd0292176c09e8122838f0ebc1974149880a176c2e582610766187c1498bc506ee071c17883fd05d64d441cb814900be0184243827d076e125c1c18e71158e095a0e3c3b3080a09940e382930bba488a1dcc3e107b507a630f81e886ff0fc497243658b96176c19382a906c907ee30f837f03f504962ff80db02490e8e0d78bc482fb05f42638eca82cf494c179816687170c542bc88cf0e2247a216ac38b05be0b54780438b9ca20b4c00440b383a20842019c38b074600ca034c069016504960348124874f01a41dc401980320e9a126c019049908de00c823681130064044402b80d200aa087c069021d10e60348b34886f0064285410b8032042a219c06912c510c6034896483bf01a40ef428b80d20a2a217c0690bd110ae034842a872301a41c8435d80320d72054c0190151109e034890c883f01a4a5e441580325282209c0190a6d102e00c8bc887fb006474443f980321e9a1fbc0690a750f9e03488ba87bf006424a436f80d20dba1eec01928450f6e00c90ee8793006448e43c780321cba1e2c06915690f060348e8e83cb01a40f243b7803237c21cdc06927050e2603492b6870301a449f437f80d2256a1bbc06921f10d9600c8f6486970064648432f803229520e7c069039d0c9e00c88f2864300644744175803205d2187c01911c10c2603487ae85e700642fb42ef80d22ed206ec06901b90b8e0348430857f01a44a7402d803200b215cc06912950a860348958853301a449e429180d2253213dc06912e909e6034897284bb01a44a9423d80d225f2117c069128908460348942841f01a44bc41fb80d225ea0dbc06912bd0646034894682e301a44bb40cd931e033438041698cfe54fc1b141579e0e0864818413f9a6e035c09f8d8b0736353209fd45b027d04a66d1831a82234e04079400d8fae00349a640b38032044431f891d0165040e29083b702cd03de034817081d3006409440bf88e62d7a040c74d01a24d548ae828307ed01e630f80790d9215442598257210208447c5407980f212cc12b829326d101e630f855109663cc202cc05900f219a4068861f119a0af4456804d0e921b8c00c80ab22e630a4001862326d244e48f7808103963ac4add85911e620d7c8fa8da481031c8c8c4888480f30164068801b0c3e1d24217890b22ce43e403c817d01020bc202cc61f119a1d2402c87030dfa1e9436884eb05e2174431187490c3e0ffca12855509b5016630f88cd115a01343a4842f0cd20f0c8f780e9003630a40a984b3029a02ac03c82e91316016437984a902ae1a4421a9139142602fc12840598e92006430f91b300b247446f88a3f210a568a074c61f009a03a46f2823f287503d6214911c81d322b400c861f0cd247bc074913901ea46cc02c925f110903d645680e92272187c46690fb095103a64568661078619a48f78269057a03a49c0943b047e03d4a1d804d0c3e180c8d98bcf004e0f2477b8dd51e0a491c76a40f58c3e1bcc76b80f681d3187c1e1804d085e0ba400481691316060c0b64067a27a149c888404d880e187c381804d085e019c03c80e9045e14cc87c80450032207c179828d0f96016c155800f109610bc03c87490c3e50448d992310da603d412b820f2665019e02681fb0322187c21791b300b248c436a92f501ae10a4007933128763e9c081823d051a02ec0568067067206da033c06702a21d7a033d43b1f4e187c301825d25f204ac3558d61113a1604033425d9102044c4258376847b006495b918d03fe44449bc85171ec908be30f86d52365019e1d182da809b333c334804d003219940c8861f23de02ec05691b324621b4c4428623085208bca1d8fa7213a07fc00f8067041e537c19c936904ad08be15585331c6107ee0c880bd2bea47ba0c8c2830bea003c21480e928763e9c0c880e901a250ec21792b7231a07ec39186d3041f5114a1241fb8e92072c87d8e1481d310bc00d80e8834f0e7c7eb8fd5078a35b2095c8ad157607ac1b6812b0d264da40fd8069224e259c0f881d1253e1f043d089c508522b64637834b034e284a095c1eb03f62bbc4e2823d14ca083c18989c5045e04ac56f423d8c3e0d3c6988af0845f47fc153800f0e9a449c30f81510c461af41418ccb05ce17bc62c8dc92195083e3a6954a83f70db434393690d22095a0f5c13b003607aa0dfc06d003624920d3c2831465065e0ed84b10d0a069a0c8c06d233505c630f829902d70ecc14941258c3e2432077c019295d03b627b80b91bdd031644382f0813b03b4767927081230af40df408381da0a8201fc2e310bd006e04880ab007e006c04e88ad0105027603684a2812302ac01f81d300da006c048809d018a0a34425813b0c8e3a5a062c01b13f2020c1438094813b01b40e9842f032247842178079015600fc00d82b3057204ec3d182f30a461c7c02f91110ea20a0c0414091885e01e400d874d0c460234048937902e1024600d81d3085e06443118429072a232401f91cd09e21374055806f085e187c092808d00da22b4b188083093e0a0c077403f83a6) (q (ReplayFast.packedGroup 6 0x345c7ee8d7b1a7a019c6af803d0a7e54840e585bd0b764484371850d1b1600e46c380270afe481c3498ee4839735ec42188450faa1e4c27c875b28ca009c1e18d8a80cf00f429f807d22460484a3182db107a05fc15e8117219e002465f8787227a09a418c806703fd06f67d38026836b14f432287ec834f0b040d341b3814e1b02098c2810e0504760878bc481f70b8c1f690d48023029c008811d014e33dcab98831178a335c05380fa81631d1c8ae8700814f55cc05380b10cca04c444386d5176504c6331865d05e606d417140a781ae199400281310cba198c91880a682e724ec0ce84651f110206040943a826355cc32e8663026206d41d14131aae6198c379874703960c3c342868307aa221c3c481730cba19940d9822b021a16b411d953b295a0ffc0de813106563af4493889a845719940588bb28367199437987470162221c3c481b3037a0cac5d941bd836206ec0de815b130245420b9c6630cca02c43a3957304a608d412a822b137222e41a88173055d08ae11581730689095632e8663036a00aa11ac66514dd05ce3c481cb02e608d41874253aae619941298a570162266c36a8a4a84a71b54ab98665016222e4115c331068e26b20cfc725033d051e30f814683f701b414b41f380da0d2a07ec6b501f9040628c810083d301b460241d584be3b7a0e1c2bd00090196032898e83670414216412184aa04820d6c2bd25dd067e3918360829311cc3db41478642150a0a2d3a9072504965318b648247094c11541018a420d7206fc06d082903562a0912d074a47d2034c62507e9006630f80190a92526406f819f0962067c00c85490c3e047406f80d50b960f1c47d935f20e2035c08094248033049430f82e30032047416684090802101403480df053e048c0cf80210172561c24183ad03e60ee2092c0df00d2092408e81e90c3e067c0d6806904920064092846f1305049630f82e300d209240cf8145075a04920a2c0df02a2187c1718123024e04b41e48d15028a067c09e8069049204740f4905d0216102c0a38ae108121014034829f083e38d20a3c069023a10042028249053e36440a38577067d051e14f811d1361051606f8069049204740f4861f05c6006420482cd09a21004202829f0246067c5858aed03aa120c1d6842316c636845648d911a2a04b41e5840b20a607ec34d8e2680d3100400c861f028a34dc171819f0b96176c1e382650032048c30f837f06ca051c323856f093a07cc034414581be067c2588a1301be04740f4829f0b3e187c50d8a271446289432484052111037e0cf861f01be051c0a482610b96176c0a280d702022e6c1ef41458032067c06f8147028a070c30f8d37040a15bc2b4842681bf067c06f94df09361a24193814881bf00640d980d10b96176c06f41b38366063400c8d368367187c0d98b9b0d81040608e8bb9020106ce0cf86850032048c06b865f0d861d3c69b8fa703660dfa091c19f0246023c145874b05621774092c61f024a243a158c3ab0842104a145c39b011d07ce0968050833f067c0b581f30aa200649668db104ad07ceab9819f8c3e2f1430f83f105c60b3452f40b3839e02ca0b5d573096502ce059828a82030bac047c08f080a0402047c08f003205ac2374101820205ac047808b0c3e163413f8019024644f469b8f3d06fe444405c91f30a4d023e091810102d6187c3a98261178a07cc2ed85ff024a023ca60416b833e0ac408081230b96176c18786bd0e9e07cc0b581251cfe00120b5c19f0202172c2ed830f05621af43a7816a83e7187c0f942b18202187cab981230bb623ec0f9cbc504c209020cfc123033e17fc30f95731789067e00286b5033d0406002861f0202153c2708ef88203048c49083b10c3e040400280d50246248409286c9035b06b441841018202048c166829f003210041f8861f080a102400280d51242049452f848302da033c2184101859a0064200861f0812001406a81012b06561c4f841018c3e243c091842308420b3413e861f20ba0ac400292a5053e100420280d502a204041598a7903e615f46c842b382460fc497282cb01720b5a158c29f0802101400282b11f7607cc4cb84b285630a7c00c84010c3e1014204800501aa369c0138d1903aa34b416e818513390a7e00c840508120a7a112c06d03a60064a0541f3936a27ba07bc02526f1022616684d0800b001430f858d000a152430f80f717364afc0448bc5024a0b8a002c293000a05ae30f8bc4800b006406880f708020894360816b0c3e092413f826104ca00c48498a7914ce24d40f787910faa07cc2ee800483e71b0458a83391bea191c42580031ff632c46c340f78526187c41885dd0c3e2f142a7861f20e203dc0b586470a9e07cc2e583dd1ede1b240e1866f0c3e035c789842683e705ac30f8ef920ba06ccb0c416b82d60ac415b8019056645441c1851b0a46187c83881f2870717740a442b1820a00640ae41b38c3e20c41c1832682d705ac30f81490bb60ac447d8c7d26be06ec0d981c31f724b347388426856317742ed85cb02d6006430f86c1072e0ebc3a983831a1e0c9c9d3827705622a64200833914d10ebe00c90f4872f176c2e583b682d7006430f854f01ae18d40b590710cda457478987892ac20344193838326be1cec6fa8bc4870707e45e2416b8bba03420a4c01901a1) (ReplayFast.packedGroup 6 0x41c0888f0724823bdc76a86e902810446301811106ce3ffa088d2450c4613ca083cffd1e0a3cec92240f3a2e2296a078c37d079a2fea06ac09f1379031e1f9838c817f051c22640b58022263a04bc4c500d1024e4188c57178902267d393cb04f901f60c187830ee2413408c406180de01f2011c3f107e6196c01c800707da0fc429a83ef07e6008c03083e1012602242978149001201b4064887e811300e40038089071e1f5c3c9805f02ee00240a491a71ba9024e01c877f127639ac02382d480c30b8c011c039000e0fb41f8853507de0fcc214800d127614bc0a48009008e0fbc00383f30852003449d803901120fb41f88535221e180c02f838f0fa2445460a850e801701f400383870072002c02381530dae4022005c07d010e003400383870c3e14d401c83e90012008c29887d701aa002a011c009070e08e470480c708e63954125400b801200e41f48007010e022403e800b057a008c69a8395223a148c15b89872af1008e3b987850496008c239811b2431003600383870c3e14d401c808900be3e9c8878047001201841258023030a11cc298800d06a5018601c805f221e011c004861f06ee001c0958133040a1f5c29083eb00c2481c5f7800a80c30af443a8112808310a401c861f010e01f40038387081e010402f8fa7221e011c004806102564a5c1418a1280c30e1c30f85350c0602240118de90126025c9ab81990b26045c59e40418072001c043808900fa0e1c0208009008e054c0a786d720120182044c03d215901860018007070e187c29a803901120e3c22987d11efa445405f901c8083187c043807d000e0454020808900c202d409987d1222a143c05fc3870c3e14d4301912b03150186003803900c24aec1ca83b50ad60e1c11c8dd9287212a480540b580820e1c30f85350c06008c6f480890126025c0cc8117049d025e6e9902e8127404c1de90008113187c301850f26ae062a043c07d000e00e402286d70112180c30f83f3080e14cc043809302a6002428780411276062c2c980be81270e1c00190090a1e24ec0c58465218102261f98039008a1b5c3e582e307ae435438e9175178901f601c819b007200ee29987cb0556016c31182e30b1a0fcc19995752ae607541e24007807200fc01d819b00fa180c77b801904363ff40038249008a1b5c7f88379050647f47b180d704be15747ff8f9b0b2a078c75081e10c523f0c2438ff480fb3bdc00c821b1ffa001c1248093046500ee01f80390076381c299819c807700b401f80f31ffa022477b9553012e00ec05a84e71f3601f427380f31ffa3e6c2ca8ef71c0e00ec0449553121e180c090857505b620f4867833b22c9028e45691ee80fb09a442c859500fa09a411490cf107a1e7c3b880a306aa4bea016c03f007203cc7fe80891dee554c01680931c0e03c40c1800881e300e40238e6b016b00fc0ce409384be3e6c1f984071fe63fe417286ed001212dc7c280b513763fd47e18319096a041c961863f01264d7c227402d807e00e40168e07080e097c7cd80f31ffa3bdc7fc81231f860674049c04500be0fcc0568ff301e20b94004402d807e00e40798ffd01123bdcaa9803b02223fe40c486ed005a2c947f9402d81263bdcaa9819d00be09bc8fd929725d615b418c85610f7200b40238008831304447fc8ef7007603cc7fe80892aa63e6c2ca92b10a562a843b886e30dce09a43c88fff225a067415e956723f5044608880471cd60672088c0091dee00ec0448ffb07de3fcc96887710f222c22079c0891dee3fec20482cd1c0e3e6c01d807d0486070c67d87910ee2028c2048e070312082a044c0f308120222079cef704b23ff206ac1c50a5d00fe01c80f302a600e401f8bdb01e6100c1ff80031e9a044436083ed00920ddc0f983e907b214bc49d86e708ce062c5ef82bd01aa24d421782fe83173d9c77d820d2025019e15e93de807f00e4a3f8bdb1e9a143a01cc0391af600fc2008d88807f34f42d880391af64e3c0338d17007600fc0c58009067a0ffc1f68d6b1b0a35fc163930e831700e46bd818b007235ec17283ed1afd062e1ff8d84807f00fc25c8d8b00ce345c01d85b1271e00e46bd83ff07da351496f8d7e807f00e46bd804f1b164b0401f8d8700ce345c2d8938f19f61e3488a80391af6150437483ed21ae35fa033c039080635ea01fc2bd02be051201cc0390032362201cc387007208ac6c285b11a7a3f740338cb9027d00e61158d851a7a506c12c86ed007200fc5a792991abe0b8430192c7027d00e60e58d3d04b2012c1158d85070e11c423284590316362c0018d8100723e3c0838027017a4334903422b880e08d41f78d7f070e08ac6c58d171a7a019c235943b08220b8a11ac4070456362c68b8cdb0fa20fbc88a8d7f0b260d6a115c3870c86101c69e8067027d072e1c38d3d04b234f40048d7b0396019c9a0813e839734f46bd8009080e12f46c2418b9af603440f4800908e6101c6c240678b62345c03386030316072c2c682670b49072e13782c91789062e301825b03e235ec01e853f03960e3c90387cd0fae1f4415e90cf0ee61ef488a818b1abe09bc5e2836d05c2366c16f8d8b1ad600240829379063208ac96883591afe1bb41f78d84845706241aa8d8519d60fbc6bf418b84b632fc6c7818b018609b40e69204839715ec6c340678b62)))) (q (q (ReplayFast.packedGroup 6 0x22b401e803110fa008c00f936907fe01d40ce84b31b4a358c7c44075807a0ddc006805f0a1201d4011803d006221f400f936907de0ffc312800d274201a471580770506428a03bc377001a017c28480ab07d20af400f91fb2086145c26485150aa212cc97b8da5042e412a01ec0f5003e008c018803d26d2007c01ac3ff006900f600f828d134d00c601180f5004b1a4452980972509008e0068023015600f44c580251b3e00c41438076804b008c055803d003e21f4012812b0e12167c02ac4b3209100960558f4d004900f6006802327420a0c018803d1e9a449c39183ed00fe24ea01ec0230506003404a82a5001e187c9b7840e8063003404a82a5027644c41f48377001e187c9af9375250a3d3402f8e6b085205f406e82888047003479e80b9025610a488e82bd001e187c301802300621aac2078d6105b6227449c891280473cf405c83ed0c1a008c14693e4804734dc006800f0c3e08fc7df859e801701bc0038387001e187c214840f0016008a01ac4b3067100362148055006a02ac01e800d0256015401a800f0c3e188c18d91270d22007c25980f080ab00f400f800d236e4d7c141800f0c3e185c31286231a6e0ddc1f4836f12323164654855111a900d6456801f07ce00d4a6d400d807a007c214800d00aa0bf403480810cde003c36a80f71e15015602a800d0c8622b401e812b003e29e43238bf714b600d48ff80b30cee03cc9704081803e185c3128eb50019015600684291f4e00f4095862300aa044c9c0808080ab185c312800d10e210a47d3803d0256188c00f82fd05f601a470d80552466160202ac00f0c3e0ddc1f48f4d24da4d2a006c4291f4e00f4095862300aa0ffc0068fbb010311142c0400d88523e9c02a88ad001a0ffc01e812b0c46007c0798026801b10a4311801f00de02ac079800c80ab187c38188ad0066488a01ec623007a007c456884b0e92003c30f865b00aa17d414189f1035a00d4438898b010209bc08680ea8103003c30f865b1d9a01041f780cc80ab003c30f801f115a212c32d874900aa185c8f7808104cd01564568749001e187c87981ff23de1b5414a403d8852007c007861f007a0924146884b04ce189430b828300aa020401a804c810310a469b8ecd07d2010457192b480ab00f4141801f051a212c12480551d9a008c0204055a52e07fc009801d01be474a01ec8ad006a263a01bc59f1e79007e456801e804b167c49d401f806a007c01282830169009601b86230e9a109400f80a72445007e01b8025001e187c124801e804b01543118617006e00f4008874d001e187c04d808111160e9c79e859f0506099c21288870dbe485c01282028137004401b86230e9a185c214800f0c3e02e479e83771e9a017c2078c331da50206007861f02f2147408090a30506489a02ac617007a00443a684f700aa14749f24055898a1744062404d9f4e003c30f865b001a01bc038802707020fb41ff80550c1a0e42006c00f00820fbc00640378c4634dc01b803d0c46185c3a683e9096255d476c89bf0d020044026851d1559013627b83fa806f00f430b862308521d34007861f014e221c3578d37072a032c1bb83e902a600dcaba89c9110e029c3a6800f0dbe1b6c536832f0c1d00f631180810c461b043118617007a0fbc1f4874d014e4ecc0268ed9015e4f92026c0a709ed00f601e86230c2e1d348ae8789086a24ea01ec09b009a003c30f86230e9a185c301915d01561e2421a850f11aa14bc0ce803d08ca1bb494c409b8c3e188c26e80b10852026c7d3943a8137188c0268339004101fe82f80b8809b188c30b874d03661b048ae93810f1202041f4804d08fe4f7c04d4055807e01bc56a404d8c460124757920f09d500d600781be806701b400781a2803f08fc6f2401b8472001a007c01f006614cc7d8801f06ee006ca73806f010e0a34007945e8067007c1bb801b29ce0a34124800f00de55fc043803326d1006e00d801e8067007c15584031b4a100c203801f0a6601bc043819d02e60b4c5a7401f801e00ccaeb801f080650ec31180330c3e47bc137803526d20154026948e80ab07ac89c404d803e50ec8f7804d006500d600f8403287647bc1378623006600d4013804d83ce42a201ac61f00a900ce00f804d006600d42018623085219fc0de943a80c721fc0388390806700cc01ac287003e0e240688c052876562c0ff4033803e0344602861f0c0647bc2018623085250ec01993691f4e09bc44e8d611a5a0b64355401f8806007c1469369003e188c30f943b28921aac2c08d6104be22743018215042e365c02182da803f100c141825f049250eca24803500c6185431080d723f2045c083801f287206540ec4063806a50eca24825f04920464a1d9449004e0a0c026900b0256080201ad43b28920a34141825f009a188c0138035201619bc10080bd20ce0d8a01ac04b28765124146828304be013430f8555006a3c341009111017a050c00e801f025e4e94af480bf028e41ec03f84070c0100d60138249287600e402686030a42148c2b4856d0236007403181fd017a2ab4194935906660fac2038dd1006a044208dc04b03fe02b4050411984c6002408384772899045e7048106822300e430f8ffd1e0a3cec7bb82192066035c81740359f3a2f9c7ff8ef71d4200d408f4107806600e430f86031f76) (ReplayFast.packedGroup 6 0x3540088ad302fe411a03fcb471a6d0186083928101de44e202ac07f020e06dc02a800315a201d418a803d11ea23e406a8abb013e073c038942d158603ac0f8821f0f2e1e54432884d00c2181a075c0eb1765018618a860b07161c442f085e3036a1a8a02acad1157601d400f812b016606dc03f8071007a26f4a618a3100aa0e6403082c3153a4e7401e8071079e1f843f587e70fca1ed440387990efa219442680e501c2501c30381b903561c4435484811596191c9af829d03e20594448821c80c30e6401e807f15064e74904806080ab04ac05981b700ea00f4a168ac3298628c406d89bd003e0af403f957f21aa0f4c05580df016a2b341f180551506517c9ce867b00e20184276886710d221943bd87e90f32211c07084bf044203cca034055a742294c08d8acb252a129402a412b803e04ac098c1d300da03bc1f4843905e204bea5480e68257074c03680192502493c091cfb1021314cc084412196222d3a08fc01f2b26008a08ec8591f51046e1ba925303f228b2084cb470045024e1248d13001f092400f800f0d2655fc04982930212031c69b410984e2054c65481bb0362092406380e702120c1438d9109003d04669ca85132759040620d8068801f092400f9573001d030e2a6936b01c502261208088801f0924007801e8127031c080403185d6424c001400f818e0924049800f2bea01b404281a506ee0fa40348241286e091443d8529057631d4061400faafe031c6678d372afe0064063824906ee143ca73852f006216d40074085810a2d4a080c24100d1031e063810100323792080c24909cd031e1248107010a2c1c063853301ae00647098de11a71039e17481130005031e124808301c5030e1769579000502ae1f08068810701b4602808301a1021604281e900c5027606d8d1280c7018c20384ce80c7044406180850712027406384070812018c2718f3c80c70464073940f28aa040412c80ab00c615ec6a441199a72018c38240f18bfe036c199408581e205bc04294e7036206ec1e09156822b0ccc03440f183f6034422181db122e0cb2071cfbb05e2000a061c6d50e960c92046d15d01ae5822030c67b062215e43544041827a03c2001c061003e01045179573000501066678a7b00c227c402082bf0bce030c863834101c62124527899d0f422dbc0b791410e32492a001c06113e2333c53d8003148a076c09d91090e36449c13a8341149e2a8c1ab899c80c3018452d800322e20044911808d06910186ab98041057e01840018a7904fe28bc2f380c309fe214c424877b0f4221b2030c2bf039a022c4ce4003857e000c01c807114c9000e5378a6500c20a1408d800280c3018408c800880c301bc003838714ca010408a8477003612c41f4857b00c240c498895c0823701bc003838714ca127c0208a790aee054c004847308ee1a9c43388650f7e211c1e794b5073228bc08d83c3016a382a08dc0b5205104660368119002230f208cca65032e29cc08c8003094200aa08cca65057e054c08bc07100710446ab9957e821f069c35540998af2192a01ac06f010d00c6018809900690436196911e820f092400f410195e216d406e40fba01a0b3c7e240f78462229207ac269004503ce2f091f481e3074c036815a81270924689400b8016024a075c00b0239037e00580fa81bb002c576407b801601ea066c00b0709032e0058b0a8057002c01540c98016043a062c00b086502fe0058a208173002c0ef40b5801610aa058c00b035102ae00594968147002c1fb409b8016524a04bc00b156d020600589c680ff002c55e40798016182203bc00b17d501d600593dc80d3002c1714059801609e2026c00b045d01060058a76807b002c56740358016083a019c00b163d00c600589e0804b333c011c00b1789007e0058830803b0d144c58a0d06760d54501959f1451003e514952704790036064800b8c46008c00f800b001a01bc055801d004a003a00ec023051a00d400680ab00de002c007c3ef00810036005800d050e0a0c011801f001e187c69b90a921ca3efc89c83ff06e500360058023003e003c30f80a31a6e08042068267001a008c69b81ff040200742b68521048e3eac034400b807a028c00f8031007a00cc0058023001e0a1c89c81e5134202640b6403d80160a340118035803e517a018c00b0046007c018828d28bd00c6055800b0046007c012c8ad2271002e01a800b003e00cc0128039001a1d6402c859e804b002c011800f0c3e00c401293fb1a6d00c6007861f081e0deca1d400b803e095c01182490506002c01286170c4a10a4007861f081e50ecac4820103fe4e4c87985170a42004c00e81a107f1009698b8d36804700c400f8fb1004a5124011842904ae294c348828d03d601a409586d300990096012800d0062007c0f5802304ae1a447d8800f047e03d4529806909a204ac0058ad50da6167a012c02301ea007c0128256806b02ac00540318046007c12b84291dc5008e00f80310966008c00f88ad26d210a488e8031006a02ac01e800d0dc60af430f855100ea3d3461491ab224d01d6007861f0c0636941af85971e6100f6371800d057a007c007860307fe12cc03c8da50b2e0d7a01ac031003e22b4214911d26d200d40118031003e12cc09d800d0c3e04c40ae4031804610a488e869100d21b4c529402383d6)) (q (ReplayFast.packedGroup 6 0x12c62c8f0d1a29009600b8151006e01b489e80250cde261c25982051a3a255c91e90ca804b01b40188105211e018401b801700322d1c012806d02a6000c57887fb04c60b4c1aa80811e8101860018153006e16040a8814b00da159401480599e1a1ae489e94d5135603e2020d573005100de02080372afe01e4aba91e6809b0be49324041800600dc06b9092806f054c69b401d88464f2a00bc027002e007436484b10051007600b806d227a054c0018093006e007425892a11a6d007603681531a6e063406b801c806f009c3498028804f024c5094017802e031c509806d227a005c0138041009e054c2c08002804f5354153957e802f010402781530006013400b802701ae051408c83bf006e0b4407d401788ae01340148041009e005c0f4815300da000c00c82a721420adc93295830c7a1704034841d003e103c0578ccf09ed013603681530006024c4c5944b068e55cc503404182a201b43af809d00d1009e0878026806f2eb492082c51dd500ce03681511b1900b63558307005212c434740298066000401680b3004600dc01e8317253e007c014804100b2181425384c2808308b401e80b3062e4a7c3e3877b00321a5404f4029807a00a41088335054100a6321803d01660c5c94f87c70ef61f0c43087b30f2a01d42be801900e2027c3fc8221125a06ac0f882a327fa1e3c37187a5106e449ca37802905ee129c3fe4037807a0c5c2be928f026a129c38888a70195000601b81db005a00cc2be957f0126000403780070526333c781838702a6010c00482df1986469c5a790290f22570403e84f7098e290c70840018002000c01b802d022e08441aa8ccf02e1000601b802d006615f400c957f0126333c03b902f1b0e01c4149849f057209fc0208059052205c42f386e506860004150841904b901060c88299009a1ba40ee4037852600cc18a8003010a04b40938ccf0082076c016957f0126052c259806127423ec488487190e3a01a41e48087262a4a94035827f049a00da043ce5714a50186016957f00c209fc03483c90392021c10092e50a42148c854851701560f948cb83f8810f4fb40ba80ec810b01040ed957f2b16467c030827f00e739b469b406180660c4404989f68083010402fc15305250106149957f006600b418883150006010466783e903b60064049814d00aa442438d91270a66017c0308d132262444413380690a4219d41a6406184fe555202ac12f01c50106049841913ee09fc94b8251134a11040c38407127500b6019802d008255fc0308039011601b4049857d00320fa402a8003010a02fcafa9367144a4de404c405580da05fc02a4061812600b4045806d010a00cc0208a010572344c13481d70afa0c5418895f5000627dc5128b6f22e64a0409d924f0d961c6c1788303060a03fc321829d03e209d429990f1177a1374278816302d6294c1cc83cf0fc21f8c3f587b510761e643be831d0dde087442c80e080ab0af48178009000e021c78180731c210106036806f074100b6019857d2afe007c030817f0032074c036902f017a478470883a1001201bc0168f0326ee01cc80d82bd227e4d9a019c0550066127c0208550806702d400f803300aa127c2a8813d296608b4194849926664ed4395868d011102d60198055012609fc8b940338046344c045803305de28e413d89dd0bce07348ca873d199e2c8a02ac055016a277405b80330af6024c1778a3904f624c449985e700e207348ca80e522661c1c39e87770eea2c8c3f287a1102a0f441e7826d228214fc2ae81f50b2a01a420887ed25f6189c41e87d921a20ea49748479105a2c6c05583ba816f00cc4ee801909ba06041778a3904f644cca6186ed0e722c8c38086d3064502d602a80230116344a02ac0330126032405a8055016e09fc01e917100c2517c83394b2816f024c51140b58126032405a80b704de09cc138957f023e3e2469b815302aa038c0738fb101a50326511827f007a074413d40b5812602dc137827304e215ec01e811f0e8a0dc4147885515661f0c3e3827b0bc20cdc19887950ef601c411091f5013d01562bd80b500aa02de13f8a22816b1d141b8888d0f8609ec57e879500e2495c12040b1816e5132030c01f056a00f41898003044a01840918130813f01c4070405d98ae0d8a01ec1b7157600f406a81cf00aa0044569873d298628c4a168ac300e215ec01580b100ba128456580eb1191017602a80d5007a2aec2bd81b700e2073c0088ad30e7a50b456194c3146200ac058809f0bfe036c00c8db300ba1b02058c1b715760044569803d039e127c05a839921aa02c41e98acd097e206440d880b0ef2211c07290b703561c44464938b159502d624f81b700222b4c0e7803d079e1f843f587e5100e1df442680e5216e06ac388848109622b2a04fc09f01aa01540db8abb00222b4c0e7803d0e7a50b456194c3146205fc07986af016a4f940648301215102d607983c3013e0154333865f01aa06dc55d801115a600ac27281cf007a1cf4a168ac3298628c42ff80db0af601c40838a0b0032059c05a86dd021236da079c05501aa06dc55d801115a600ac272803d039e1cf4a618a3101d602d405880df03822b2c25080d7209103ae06a8055036e2aec0088ad3007a073c39e94c3146250b4561817f020e282c9f2822d01920ca49dd409f80aa) (q (ReplayFast.packedGroup 6 0xa4008803b0046248c30e874f002e431201dc2bd18aa1e2c8678001000e09a401790a9073e3584113889c80730004001803b007d00de1248001000e010c15e803104ce036406b8ee10036008c0209206800b001c0b68037000a00e2021c001000600c401f80d70077010c10a803a8087001c10b8219007100fe00382d3007100ee1638fce8003000431a803b007d000601d8001053600ec17a8002807f0004abe80a7246500ee01d8403000100ee000803f0032344c13482bd004a001c69b816d047e00ea01fc04304fe0004ab98ccf0e66076c884871d0002038c0828047262a00fa023c001004a001c05240438002008c0128007003201fa01fc04f017100ee01b8005007d00de0038217042a359442c8dba800b001c0b68219205e21647d04001800a55fc01d80052ae6007c0008011006e023c5a3826f0006035c003803501c602340258125271a063c8a888a8807700dc001800705c204fa01bc0050002001c01b80d122a200ec007c0d7001e55fa01dc00501ae0004003803701a20bc400c812d2afe55d401780ad168d00de00280d705e200040038493025a05440a58d15022255fc03c8037003e12c40c990e1045a37d42e08277111d00de088957f003e1ae4aba827704de00bc2568042801f0234092927303250016000800f000e00140688037002600ea01bc005003e000401b82e70c6a0004003849319c6076cac581370272442402a871900c601441b54037857a006429a800701a20bc4041800b19be07bc3c887710036029479e816d04de015c903810111390016000827f008e00ec0828013000a0124665822d04ce00dc8474049800600f4003831300720b840ab4047800e011c173815d0002001c0248ee1014a42a400c806901e2099a024c047057a0004003801b014a09d413b81f703f2481c01480690962040c197404780921b0401482bd008d012602482f100160004003804d1dc22ee4067404d85e2002c15e80070036029479e8c55248a42a43c780291b4e20dc349865480930aa4178800b0002001c0248493025a052c0a880a5019e07dc0854049857a2d3c00d4035893e0f0c0304001806a000401180130525000601181110046344c15e82492ae60004023d2070035010e4508266806b00d400380e30046190c8cf81db1cda04fa01dc00305a6133201ac0072b16008a00dc0070161003602380228013013494b4007806a066c024800900de001c01d8107001a0af4021801b169d010e00682bd00de0124003803b003e008c08380470052481a006c0190076008c01a804300da003403240438006012426640098092054c004804305be000a021c3b30076007c0118035057a2d1c0378049000e00ec0838c550f22054c0048043006a01f4297404987d200ec00f8023007a041c0248035042e0824189800300e6011c03b83b30962017c0f68121006a00ec0118077076601c203bc03b0046007c01e8313000601cc02383e9006a023423f927300ea00645a34075aaea0152023c04702a62ec422286d70d8203dc0e3405f84d202140ce403b80be00ec26682d3007700ec0018019009200d40378075000e085c03b9297033609a4042c26f20aa047470e4077809a09fcab98029018e284a026c1db22121c6c38c93c3027600640264075aae600a401d80c7240d00ee00c8049006a55cc014819b00760672024cf4d009101c65a3801e809351fc0128035025201c4ab9802900ea09fc0248077199e2852024c049221e016c0ed827d0e3a442203bc27f2ae600a403b806d1852038a03bc04903b60c246b3898b063e0d5406c800280eb012403881db06120fa41bb80252ae600a4a3f838700de344c045807515e2001c28782170412483c3748f9480eb51fc614853880e3008c83f80de807704a49034035806a00ec3e5853300b60b4c00180710046007c05180f70bfa01cc197890280e700a49b44071807614cc16980932ae6100c0149207033901ae13f805c80c3000c3cd801301c501760119573005228ca02cc00b00423cf2026cd1323f614842c1853304cd00ce66780332b163c448fd95731d1a038a019c01321ea0254689808b0559009606b80c2803b01ec014401581ae55fcab9803d003251b4189800327de0d3c00c946d0626000c18686e3134642e483d400b802a00a4008801d003e008c01280d70d6201e403684f700160064009930301fe449c5a3804b015a230a012c01d0046007c00c8153080e01fa00ec0150052065c0b5401780d234dc1f092e4802b00540888153002601b40a88ccf09ee2bc4013827f138a0d0c552841902f601ca00ac0dd093e007c011803d00da0054059801126d2501406687c515dd0056036805d09ed004e009806d227a009400e85670ade158c00a84230739005625983ab00d1004e036913d004a30bc00a80251a2a01b489e8019002603f40cf84e880270544036905b1a2a1d7c109814b002e000c1339093063e117402684170a4e09bc28d8012802b00540128017003204040348423017a054482d4015804a01a421180328027004c00a8237040d00de12f80a90616056407f402580060094027920f0536424a012c151029601b401b80250aca0164abf4025806e01b400b802500c201ac025815f006101ae00c8b47227a3c743a7802280c3006400b806d227a0da435780a72ace08148e680a11996) (ReplayFast.packedGroup 5 0x300520002001d5730005000600080268007007c000c0052ae6001c0008005000603a4008908c8003001400180072ae603d40008013096200b4006800880030014ab980f5000e000c046915102ba00fc000807901ae063a004c0570016009406b80088017018c0204007800a000c00c83e92ae60424aba8007093e004c007400780060014ab980f507d20234003847f007e014a003c09100050016003957f0006002c24f801307d200140358033001f00d4030400b805255fc0018293056a003a003d57f0052000c003806d0016003e025803d006e0d1c040400b8006001c0098292800f55fc003400982c2011a003d19f0006001403581db0066010a002c007012e00da001c0050076006c00495730016054c735800301ae066c73880c50145002e00a80d7000a002403d803b00f2003c101800b009e00aa007c00f002b00540008004802b005c06b800900222bc4002807b007601e400e800b0406013c00a401d802e003e06b800500360024ab98031003203d48a8800f2aea00bc0568064802f00240089573000a01b407a8019004200347e98f3c800300740004009800a01b4014957f00120a4c667815300b10026014957f00b9001607180d7001255cc07a8005002e008c03a83e90019001607180e70c6a0024ab980f50072017c00c8267000a0fa4084804500990016002801904ce100c004957301ea12c402b80e3014e035c0248041004205a427b8f3c800b0024ab980f5003201440ae847f07d2042400280748013039c01480dd00ce01ac14981db199e179c8848af30e36016c111846f029a00241828055018209ac3d088490136182a02dc1db22121c7407180e70c6a006413380690f960aac02d811480d3076c8848719233e2f04ac5810c80cf00a407180d700bb01cc04d80368087010c69b403580ce044a007c00f00b900b615e8034801b3b8402e4003801a000a000c001005900ce15e82690065004e15e801280c30af4030400984d200240014053857a014a032cb4700b9018e06f805c80bf06bc02e402f80ba00bc00140579bea017202ac26910ad014602e93510005013e0008f0e809b2e4402e404b857a2afa024c0ef0005011e0009240808709a4736404180021aaa01fd27300b900ee09380028073199c001403780023c0a011c26f00b9006e0968002802f08b402e4007862600f2002c01f004608b41968725023d000600c8001000e005c689826901a2039c01880830026190c06b82bd027e09bc002401784920004003803704be02b405d80e70062190c06b938100720af400d813f240e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35599 : (runProg 6 (evenMask 217) (s35599,get4 s35599 0) p35599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h48 h76 h82 h84 h88 h92 h94 h100 h102 h104 h106 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3701,(R Z7652 u92 92),(R u1 Z3 1)⟩,⟨(R Z965 u84 84),(R (R Z5359 u48 48) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6219 u82 82),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2855,Z6943,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z213 1),Z4126,Z7846,(R u1 Z213 1)⟩,⟨(R u88 Z1211 88),(R Z5601 u106 106),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2214,(R Z6492 u92 92),Z2214,Z2214⟩,⟨(R u127 Z3045 127),(R Z7113 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4562 u100 100) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1389 u92 92),(R (R (R Z5839 u48 48) u106 106) u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6699,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3227 u94 94),(R (R Z7234 u82 82) u92 92),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u30 Z687 30),Z5076,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6043,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2678,(R Z6823 u92 92),Z2678,Z2678⟩,⟨Z3417,Z7367,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3742,(R Z7678 u92 92),(R u65 Z26 65)⟩,⟨(R (R u20 Z996 20) u24 24),(R (R Z5412 u48 48) u112 112),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R u104 Z2009 104),Z6272,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u88 Z2903 88),Z7000,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z271 u38 38),Z4186,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1259,Z5662,Z1259,Z1259⟩,⟨Z2244,Z6568,Z2244,Z2244⟩,⟨Z3092,Z7159,Z3092,Z3092⟩⟩,⟨⟨Z484,(R Z4665 u106 106),Z484,Z484⟩,⟨Z1491,(R (R Z5870 u48 48) u112 112),Z1491,Z1491⟩,⟨(R u113 Z2530 113),Z6729,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3252 127),(R Z7264 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z721 u94 94),Z5116,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1786,Z6092,Z1786,Z1786⟩,⟨(R u113 Z2732 113),Z6852,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3536,(R Z7431 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3814,Z7755,(R u1 Z44 1)⟩,⟨Z1071,(R Z5514 u106 106),Z1071,Z1071⟩,⟨Z2108,Z6342,Z2108,Z2108⟩,⟨Z2961,(R Z7037 u82 82),Z2961,Z2961⟩⟩,⟨⟨Z300,Z4340,Z300,Z300⟩,⟨Z1290,(R Z5716 u100 100),Z1290,Z1290⟩,⟨Z2321,Z6611,Z2321,Z2321⟩,⟨(R Z3121 u92 92),(R (R Z7176 u82 82) u92 92),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 Z551 79),Z4757,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u30 Z1509 30),(R Z5981 u92 92),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u49 Z2548 49),(R Z6755 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3269 63),(R Z7291 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z750 79),Z5147,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1826,Z6136,Z1826,Z1826⟩,⟨(R Z2779 u38 38),(R Z6884 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3614,Z7486,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,Z7789,(R u65 Z118 65)⟩,⟨(R u88 Z1106 88),(R Z5545 u100 100),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2145,(R Z6460 u92 92),Z2145,Z2145⟩,⟨Z2998,Z7065,Z2998,Z2998⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4468,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u30 Z1306 30),(R (R Z5771 u100 100) u106 106),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2355,Z6667,Z2355,Z2355⟩,⟨Z3175,(R Z7198 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z4857,(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6015,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),Z6783,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3326,Z7331,Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5190,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1899 102),(R Z6175 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2808 63),(R Z6913 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3652,Z7619,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3718,(R Z7657 u92 92),(R u1 Z8 1)⟩,⟨(R u20 Z972 20),(R Z5366 u106 106),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6224 u82 82),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6973 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z4138,Z7850,(R u65 Z227 65)⟩,⟨(R u88 Z1218 88),(R Z5615 u100 100),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2223,Z6540,Z2223,Z2223⟩,⟨(R u127 Z3056 127),(R Z7117 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4576 u48 48) u100 100) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1396 20),(R Z5846 u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u49 Z2510 49),Z6707,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3233 63),(R Z7248 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u30 Z691 30),Z5083,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1726,(R Z6056 u92 92),Z1726,Z1726⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6827 u92 92),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3465,Z7389,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3749,(R Z7682 u92 92),(R u65 Z31 65)⟩,⟨Z1046,Z5417,Z1046,Z1046⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6282,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u49 Z2920 49),Z7008,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z281,Z4268,Z281,Z281⟩,⟨Z1265,(R (R Z5683 u48 48) u112 112),Z1265,Z1265⟩,⟨(R Z2263 u48 48),Z6580,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3096,Z7163,Z3096,Z3096⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4694 u48 48) u112 112),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1495 u94 94),Z5955,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2534 113),Z6735,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3256 127),(R Z7279 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z730 15),Z5127,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1791,Z6100,Z1791,Z1791⟩,⟨(R u113 Z2743 113),Z6860,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3553,Z7450,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,Z7759,(R u65 Z65 65)⟩,⟨Z1076,Z5521,Z1076,Z1076⟩,⟨(R Z2131 u106 106),Z6412,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2977,(R Z7043 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z318 15),Z4372,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u30 Z1294 30),(R Z5737 u106 106),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2331,Z6619,Z2331,Z2331⟩,⟨(R u63 Z3127 63),(R Z7183 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4785,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u30 Z1513 30),Z5990,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u113 Z2568 113),(R Z6761 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3292 127),Z7297,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z5155 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1833,Z6148,Z1833,Z1833⟩,⟨Z2788,Z6896,Z2788,Z2788⟩,⟨Z3619,(R Z7572 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3864,Z7812,(R u65 Z129 65)⟩,⟨Z1129,(R Z5550 u100 100),Z1129,Z1129⟩,⟨Z2149,(R Z6472 u92 92),Z2149,Z2149⟩,⟨Z3009,Z7080,Z3009,Z3009⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4498 u48 48) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R (R Z1335 u82 82) u92 92) u94 94),(R (R (R Z5775 u48 48) u100 100) u112 112),(R (R (R Z1335 u82 82) u92 92) u94 94),(R (R (R Z1335 u82 82) u92 92) u94 94)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6675,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u30 Z3195 30),(R Z7217 u82 82),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4879 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6020,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),Z6792,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3359,(R Z7337 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5329,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1906 102),(R (R Z6187 u82 82) u92 92),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2820 63),Z6917,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3658,Z7626,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,(R Z7663 u92 92),(R u1 Z18 1)⟩,⟨(R u20 Z979 20),(R (R Z5375 u100 100) u106 106),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1977,(R Z6232 u82 82),Z1977,Z1977⟩,⟨(R u88 Z2889 88),(R Z6979 u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4152 u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z5639 u48 48) u112 112),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2231,Z6552,Z2231,Z2231⟩,⟨(R u127 Z3063 127),Z7133,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4634 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1403 20),(R Z5850 u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2518 49),(R Z6714 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3241 63),(R Z7254 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z706,Z5091,Z706,Z706⟩,⟨Z1736,Z6068,Z1736,Z1736⟩,⟨Z2700,Z6842,Z2700,Z2700⟩,⟨Z3495,Z7393,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3769,(R Z7686 u92 92),(R u1 Z36 1)⟩,⟨Z1053,(R (R Z5460 u48 48) u112 112),Z1053,Z1053⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z6291,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u113 Z2943 113),Z7028,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z287,(R Z4288 u106 106),Z287,Z287⟩,⟨Z1274,(R (R Z5702 u48 48) u112 112),Z1274,Z1274⟩,⟨(R u76 Z2278 76),Z6588,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3105,Z7167,Z3105,Z3105⟩⟩,⟨⟨Z512,(R (R Z4713 u48 48) u112 112),Z512,Z512⟩,⟨(R u30 Z1501 30),(R Z5962 u82 82),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u113 Z2540 113),Z6742,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3260 127),(R Z7283 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z742 79),Z5136,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1812 u100 100),Z6108,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2753,Z6875,Z2753,Z2753⟩,⟨Z3561,Z7464,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3830,Z7763,(R Z87 u82 82)⟩,⟨(R u30 Z1084 30),Z5531,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2137,Z6431,Z2137,Z2137⟩,⟨Z2986,(R Z7049 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z334 79),(R Z4396 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1298,(R (R Z5748 u48 48) u112 112),Z1298,Z1298⟩,⟨Z2341,Z6627,Z2341,Z2341⟩,⟨(R u127 Z3152 127),(R Z7187 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z604 76),Z4827,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u30 Z1517 30),Z5995,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u113 Z2573 113),Z6769,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3299 127),Z7305,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1844 u40 40),Z6159,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u102 Z2793 102),(R Z6902 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3635,(R Z7576 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3875,Z7836,(R u20 Z160 20)⟩,⟨(R u88 Z1158 88),(R Z5571 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2153,(R Z6479 u92 92),Z2153,Z2153⟩,⟨(R Z3015 u106 106),Z7098,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u88 Z393 88),Z4512,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z5785 u48 48) u100 100) u112 112),(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,⟨(R u102 Z2383 102),Z6683,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3208,(R Z7223 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4894 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1631 u24 24),Z6027,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2645,Z6812,Z2645,Z2645⟩,⟨Z3378,(R Z7341 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z917,(R (R Z5336 u48 48) u112 112),Z917,Z917⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6199 u82 82),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2837 127),Z6928,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3665,(R Z7643 u92 92),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R Z7674 u92 92),(R u65 Z22 65)⟩,⟨(R u20 Z986 20),(R Z5398 u106 106),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z2002 u40 40),Z6256,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2897 104),Z6996,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z261,(R (R Z4173 u48 48) u112 112),Z261,Z261⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5653 u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2238,Z6560,Z2238,Z2238⟩,⟨Z3085,Z7142,Z3085,Z3085⟩⟩,⟨⟨(R Z480 u12 12),(R (R (R Z4657 u48 48) u106 106) u112 112),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1447,(R (R Z5863 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u113 Z2526 113),Z6721,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3248 127),(R Z7260 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z715,(R Z5105 u100 100),Z715,Z715⟩,⟨Z1765,Z6083,Z1765,Z1765⟩,⟨(R u49 Z2719 49),Z6846,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3515,Z7422,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,Z7738,(R u1 Z40 1)⟩,⟨Z1063,(R (R Z5504 u48 48) u112 112),Z1063,Z1063⟩,⟨Z2096,Z6312,Z2096,Z2096⟩,⟨(R u113 Z2953 113),Z7033,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4314,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1286,(R (R Z5710 u100 100) u106 106),Z1286,Z1286⟩,⟨Z2301,Z6599,Z2301,Z2301⟩,⟨Z3114,Z7171,Z3114,Z3114⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4720 u48 48) u112 112),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u30 Z1505 30),Z5967,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u49 Z2544 49),(R Z6749 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3264,(R Z7287 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z746 79),(R Z5141 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1817,(R Z6124 u92 92),Z1817,Z1817⟩,⟨Z2775,Z6880,Z2775,Z2775⟩,⟨Z3601,Z7481,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,Z7768,(R u1 Z104 1)⟩,⟨(R u30 Z1094 30),Z5536,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨Z2141,Z6448,Z2141,Z2141⟩,⟨Z2990,Z7055,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z344 79),Z4426,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1302,(R (R (R Z5764 u48 48) u100 100) u112 112),Z1302,Z1302⟩,⟨Z2345,Z6659,Z2345,Z2345⟩,⟨(R u127 Z3163 127),(R Z7193 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z613 76),(R (R Z4845 u48 48) u112 112),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u30 Z1524 30),Z6007,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u49 Z2597 49),Z6776,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3320,Z7326,Z3320,Z3320⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5183 u48 48) u112 112),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1893 u38 38),Z6168,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2797,(R Z6908 u82 82),Z2797,Z2797⟩,⟨Z3642,Z7596,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3885,Z7841,(R (R Z190 u84 84) u100 100)⟩,⟨Z1167,(R (R Z5582 u48 48) u112 112),Z1167,Z1167⟩,⟨Z2189,(R Z6484 u92 92),Z2189,Z2189⟩,⟨(R u63 Z3024 63),(R Z7108 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z406,(R (R Z4539 u48 48) u112 112),Z406,Z406⟩,⟨Z1366,(R (R Z5824 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2401,Z6691,Z2401,Z2401⟩,⟨Z3220,(R (R Z7229 u82 82) u92 92),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z659 79),Z4901,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6035 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u20 Z2665 20),Z6817,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3395,Z7358,Z3395,Z3395⟩⟩,⟨⟨Z961,Z5350,Z961,Z961⟩,⟨(R u102 Z1958 102),(R Z6211 u82 82),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2847 127),Z6936,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3680,(R Z7648 u92 92),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3703,(R Z7654 u92 92),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),Z5361,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6220 u82 82),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2859,Z6944,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z221 65),Z4128,Z7847,(R u65 Z221 65)⟩,⟨(R u88 Z1212 88),(R (R Z5604 u48 48) u112 112),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2217,Z6535,Z2217,Z2217⟩,⟨(R u127 Z3049 127),(R Z7114 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4564 u100 100) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1390 u92 92),(R Z5841 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6700,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3228 u94 94),(R (R Z7235 u82 82) u92 92),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u30 Z688 30),Z5077,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6051,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2684,(R Z6824 u92 92),Z2684,Z2684⟩,⟨Z3418,Z7375,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3745,(R Z7679 u92 92),(R u65 Z27 65)⟩,⟨Z1023,(R (R Z5413 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u104 Z2010 104),Z6275,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7004,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R Z272 u38 38),Z4254,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1260,(R (R Z5665 u100 100) u106 106),Z1260,Z1260⟩,⟨Z2245,Z6571,Z2245,Z2245⟩,⟨Z3093,Z7160,Z3093,Z3093⟩⟩,⟨⟨(R Z485 u12 12),(R Z4668 u106 106),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1492,(R (R Z5871 u48 48) u112 112),Z1492,Z1492⟩,⟨(R u113 Z2531 113),Z6730,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),(R Z7267 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z722 u94 94),(R Z5120 u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1787,Z6094,Z1787,Z1787⟩,⟨(R u113 Z2733 113),Z6853,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3539,(R Z7432 u92 92),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,Z7756,(R u1 Z45 1)⟩,⟨Z1072,Z5515,Z1072,Z1072⟩,⟨Z2109,Z6344,Z2109,Z2109⟩,⟨Z2965,(R Z7038 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z308 15),Z4348,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1291,(R (R Z5728 u48 48) u112 112),Z1291,Z1291⟩,⟨Z2326,Z6612,Z2326,Z2326⟩,⟨(R Z3122 u92 92),(R Z7178 u82 82),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4764 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u30 Z1510 30),(R Z5982 u92 92),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u49 Z2549 49),(R Z6758 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3271 63),(R Z7292 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5150 u100 100) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1827,Z6139,Z1827,Z1827⟩,⟨Z2781,(R Z6889 u92 92),Z2781,Z2781⟩,⟨Z3616,(R Z7568 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,Z7791,(R u65 Z126 65)⟩,⟨Z1112,(R Z5546 u100 100),Z1112,Z1112⟩,⟨Z2146,(R Z6463 u92 92),Z2146,Z2146⟩,⟨Z3002,Z7067,Z3002,Z3002⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4470,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u30 Z1307 30),(R (R Z5772 u100 100) u106 106),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2358,Z6668,Z2358,Z2358⟩,⟨Z3177,(R Z7199 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z618,Z4858,Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6016,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),Z6784,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3327,(R Z7333 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5192,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1900 102),(R Z6176 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2811 63),(R Z6914 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3653,Z7620,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R Z7658 u92 92),(R u1 Z9 1)⟩,⟨(R u20 Z973 20),(R (R Z5369 u48 48) u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u102 Z1967 102),(R Z6227 u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6976 u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z4142,Z7852,(R u65 Z232 65)⟩,⟨(R u88 Z1222 88),(R (R Z5628 u48 48) u112 112),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2224,Z6547,Z2224,Z2224⟩,⟨(R u127 Z3057 127),Z7128,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4580 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1398,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1398,Z1398⟩,⟨(R u49 Z2511 49),Z6708,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3234 63),(R Z7251 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z693,(R (R Z5084 u48 48) u112 112),Z693,Z693⟩,⟨(R Z1733 u38 38),Z6063,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6828 u92 92),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3488,Z7390,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R Z7683 u92 92),(R u65 Z32 65)⟩,⟨Z1048,Z5418,Z1048,Z1048⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6283,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u49 Z2921 49),Z7023,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z282 102),Z4270,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1267,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1267,Z1267⟩,⟨(R (R Z2264 u12 12) u48 48),Z6583,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3097,Z7164,Z3097,Z3097⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4696 u48 48) u112 112),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R Z1496 u94 94),Z5956,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2535 113),(R Z6736 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3257 127),(R Z7280 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5128 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1808,(R Z6103 u82 82),Z1808,Z1808⟩,⟨(R u113 Z2744 113),Z6870,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3557,Z7451,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,Z7760,(R u65 Z66 65)⟩,⟨(R u30 Z1081 30),(R Z5522 u100 100),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2133 u106 106),Z6415,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2978,(R Z7044 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z320 15),Z4376,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u30 Z1295 30),(R (R Z5739 u48 48) u112 112),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2338,Z6620,Z2338,Z2338⟩,⟨(R u63 Z3128 63),(R Z7184 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4795 u48 48) u112 112),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u30 Z1514 30),Z5991,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u113 Z2569 113),(R Z6762 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3294 127),Z7299,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z5156 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1834,Z6152,Z1834,Z1834⟩,⟨(R u102 Z2789 102),Z6899,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3620,(R Z7573 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,Z7833,(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),(R (R Z5562 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2150,(R Z6474 u92 92),Z2150,Z2150⟩,⟨(R Z3012 u106 106),Z7081,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4500 u48 48) u112 112),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z5779 u48 48) u100 100) u112 112),(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨(R (R Z2372 u38 38) u48 48),Z6676,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u30 Z3196 30),(R Z7218 u82 82),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6022,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6806 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3372,(R Z7338 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5330 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,(R (R Z6188 u82 82) u92 92),Z1923,Z1923⟩,⟨(R u63 Z2821 63),(R Z6920 u92 92),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3660,Z7627,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3729,(R Z7664 u92 92),(R u65 Z19 65)⟩,⟨(R u20 Z980 20),(R (R (R Z5378 u48 48) u100 100) u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1989,(R Z6246 u92 92),Z1989,Z1989⟩,⟨(R u104 Z2891 104),(R Z6980 u92 92),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4162 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R (R Z5643 u48 48) u112 112),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2235,Z6555,Z2235,Z2235⟩,⟨Z3071,Z7134,Z3071,Z3071⟩⟩,⟨⟨Z455,(R (R Z4636 u48 48) u112 112),Z455,Z455⟩,⟨(R u20 Z1405 20),(R (R Z5853 u48 48) u112 112),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2521 49),Z6715,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3242 63),(R Z7255 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z708,Z5102,Z708,Z708⟩,⟨(R Z1737 u38 38),Z6071,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2706 49),Z6843,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3496,Z7395,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3771,(R Z7687 u92 92),(R u1 Z37 1)⟩,⟨Z1057,(R (R (R Z5469 u48 48) u100 100) u112 112),Z1057,Z1057⟩,⟨Z2083,Z6292,Z2083,Z2083⟩,⟨(R u113 Z2946 113),Z7029,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4298 u48 48) u112 112),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1282,(R (R Z5703 u48 48) u112 112),Z1282,Z1282⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6591,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3108,Z7168,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4715 u48 48) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u30 Z1502 30),(R Z5963 u82 82),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2541,Z6745,Z2541,Z2541⟩,⟨(R u127 Z3261 127),(R Z7284 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z743 79),Z5137,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1813 u100 100),Z6112,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2755,Z6876,Z2755,Z2755⟩,⟨Z3575,Z7477,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3831,Z7765,Z88⟩,⟨(R u30 Z1085 30),(R Z5532 u100 100),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2138,Z6436,Z2138,Z2138⟩,⟨Z2987,(R Z7050 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4406 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u30 Z1299 30),(R (R Z5749 u48 48) u112 112),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2342,Z6628,Z2342,Z2342⟩,⟨(R u127 Z3153 127),(R Z7189 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4834 u48 48) u112 112),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u30 Z1518 30),Z5998,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u113 Z2575 113),Z6773,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R Z3316 u112 112),(R Z7320 u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5176 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1871,Z6160,Z1871,Z1871⟩,⟨Z2794,(R Z6904 u82 82),Z2794,Z2794⟩,⟨Z3637,(R Z7577 u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3880,Z7837,(R Z163 u12 12)⟩,⟨(R u88 Z1159 88),(R (R Z5573 u48 48) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2154,(R Z6480 u92 92),Z2154,Z2154⟩,⟨(R Z3016 u106 106),Z7101,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4534,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1341,(R Z5788 u100 100),Z1341,Z1341⟩,⟨Z2384,Z6684,Z2384,Z2384⟩,⟨Z3209,(R Z7224 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4898 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1652 88),Z6028,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2647,Z6813,Z2647,Z2647⟩,⟨Z3380,(R Z7342 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u20 Z922 20),Z5339,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6200 u82 82),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2840 127),Z6929,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3666,(R Z7644 u92 92),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R Z7675 u92 92),(R u65 Z23 65)⟩,⟨(R u20 Z990 20),(R (R (R Z5399 u48 48) u106 106) u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u104 Z2004 104),Z6259,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2898 88),Z6997,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z268,(R (R Z4174 u48 48) u112 112),Z268,Z268⟩,⟨(R u88 (R Z1234 u84 84) 88),(R Z5656 u106 106),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2240,Z6563,Z2240,Z2240⟩,⟨Z3086,Z7144,Z3086,Z3086⟩⟩,⟨⟨(R Z481 u12 12),(R (R (R Z4658 u48 48) u106 106) u112 112),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u30 Z1452 30),(R (R Z5864 u48 48) u112 112),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2527 113),Z6722,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3249 127),(R Z7261 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z5108 u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1770,Z6084,Z1770,Z1770⟩,⟨Z2724,Z6847,Z2724,Z2724⟩,⟨Z3517,(R Z7424 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3808,Z7739,(R u1 Z41 1)⟩,⟨Z1064,Z5510,Z1064,Z1064⟩,⟨Z2102,Z6319,Z2102,Z2102⟩,⟨(R u113 Z2955 113),Z7034,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z292 102),Z4322,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1287,(R (R (R Z5713 u48 48) u100 100) u112 112),Z1287,Z1287⟩,⟨Z2303,Z6600,Z2303,Z2303⟩,⟨Z3118,Z7172,Z3118,Z3118⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4728,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u30 Z1506 30),Z5968,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u49 Z2545 49),(R Z6751 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3265 63),(R Z7288 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z747 79),Z5142,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1820,Z6131,Z1820,Z1820⟩,⟨(R Z2776 u38 38),Z6881,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3602,Z7482,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,Z7783,(R u65 Z115 65)⟩,⟨Z1095,(R (R Z5538 u48 48) u112 112),Z1095,Z1095⟩,⟨Z2142,(R Z6455 u92 92),Z2142,Z2142⟩,⟨Z2991,(R Z7056 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z346 79),(R Z4432 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1303,(R (R Z5768 u100 100) u106 106),Z1303,Z1303⟩,⟨Z2347,Z6660,Z2347,Z2347⟩,⟨(R u127 Z3164 127),(R Z7194 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4846,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R u30 Z1525 30),Z6008,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u49 Z2598 49),Z6777,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3322,Z7327,Z3322,Z3322⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5187 u48 48) u112 112),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1894 u38 38),(R Z6170 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2798 102),(R Z6909 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3644,Z7602,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z194,Z4006,Z7843,Z194⟩,⟨Z1174,(R (R Z5583 u48 48) u112 112),Z1174,Z1174⟩,⟨Z2191,(R Z6487 u92 92),Z2191,Z2191⟩,⟨(R u63 Z3025 63),(R Z7109 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4540 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,(R (R Z5828 u48 48) u112 112),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6692,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3224,(R (R Z7230 u82 82) u92 92),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z660 79),Z4902,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6036 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u20 Z2666 20),(R Z6819 u92 92),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3397,Z7359,Z3397,Z3397⟩⟩,⟨⟨Z962,Z5352,Z962,Z962⟩,⟨(R u102 Z1959 102),(R Z6212 u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2849 127),Z6937,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3683,(R Z7649 u92 92),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3704,(R Z7655 u92 92),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),Z5362,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z6222 u82 82),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z2881 u24 24),Z6970,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z225 65),Z4130,Z7848,(R u65 Z225 65)⟩,⟨(R u88 Z1216 88),Z5606,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2218,Z6536,Z2218,Z2218⟩,⟨(R u127 Z3050 127),(R Z7115 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4568 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1392 u92 92),(R (R (R Z5843 u48 48) u106 106) u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6703,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3229 u94 94),(R (R Z7236 u82 82) u92 92),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z689,(R Z5078 u100 100),Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6052,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2694 u100 100),(R Z6825 u92 92),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3420,Z7385,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3746,(R Z7680 u92 92),(R u65 Z28 65)⟩,⟨Z1025,(R (R Z5414 u48 48) u112 112),Z1025,Z1025⟩,⟨(R u104 Z2013 104),Z6279,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7006,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z273 u38 38),Z4260,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1262,(R (R (R Z5668 u48 48) u100 100) u112 112),Z1262,Z1262⟩,⟨Z2250,Z6572,Z2250,Z2250⟩,⟨Z3094,Z7161,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4680 u48 48) u112 112),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1493,Z5882,Z1493,Z1493⟩,⟨(R u113 Z2532 113),(R Z6731 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3254 127),(R Z7271 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5123 u48 48) u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1788,Z6095,Z1788,Z1788⟩,⟨(R u113 Z2738 113),Z6854,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3540,(R Z7433 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3817,Z7757,(R u65 Z62 65)⟩,⟨Z1074,(R (R Z5517 u48 48) u112 112),Z1074,Z1074⟩,⟨Z2122,(R Z6404 u92 92),Z2122,Z2122⟩,⟨Z2969,(R Z7040 u82 82),Z2969,Z2969⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4356 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1292,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1292,Z1292⟩,⟨Z2327,Z6615,Z2327,Z2327⟩,⟨(R Z3123 u92 92),(R Z7180 u82 82),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u79 Z556 79),Z4765,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u30 Z1511 30),(R Z5983 u92 92),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u49 Z2550 49),(R Z6759 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3273 63),Z7294,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5153 u48 48) u100 100) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1828,Z6140,Z1828,Z1828⟩,⟨Z2783,Z6891,Z2783,Z2783⟩,⟨Z3617,(R Z7569 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3862,Z7794,(R u65 Z127 65)⟩,⟨(R u88 Z1118 88),(R (R (R Z5547 u48 48) u100 100) u112 112),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2147,(R Z6464 u92 92),Z2147,Z2147⟩,⟨Z3004,(R Z7070 u92 92),Z3004,Z3004⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4476 u100 100),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1308,(R (R Z5773 u100 100) u106 106),Z1308,Z1308⟩,⟨Z2367,Z6671,Z2367,Z2367⟩,⟨(R u30 Z3186 30),(R Z7200 u82 82),(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4861 u100 100) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6018,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),Z6790,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3351,(R Z7334 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5327,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1901 102),(R Z6184 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2814 63),(R Z6915 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3654,Z7623,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R Z7659 u92 92),(R u1 Z12 1)⟩,⟨(R u20 Z974 20),Z5371,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u102 Z1968 102),(R Z6228 u82 82),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6977 u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z233 65),Z4144,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1223 88),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2229,Z6548,Z2229,Z2229⟩,⟨(R u127 Z3061 127),Z7131,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4584 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1399 20),(R (R (R Z5848 u48 48) u106 106) u112 112),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2514 49),Z6711,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3235 63),(R Z7252 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z702,Z5086,Z702,Z702⟩,⟨(R Z1734 u38 38),Z6064,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6839,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3491,Z7391,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R Z7684 u92 92),(R u65 Z34 65)⟩,⟨Z1051,Z5420,Z1051,Z1051⟩,⟨(R u104 Z2066 104),Z6287,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2932 49),Z7026,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4274 u100 100),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1268,(R Z5692 u106 106),Z1268,Z1268⟩,⟨(R (R Z2265 u12 12) u48 48),Z6584,(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨Z3099,Z7165,Z3099,Z3099⟩⟩,⟨⟨(R u76 Z499 76),Z4700,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1497 u94 94),Z5959,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2537 113),Z6738,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3258 127),(R Z7281 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z5131 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1809,(R Z6104 u82 82),Z1809,Z1809⟩,⟨(R u113 Z2745 113),Z6871,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3559,Z7458,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,Z7761,(R u65 Z68 65)⟩,⟨Z1082,(R Z5525 u106 106),Z1082,Z1082⟩,⟨(R Z2134 u106 106),Z6419,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2981,(R Z7047 u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z328 79),Z4378,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1296,(R (R Z5743 u48 48) u112 112),Z1296,Z1296⟩,⟨Z2339,Z6623,Z2339,Z2339⟩,⟨(R u63 Z3140 63),(R Z7185 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4809 u48 48) u112 112),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u30 Z1515 30),Z5992,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u113 Z2570 113),(R Z6763 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3295 127),Z7301,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5168 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1838,Z6155,Z1838,Z1838⟩,⟨Z2790,Z6900,Z2790,Z2790⟩,⟨Z3632,(R Z7574 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z139,Z3868,Z7834,Z139⟩,⟨(R Z1154 u24 24),(R Z5567 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2151,(R Z6475 u92 92),Z2151,Z2151⟩,⟨Z3013,(R Z7095 u92 92),Z3013,Z3013⟩⟩,⟨⟨(R u88 Z391 88),Z4504,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R (R Z5783 u48 48) u100 100) u112 112),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R Z2373 u38 38),Z6679,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u30 Z3197 30),(R Z7221 u82 82),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4887 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1606,Z6023,Z1606,Z1606⟩,⟨(R u113 Z2635 113),Z6808,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3375,(R Z7339 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u20 Z875 20),Z5332,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6195 u82 82),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2826 63),Z6922,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3661,Z7631,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R Z7665 u92 92),(R u65 Z20 65)⟩,⟨(R u20 Z984 20),(R Z5381 u100 100),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1990,(R Z6248 u92 92),Z1990,Z1990⟩,⟨(R u88 Z2892 88),Z6992,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z244,(R Z4164 u106 106),Z244,Z244⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5648 u48 48) u112 112),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2236,Z6556,Z2236,Z2236⟩,⟨Z3073,Z7135,Z3073,Z3073⟩⟩,⟨⟨Z459,(R Z4650 u106 106),Z459,Z459⟩,⟨(R u20 Z1409 20),(R (R Z5858 u48 48) u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2524 49),Z6716,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3244 63),(R Z7256 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z710,Z5103,Z710,Z710⟩,⟨(R u102 Z1757 102),Z6079,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2707 49),Z6844,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3510,Z7396,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,Z7736,(R u1 Z38 1)⟩,⟨Z1058,(R (R Z5484 u48 48) u112 112),Z1058,Z1058⟩,⟨Z2084,(R Z6304 u92 92),Z2084,Z2084⟩,⟨(R u113 Z2947 113),Z7031,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4300 u48 48) u112 112),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1283,(R (R Z5704 u48 48) u112 112),Z1283,Z1283⟩,⟨Z2295,Z6595,Z2295,Z2295⟩,⟨Z3109,Z7169,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4716 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u30 Z1503 30),(R Z5964 u82 82),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u49 Z2542 49),Z6747,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3262 127),(R Z7285 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5138 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1814 u100 100),Z6120,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2768,Z6877,Z2768,Z2768⟩,⟨Z3589,Z7479,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3832,Z7766,(R u1 Z92 1)⟩,⟨Z1086,Z5534,Z1086,Z1086⟩,⟨Z2139,Z6440,Z2139,Z2139⟩,⟨Z2988,(R Z7051 u82 82),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4408 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u30 Z1300 30),Z5750,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2343,Z6655,Z2343,Z2343⟩,⟨(R u127 Z3154 127),(R (R Z7190 u82 82) u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4836,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u30 Z1519 30),Z5999,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2593 u82 82),Z6774,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3317,Z7322,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z786 79),(R Z5177 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1885,Z6163,Z1885,Z1885⟩,⟨(R u102 Z2795 102),(R (R Z6905 u82 82) u92 92),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3639,Z7588,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3881,Z7839,(R u76 Z172 76)⟩,⟨(R u88 Z1161 88),(R (R Z5577 u48 48) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2155,(R Z6482 u92 92),Z2155,Z2155⟩,⟨(R Z3017 u106 106),Z7102,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4537 u48 48) u112 112),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1343,(R Z5817 u106 106),Z1343,Z1343⟩,⟨(R u102 Z2394 102),Z6687,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3214,(R Z7226 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4899 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1655 u92 92) u94 94),Z6031,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨Z2653,Z6814,Z2653,Z2653⟩,⟨Z3392,Z7353,Z3392,Z3392⟩⟩,⟨⟨(R u20 Z923 20),Z5341,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R u102 Z1955 102),(R Z6203 u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2841 127),Z6930,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3668,(R Z7646 u92 92),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R Z7676 u92 92),(R u65 Z24 65)⟩,⟨(R (R u20 Z993 20) u24 24),(R (R Z5404 u48 48) u112 112),(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨(R u104 Z2006 104),Z6263,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u88 Z2900 88),Z6998,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4176 u48 48) u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1235,(R (R Z5659 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2241,Z6564,Z2241,Z2241⟩,⟨Z3087,Z7151,Z3087,Z3087⟩⟩,⟨⟨(R Z482 u12 12),(R (R (R Z4660 u48 48) u106 106) u112 112),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1473,(R (R Z5865 u48 48) u112 112),Z1473,Z1473⟩,⟨(R u113 Z2528 113),Z6727,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3250 127),(R Z7262 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z719,(R (R Z5111 u48 48) u112 112),Z719,Z719⟩,⟨Z1771,Z6087,Z1771,Z1771⟩,⟨(R u113 Z2727 113),Z6848,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3521,(R Z7426 u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3810,Z7740,(R u1 Z42 1)⟩,⟨Z1065,(R Z5511 u100 100),Z1065,Z1065⟩,⟨Z2104,Z6328,Z2104,Z2104⟩,⟨(R u113 Z2956 113),Z7035,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4326,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1288,(R Z5714 u100 100),Z1288,Z1288⟩,⟨Z2318,Z6607,Z2318,Z2318⟩,⟨(R Z3119 u92 92),(R Z7173 u82 82),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4753,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u30 Z1507 30),Z5970,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u49 Z2546 49),(R (R Z6752 u82 82) u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3266 63),(R Z7289 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5144 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1821,Z6132,Z1821,Z1821⟩,⟨(R Z2777 u38 38),Z6882,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3604,Z7484,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3849,Z7787,(R u65 Z116 65)⟩,⟨(R u30 Z1096 30),Z5541,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z2143,(R Z6456 u92 92),Z2143,Z2143⟩,⟨Z2992,Z7058,Z2992,Z2992⟩⟩,⟨⟨Z349,(R (R Z4456 u48 48) u112 112),Z349,Z349⟩,⟨Z1304,(R (R Z5769 u100 100) u106 106),Z1304,Z1304⟩,⟨Z2348,Z6663,Z2348,Z2348⟩,⟨(R u127 Z3165 127),(R Z7196 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4848,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6011,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),Z6778,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3323,Z7328,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5188 u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1896 u38 38),(R Z6171 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2799 102),(R Z6911 u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3645,Z7604,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4036 u48 48) u112 112),Z7844,(R u1 Z200 1)⟩,⟨Z1181,(R (R Z5594 u48 48) u112 112),Z1181,Z1181⟩,⟨Z2210,(R Z6488 u92 92),Z2210,Z2210⟩,⟨(R u63 Z3030 63),(R Z7110 u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4542,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1382,(R (R Z5833 u48 48) u112 112),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6695,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3225 u94 94),(R (R Z7232 u82 82) u92 92),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z669,Z4903,Z669,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6039,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u20 Z2667 20),(R Z6820 u92 92),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3399,Z7360,Z3399,Z3399⟩⟩,⟨⟨Z963,(R Z5353 u100 100),Z963,Z963⟩,⟨(R u102 Z1960 102),(R Z6215 u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2850 127),Z6941,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3686,(R Z7650 u92 92),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,(R Z7656 u92 92),(R u1 Z6 1)⟩,⟨Z969,(R Z5363 u100 100),Z969,Z969⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6223 u82 82),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6972 u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),Z4136,Z7849,(R u65 Z226 65)⟩,⟨(R u88 Z1217 88),(R (R (R Z5613 u48 48) u100 100) u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2219,Z6539,Z2219,Z2219⟩,⟨(R u127 Z3051 127),(R Z7116 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4572 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,(R Z5845 u106 106),Z1393,Z1393⟩,⟨(R u49 Z2509 49),Z6704,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3232 63),(R (R Z7237 u82 82) u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u30 Z690 30),(R Z5081 u106 106),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1712,(R Z6055 u92 92),Z1712,Z1712⟩,⟨(R Z2695 u84 84),(R Z6826 u92 92),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3458,Z7387,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3747,(R Z7681 u92 92),(R u65 Z30 65)⟩,⟨Z1045,Z5415,Z1045,Z1045⟩,⟨Z2029,Z6280,Z2029,Z2029⟩,⟨Z2912,Z7007,Z2912,Z2912⟩⟩,⟨⟨Z276,Z4264,Z276,Z276⟩,⟨Z1264,(R Z5671 u100 100),Z1264,Z1264⟩,⟨Z2256,Z6579,Z2256,Z2256⟩,⟨Z3095,Z7162,Z3095,Z3095⟩⟩,⟨⟨(R u76 Z488 76),Z4684,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1494 u94 94),Z5954,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2533 113),Z6732,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3255 127),(R Z7278 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z728 15),Z5125,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1789,Z6099,Z1789,Z1789⟩,⟨(R u113 Z2739 113),Z6855,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3543,Z7444,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,Z7758,(R u65 Z63 65)⟩,⟨Z1075,Z5518,Z1075,Z1075⟩,⟨(R Z2130 u106 106),Z6411,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2972,(R (R Z7041 u82 82) u92 92),Z2972,Z2972⟩⟩,⟨⟨(R u15 Z315 15),Z4366,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u30 Z1293 30),(R Z5736 u106 106),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2328,Z6616,Z2328,Z2328⟩,⟨Z3124,(R Z7182 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z557 79),Z4767,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u30 Z1512 30),(R Z5984 u92 92),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u49 Z2551 49),(R Z6760 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3291 127),(R Z7295 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5154 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1832,Z6147,Z1832,Z1832⟩,⟨(R u102 Z2787 102),Z6895,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3618,(R Z7570 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,Z7795,(R u65 Z128 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5548 u100 100),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2148,(R Z6471 u92 92),Z2148,Z2148⟩,⟨Z3006,Z7077,Z3006,Z3006⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4488 u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1324,(R Z5774 u100 100),Z1324,Z1324⟩,⟨(R (R Z2369 u38 38) u48 48),Z6672,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3194,(R (R Z7215 u82 82) u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4864 u48 48) u100 100) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6019,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z6791,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3352,(R Z7335 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5328,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1905 102),(R (R Z6186 u82 82) u92 92),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2815 63),(R Z6916 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3656,Z7624,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3725,(R Z7662 u92 92),(R u1 Z15 1)⟩,⟨(R u20 Z978 20),Z5372,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u102 Z1975 102),(R Z6231 u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2886,(R Z6978 u92 92),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z237 65),Z4146,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1224 88),(R Z5636 u106 106),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2230,Z6551,Z2230,Z2230⟩,⟨(R u127 Z3062 127),Z7132,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4588 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1401,Z1401⟩,⟨(R u49 Z2515 49),Z6712,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3238 63),(R Z7253 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z704,Z5087,Z704,Z704⟩,⟨(R Z1735 u38 38),Z6067,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6840,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3493,Z7392,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,Z3765,(R Z7685 u92 92),Z35⟩,⟨Z1052,(R (R Z5427 u48 48) u112 112),Z1052,Z1052⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6288,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2940 113),Z7027,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z285,(R Z4276 u100 100),Z285,Z285⟩,⟨Z1273,(R (R Z5694 u48 48) u112 112),Z1273,Z1273⟩,⟨(R (R Z2267 u12 12) u48 48),Z6587,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3100,Z7166,Z3100,Z3100⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4712 u48 48) u112 112),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1499,Z5960,Z1499,Z1499⟩,⟨(R u113 Z2538 113),Z6739,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3259 127),(R Z7282 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5134 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1811,Z6107,Z1811,Z1811⟩,⟨Z2750,Z6873,Z2750,Z2750⟩,⟨Z3560,Z7459,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,Z7762,(R u65 Z70 65)⟩,⟨Z1083,(R (R Z5528 u48 48) u112 112),Z1083,Z1083⟩,⟨Z2135,Z6420,Z2135,Z2135⟩,⟨Z2984,(R Z7048 u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z331 79),(R Z4384 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1297,(R (R Z5747 u48 48) u112 112),Z1297,Z1297⟩,⟨Z2340,Z6624,Z2340,Z2340⟩,⟨(R u127 Z3151 127),(R Z7186 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4822 u48 48) u112 112),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u30 Z1516 30),Z5994,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u113 Z2572 113),(R Z6767 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3297 127),Z7303,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z5173 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1843 u40 40),Z6156,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2792,(R Z6901 u82 82),Z2792,Z2792⟩,⟨Z3633,(R Z7575 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z3874,Z7835,Z141⟩,⟨(R u88 Z1156 88),(R (R (R Z5568 u48 48) u106 106) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2152,(R Z6476 u92 92),Z2152,Z2152⟩,⟨(R Z3014 u106 106),Z7097,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u104 Z392 104),Z4510,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R (R Z5784 u48 48) u100 100) u112 112),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u102 Z2382 102),Z6680,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3198,(R Z7222 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4890 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u30 Z1619 30),Z6024,(R u30 Z1619 30),(R u30 Z1619 30)⟩,⟨(R u113 Z2636 113),Z6809,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3376,(R Z7340 u92 92),Z3376,Z3376⟩⟩,⟨⟨Z889,(R Z5333 u106 106),Z889,Z889⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6196 u82 82),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2834 127),Z6924,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3663,Z7632,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R Z7673 u92 92),(R u65 Z21 65)⟩,⟨(R u20 Z985 20),(R (R Z5393 u48 48) u112 112),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z2001 u40 40),Z6255,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6995,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z247,Z4170,Z247,Z247⟩,⟨(R u88 Z1232 88),(R (R Z5649 u48 48) u112 112),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2237,Z6559,Z2237,Z2237⟩,⟨Z3082,Z7136,Z3082,Z3082⟩⟩,⟨⟨Z478,(R Z4652 u106 106),Z478,Z478⟩,⟨(R u20 Z1412 20),(R (R Z5859 u48 48) u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2525 113),(R Z6719 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3247 63),(R Z7259 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z712,Z5104,Z712,Z712⟩,⟨(R (R Z1762 u100 100) u106 106),Z6080,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2712 49),Z6845,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3512,Z7397,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,Z7737,(R u1 Z39 1)⟩,⟨Z1059,(R (R (R Z5490 u48 48) u106 106) u112 112),Z1059,Z1059⟩,⟨Z2095,Z6311,Z2095,Z2095⟩,⟨(R u113 Z2952 113),Z7032,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z290,Z4312,Z290,Z290⟩,⟨Z1285,Z5707,Z1285,Z1285⟩,⟨Z2300,Z6596,Z2300,Z2300⟩,⟨Z3111,Z7170,Z3111,Z3111⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4718 u48 48) u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u30 Z1504 30),Z5966,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u49 Z2543 49),(R Z6748 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3263 127),(R Z7286 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z745 79),Z5140,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1815 u100 100),(R Z6123 u92 92),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2774 u38 38),Z6878,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3598,Z7480,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3842,Z7767,(R u1 Z103 1)⟩,⟨(R u30 Z1093 30),(R Z5535 u106 106),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2140,Z6444,Z2140,Z2140⟩,⟨Z2989,(R Z7052 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z343 79),Z4420,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u30 Z1301 30),(R (R Z5761 u100 100) u106 106),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2344,Z6656,Z2344,Z2344⟩,⟨(R u127 Z3162 127),(R Z7192 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4838,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨(R u30 Z1520 30),Z6000,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2594,Z6775,Z2594,Z2594⟩,⟨Z3318,Z7324,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5179 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1892 u38 38),Z6164,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2796 102),(R Z6907 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3641,Z7594,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3883,Z7840,(R u76 Z178 76)⟩,⟨(R u88 Z1162 88),(R (R Z5581 u48 48) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2156,(R Z6483 u92 92),Z2156,Z2156⟩,⟨Z3018,Z7106,Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4538 u48 48) u112 112),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1364,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1364,Z1364⟩,⟨(R (R Z2397 u106 106) u112 112),Z6688,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3215,(R (R Z7228 u82 82) u92 92),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4900 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6032,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2664,Z6815,Z2664,Z2664⟩,⟨Z3394,Z7356,Z3394,Z3394⟩⟩,⟨⟨Z960,(R (R Z5348 u48 48) u112 112),Z960,Z960⟩,⟨(R u102 Z1956 102),(R Z6204 u82 82),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2846 127),(R Z6934 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3670,(R Z7647 u92 92),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R Z7677 u92 92),(R u65 Z25 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R Z5408 u48 48) u112 112),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u104 Z2007 104),Z6264,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6999,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R Z270 u38 38),Z4180,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1254,Z5661,Z1254,Z1254⟩,⟨Z2242,Z6567,Z2242,Z2242⟩,⟨Z3091,Z7158,Z3091,Z3091⟩⟩,⟨⟨(R Z483 u12 12),(R Z4664 u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1490,(R (R Z5869 u48 48) u112 112),Z1490,Z1490⟩,⟨(R u113 Z2529 113),Z6728,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3251 127),(R Z7263 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z720 u94 94),Z5114,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1783,Z6091,Z1783,Z1783⟩,⟨(R u113 Z2731 113),Z6851,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3524,(R Z7429 u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,Z7754,(R u1 Z43 1)⟩,⟨Z1070,Z5513,Z1070,Z1070⟩,⟨Z2105,Z6335,Z2105,Z2105⟩,⟨(R u113 Z2958 113),Z7036,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z294,(R Z4332 u100 100),Z294,Z294⟩,⟨(R u30 Z1289 30),(R Z5715 u100 100),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2319,Z6608,Z2319,Z2319⟩,⟨(R Z3120 u92 92),(R Z7175 u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z550 79),Z4756,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u30 Z1508 30),Z5978,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u49 Z2547 49),(R Z6754 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3268 63),(R Z7290 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z749 79),Z5146,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1822,Z6135,Z1822,Z1822⟩,⟨(R Z2778 u38 38),Z6883,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3613,Z7485,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,Z7788,(R u65 Z117 65)⟩,⟨(R u88 Z1105 88),(R (R Z5544 u100 100) u106 106),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2144,(R Z6459 u92 92),Z2144,Z2144⟩,⟨Z2995,Z7062,Z2995,Z2995⟩⟩,⟨⟨Z353,Z4460,Z353,Z353⟩,⟨(R u30 Z1305 30),(R (R (R (R Z5770 u48 48) u100 100) u106 106) u112 112),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2354,Z6664,Z2354,Z2354⟩,⟨(R u127 Z3166 127),(R Z7197 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R (R Z4855 u48 48) u112 112),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6014,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),(R Z6781 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3324,Z7329,Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5189 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,(R Z6172 u82 82),Z1897,Z1897⟩,⟨Z2801,(R Z6912 u82 82),Z2801,Z2801⟩,⟨Z3647,Z7618,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4040,Z7845,(R u1 Z201 1)⟩,⟨(R u88 Z1210 88),(R Z5598 u100 100),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2212,(R Z6491 u92 92),Z2212,Z2212⟩,⟨(R u63 Z3037 63),(R Z7112 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4550,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1388 u92 92),(R (R Z5834 u48 48) u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6696,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3226 u94 94),(R (R Z7233 u82 82) u92 92),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z671,Z5074,Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6042,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2668,(R Z6821 u92 92),Z2668,Z2668⟩,⟨Z3412,Z7361,Z3412,Z3412⟩⟩,⟨⟨(R Z964 u84 84),(R Z5356 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6216 u82 82),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2852 127),Z6942,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3697,(R Z7651 u92 92),Z3697,Z3697⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35599 ok35599)
