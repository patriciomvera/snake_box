import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s35724 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473751) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 1008901980485435408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772377291) (lf 9150566950839874437184) (lf 15772377291) (lf 15772377291)) (node (lf 16040714415) (lf 9002839847275296391180) (lf 16040714415) (lf 16040714415))) (node (node (lf 9597722763) (lf 94568939282476) (lf 9597722763) (lf 9597722763)) (node (lf 7583834157) (lf 8043564128240474112028) (lf 7583834157) (lf 7583834157)) (node (lf 14698602707) (lf 972852292678778888) (lf 14698602707) (lf 14698602707)) (node (lf 141303956283609) (lf 107764085456946) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537312403) (lf 1135001675037114412) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 8043645201829859950636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278219) (lf 882798991828877354) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958111) (lf 7674647266661679644710) (lf 1958111) (lf 1958111))) (node (node (lf 86322065875085) (lf 131952334995528) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 9150548926545760272430) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990851) (lf 7674647250169005228040) (lf 1990851) (lf 1990851)) (node (lf 3162411) (lf 107759388033092) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 129204227498123) (lf 927847081589604368) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535523139655) (lf 1080981565829988424) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662547) (lf 101165002326036) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887652997286160605188) (lf 13086818320) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4094107699) (lf 8265006121918684200988) (lf 4094107699) (lf 4094107699)) (node (lf 14564237461) (lf 882786897200971796) (lf 14564237461) (lf 14564237461)) (node (lf 16846315739) (lf 12348784696) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 1080971124630487086) (lf 14429642887) (lf 14429642887)) (node (lf 4362575931) (lf 9298086849239174463532) (lf 4362575931) (lf 4362575931)) (node (lf 68725987057693) (lf 1098986074036666436) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050849) (lf 936842187156095018) (lf 17249050849) (lf 17249050849))) (node (node (lf 221199) (lf 1080981571400237142) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 8265006136212335362102) (lf 1663171) (lf 1663171)) (node (lf 2023655) (lf 7305793433487435923464) (lf 2023655) (lf 2023655)) (node (lf 3506491) (lf 114356457799760) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000375941) (lf 3260781) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964941) (lf 1008919572671741968) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532717199) (lf 8265123242996786741326) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028069) (lf 7674737328758622568468) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706439) (lf 878296495806578716) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 8855419025868775440412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 14966816828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139105067245757) (lf 118760409858116) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14564139169) (lf 864793393975787578) (lf 14564139169) (lf 14564139169)) (node (lf 4094009373) (lf 7896026214343152943150) (lf 4094009373) (lf 4094009373)) (node (lf 106390194929471084095537232) (lf 115455969452114) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3293443) (lf 9002857885863061717048) (lf 3293443) (lf 3293443))) (node (node (lf 1564815) (lf 1135039060579942512) (lf 1564815) (lf 1564815)) (node (lf 98531217821735768159698950) (lf 9298167919530025418806) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 6789068428839538032652) (lf 1925227) (lf 1925227)) (lf 3211591))) (node (node (node (lf 13356032135) (lf 3506553) (lf 13356032135) (lf 13356032135)) (node (lf 96218744414351) (lf 1135039055815114768) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192721) (lf 8855446081551400173658) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781943) (lf 115459861659686) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 783720904101576748) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 9150368781461153497132) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882121) (lf 14496292952) (lf 66526426882121) (lf 66526426882121)) (node (lf 974959) (lf 134153975529546) (lf 974959) (lf 974959))) (node (node (lf 12550627475) (lf 981890282822516800) (lf 12550627475) (lf 12550627475)) (node (lf 1135012671898730652) (lf 8265006131814288850990) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 827427) (lf 93467615510536) (lf 827427) (lf 827427)) (node (lf 3277077) (lf 7674737350748855124028) (lf 3277077) (lf 3277077))) (node (node (lf 319523) (lf 864785690750451728) (lf 319523) (lf 319523)) (node (lf 48933166948361) (lf 1008911876090298432) (lf 48933166948361) (lf 48933166948361)) (node (lf 13429788191944845590572) (lf 115458116829196) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359055)))) (node (node (node (node (lf 155655) (lf 3211609) (lf 155655) (lf 155655)) (node (lf 1515657) (lf 864791188308672528) (lf 1515657) (lf 1515657)) (node (lf 8634058124478159274122) (lf 9298167925027583557696) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8657969261) (lf 846753703007846412) (lf 8657969261) (lf 8657969261))) (node (node (lf 11476787339) (lf 107212852920336) (lf 11476787339) (lf 11476787339)) (node (lf 1369155862459154448) (lf 9297942725255005323292) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 14698569875) (lf 9396019212) (lf 14698569875) (lf 14698569875)) (node (lf 17249018041) (lf 115460666966066) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537312389) (lf 878304193596047406) (lf 10537312389) (lf 10537312389)) (node (lf 138001394393267) (lf 9298023798844391161900) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608357357961242) (lf 105015977803836) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067577) (lf 9002857875967457067046) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386137229) (lf 138551552344136) (lf 103914386137229) (lf 103914386137229)) (node (lf 869299194305118368) (lf 8855446057362144362542) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852630117) (lf 7453313342881852227592) (lf 7852630117) (lf 7852630117)) (node (lf 3211569) (lf 7748569368537659473990) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (node (lf 129205167022219) (lf 1080969471201902608) (lf 129205167022219) (lf 129205167022219)) (node (lf 100948774286038799349235726) (lf 1117012562409111624) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846315731) (lf 111060607123476) (lf 16846315731) (lf 16846315731))) (node (node (lf 95118293049477) (lf 117660831105040) (lf 95118293049477) (lf 95118293049477)) (node (lf 7852236851) (lf 963856087936204828) (lf 7852236851) (lf 7852236851)) (node (lf 118761350267028) (lf 945837291984273428) (lf 118761350267028) (lf 118761350267028)) (node (lf 16846119099) (lf 108864268189756) (lf 16846119099) (lf 16846119099))) (node (node (lf 14563860629) (lf 864791194952532022) (lf 14563860629) (lf 14563860629)) (node (lf 4094124077) (lf 8265123224305089069100) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 108858027245638) (lf 1826911) (lf 1826911)) (node (lf 17249018049) (lf 7969822200036403380274) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319067) (lf 1008926174237950042) (lf 1319067) (lf 1319067)) (node (lf 1459205866317692932) (lf 927841584031531062) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16040911015) (lf 7969885227341442498568) (lf 16040911015) (lf 16040911015)) (lf 3408193))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 59927477723149) (lf 981902372551442448) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092566125265038) (lf 9150593980134220103758) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135043461982863588) (lf 7748569341049868779540) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1140973577) (lf 878304192388087836) (lf 1140973577) (lf 1140973577)) (node (lf 135801968418983) (lf 9298167905236374257692) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415315) (lf 13289119814) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153060609606975676) (lf 111063962566726) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 972878685320429716) (lf 981891933633462330) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115557187757) (lf 9297978763947629002798) (lf 106115557187757) (lf 106115557187757)) (node (lf 106390194929471083827036192) (lf 134155384815708) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293449) (lf 7674737348549831868472) (lf 3293449) (lf 3293449))) (node (node (lf 2214830097) (lf 864776894657298448) (lf 2214830097) (lf 2214830097)) (node (lf 963883583311200390) (lf 8265006138411358617658) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943819) (lf 7748299120674179547148) (lf 16040943819) (lf 16040943819)) (lf 3342663))) (node (node (node (lf 40133315338245) (lf 3375485) (lf 40133315338245) (lf 40133315338245)) (node (lf 855780147877691534) (lf 7084324429206577840156) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396716473473078722576) (lf 9298276025712291807322) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 66528305946681) (lf 134151559610406) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013723795) (lf 878307491996762156) (lf 12013723795) (lf 12013723795)) (node (lf 1581241) (lf 7600878308063751618604) (lf 1581241) (lf 1581241)) (node (lf 1549304248486510664) (lf 1826908) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2105595) (lf 13959528528) (lf 2105595) (lf 2105595))) (node (node (lf 14698373275) (lf 1080969474624847936) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 927837185985019950) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 107761266884616) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 909830484996472892) (lf 3391773) (lf 3391773))) (node (node (lf 1400995) (lf 981879282806915088) (lf 1400995) (lf 1400995)) (node (lf 12101460473106039095304) (lf 7896134310629814681664) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7584210991) (lf 134149814779916) (lf 7584210991) (lf 7584210991)) (lf 3490127)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 90068884532267570048622626) (lf 1080963973643681808) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 14027366541) (lf 963883575726948424) (lf 14027366541) (lf 14027366541)) (node (lf 17248952529) (lf 936825695555420172) (lf 17248952529) (lf 17248952529))) (node (node (lf 13624500363) (lf 107214061027344) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 7084387479601361141788) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056095482002) (lf 882782499154460684) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056315) (lf 134152364916786) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 107214061240366) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109995) (lf 1008900880974020652) (lf 138001260109995) (lf 138001260109995)) (node (lf 1126021967331868874) (lf 909834883244310596) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8658034801) (lf 7969930279830390702118) (lf 8658034801) (lf 8658034801))) (node (node (lf 846764701413228684) (lf 1080977173353726030) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1153027620231119008) (lf 9298239972726016966702) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876165) (lf 828737104401334280) (lf 1876165) (lf 1876165)) (node (lf 3359031) (lf 7969939304621831503942) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3162467) (lf 1409359877) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 117653516124176) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912858300615) (lf 1135030259721961544) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007157) (lf 9932865556) (lf 2007157) (lf 2007157))) (node (node (lf 774704907278172292) (lf 123158389325840) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7852204053) (lf 1116978477548503068) (lf 7852204053) (lf 7852204053)) (node (lf 134154915709076) (lf 14966636582) (lf 134154915709076) (lf 134154915709076)) (node (lf 68727732019293) (lf 118759872987196) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10805747849) (lf 963877534855512118) (lf 10805747849) (lf 10805747849)) (node (lf 68723570860077) (lf 9150593961442522431532) (lf 68723570860077) (lf 68723570860077)) (node (lf 778319) (lf 945866978798223434) (lf 778319) (lf 778319)) (node (lf 9482761497348356702400) (lf 909824987438334002) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1826977) (lf 1080987066810892384) (lf 1826977) (lf 1826977)) (node (lf 1876165) (lf 1135007169977581622) (lf 1876165) (lf 1876165)) (node (lf 16712081639) (lf 936823495458422792) (lf 16712081639) (lf 16712081639)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 3228021) (lf 9597689991) (lf 9597689991)) (node (lf 11611226252) (lf 1135024762163740688) (lf 11611226252) (lf 11611226252)) (node (lf 62127843434569) (lf 8855419057754612645974) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986667575) (lf 81371108966420) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731785) (lf 963877533110681628) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651826838) (lf 6715398563727063498796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 13556768842) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056891) (lf 13288308806) (lf 1056891) (lf 1056891))) (node (node (lf 1269787) (lf 1135009371618508858) (lf 1269787) (lf 1269787)) (node (lf 139100906021037) (lf 8264979110216524578862) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564909264) (lf 6789032397843495747592) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244301) (lf 7969903268128231079992) (lf 3244301) (lf 3244301))) (node (node (lf 6509830161) (lf 981870486713761808) (lf 6509830161) (lf 6509830161)) (node (lf 44535120453701) (lf 1008908577555415098) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772246187) (lf 93467883945996) (lf 15772246187) (lf 15772246187)) (lf 3457353))) (node (node (node (lf 1188989884648439812) (lf 3539325) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8781505959233624260750) (lf 8855211860285916020764) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16175079633) (lf 9298276037806919712880) (lf 16175079633) (lf 16175079633)) (node (lf 13872496543863466033208) (lf 108863060230186) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14161436819) (lf 963877534184423468) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 9297978762848117375020) (lf 1531963) (lf 1531963)) (node (lf 136904298930391) (lf 16376127604) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105535) (lf 14093746258) (lf 2105535) (lf 2105535))) (node (node (lf 51129237020685) (lf 1135012670153392192) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581247) (lf 1080959575597318190) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 115457848393736) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 972880879779774524) (lf 3440927) (lf 3440927))) (node (node (lf 10847144912192639614982) (lf 1135001672419213328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175328519692063694914) (lf 9150512907644345892928) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194347) (lf 801717705660317708) (lf 16175194347) (lf 16175194347)) (lf 3162451)))) (node (node (node (node (lf 1597573) (lf 3244381) (lf 1597573) (lf 1597573)) (node (lf 96218878664843) (lf 102259413696528) (lf 96218878664843) (lf 96218878664843)) (node (lf 13960298636) (lf 1117005965339246664) (lf 13960298636) (lf 13960298636)) (node (lf 7852679219) (lf 1098955282677727244) (lf 7852679219) (lf 7852679219))) (node (node (lf 24740957921293) (lf 107214866432016) (lf 24740957921293) (lf 24740957921293)) (node (lf 1089973376620322978) (lf 864776895194464284) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16443400389) (lf 12819005460) (lf 16443400389) (lf 16443400389)) (node (lf 16980599027) (lf 111063023042616) (lf 16980599027) (lf 16980599027))) (node (node (lf 1761431) (lf 981880387217866798) (lf 1761431) (lf 1761431)) (node (lf 9224227824150620029082) (lf 7896134299634698403884) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 107758515617860) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969217) (lf 882798991627550762) (lf 8657969217) (lf 8657969217))) (node (node (lf 270359) (lf 981902379597906006) (lf 270359) (lf 270359)) (node (lf 614467) (lf 864791188845625398) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 7674692286165279014920) (lf 7986798663) (lf 7986798663)) (node (lf 3522871) (lf 9002956978249003581520) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 3020251149) (lf 136347495497744) (lf 3020251149) (lf 3020251149)) (node (lf 114912858267791) (lf 8043744299713359953998) (lf 114912858267791) (lf 114912858267791)) (node (lf 13724936103172250681444) (lf 828743701471100948) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301985295) (lf 136352529055760) (lf 5301985295) (lf 5301985295)) (node (lf 30239992635415) (lf 9298086840443081441308) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587159) (lf 14966734898) (lf 48934106587159) (lf 48934106587159)) (node (lf 68726792364093) (lf 108864805060676) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14563844233) (lf 1080971125167358006) (lf 14563844233) (lf 14563844233)) (node (lf 8389140541) (lf 9298276000423524368428) (lf 8389140541) (lf 8389140541)) (node (lf 1827023) (lf 972891875097378896) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 7231970454783723536440) (lf 3219847) (lf 3219847))) (node (node (lf 1826971) (lf 1135030264486920288) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768226848834) (lf 9150548930943806783542) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1974501) (lf 74774039199752) (lf 1974501) (lf 1974501)) (lf 3260741))) (node (node (node (lf 11208351879) (lf 3375481) (lf 11208351879) (lf 11208351879)) (node (lf 3154468903) (lf 1080987063388209168) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434513) (lf 9150593984532266614870) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130743) (lf 107763280150566) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 1080953531236483100) (lf 1204243) (lf 1204243)) (node (lf 8120639543) (lf 7895990184446622285868) (lf 8120639543) (lf 8120639543)) (node (lf 9076798001593970114710) (lf 14966980688) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007735) (lf 115462277578826) (lf 1007735) (lf 1007735))) (node (node (lf 10537361555) (lf 927847087293972544) (lf 10537361555) (lf 10537361555)) (node (lf 139101174472861) (lf 864786790799114286) (lf 139101174472861) (lf 139101174472861)) (node (lf 9445746397715736690848) (lf 630578720796672008) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3440913) (lf 9002947957855609290808) (lf 3440913) (lf 3440913))) (node (node (lf 15100813469) (lf 1134992876326060048) (lf 15100813469) (lf 15100813469)) (node (lf 44535120453641) (lf 8265123232001670463546) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792429613) (lf 107761535320076) (lf 68726792429613) (lf 68726792429613)) (lf 3244363))) (node (node (node (lf 1122437) (lf 3441023) (lf 1122437) (lf 1122437)) (node (lf 4362461201) (lf 7084333436405832597532) (lf 4362461201) (lf 4362461201)) (node (lf 12470512453668972421186) (lf 14966390792) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905775554777) (lf 11409391658) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1946329093) (lf 1080958479508570156) (lf 1946329093) (lf 1946329093)) (node (lf 67623924949019) (lf 9297996777246626889772) (lf 67623924949019) (lf 67623924949019)) (node (lf 1843417) (lf 909818390569893926) (lf 1843417) (lf 1843417)) (node (lf 2056383) (lf 134154915053656) (lf 2056383) (lf 2056383))) (node (node (lf 85837127537679366701088780) (lf 117660831105096) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581121) (lf 8855364992568851546158) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 134149546344456) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 7969885260326791331908) (lf 3211559) (lf 3211559))) (node (node (lf 12282290311) (lf 95662343831568) (lf 12282290311) (lf 12282290311)) (node (lf 99740291233317385788735498) (lf 9150548936441364922432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 7748461250260765179916) (lf 16040943823) (lf 16040943823)) (lf 3293523))))) (node (node (node (node (node (lf 90117) (lf 3490135) (lf 90117) (lf 90117)) (node (lf 12416508041) (lf 1080959575597105168) (lf 12416508041) (lf 12416508041)) (node (lf 14698504331) (lf 9298140903429819285568) (lf 14698504331) (lf 14698504331)) (node (lf 8855513644349823500462) (lf 7674692288364302270476) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403029131) (lf 107214597963811) (lf 10403029131) (lf 10403029131)) (node (lf 7583670289) (lf 8264925057125391384604) (lf 7583670289) (lf 7583670289)) (node (lf 16309215443) (lf 74773166784520) (lf 16309215443) (lf 16309215443)) (node (lf 16712114393) (lf 108863597101106) (lf 16712114393) (lf 16712114393))) (node (node (lf 10537312389) (lf 819750800632234030) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550600218) (lf 8265006130714777223212) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626206978123) (lf 882810542271004722) (lf 67626206978123) (lf 67626206978123)) (node (lf 1958079) (lf 7453313359374526644262) (lf 1958079) (lf 1958079))) (node (node (lf 103914386186381) (lf 131954482479176) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557171361) (lf 9298122879135705120814) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990819) (lf 6936804508817045258248) (lf 1990819) (lf 1990819)) (node (lf 3309867) (lf 1098986069003305028) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 102816082649227) (lf 963875879145439248) (lf 102816082649227) (lf 102816082649227)) (node (lf 61028331806795) (lf 1135024762163740744) (lf 61028331806795) (lf 61028331806795)) (node (lf 16443662515) (lf 103364025614356) (lf 16443662515) (lf 16443662515))) (node (node (lf 95118293049483) (lf 113260637044752) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825623061) (lf 8855301932278463594524) (lf 3825623061) (lf 3825623061)) (node (lf 16443449493) (lf 891794096455729172) (lf 16443449493) (lf 16443449493)) (node (lf 16846315707) (lf 12348915768) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 1116988376039227438) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026797) (lf 8265105209906579554348) (lf 35738222026797) (lf 35738222026797)) (node (lf 1567320846489067610) (lf 1099000917779185732) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 17249050817) (lf 6936804531906789441586) (lf 17249050817) (lf 17249050817))) (node (node (lf 778267) (lf 1117010366271782998) (lf 778267) (lf 778267)) (node (lf 1728707) (lf 8855301946572114755638) (lf 1728707) (lf 1728707)) (node (lf 1892551) (lf 7674728314962298044424) (lf 1892551) (lf 1892551)) (node (lf 3522875) (lf 1098992666073071696) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (node (lf 4094009357) (lf 1080977167783411728) (lf 4094009357) (lf 4094009357)) (node (lf 8781650092566125297862) (lf 8855419053356566134862) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980582645) (lf 7969885233938512265236) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892968591) (lf 783715955829489692) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 9150566931048665137180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 13154902084) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224719037) (lf 13154091076) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14564139145) (lf 878307492936286266) (lf 14564139145) (lf 14564139145)) (node (lf 8389107757) (lf 8264961095818015064110) (lf 8389107757) (lf 8389107757)) (node (lf 106389051217826615441096736) (lf 118753631895640) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3318163) (lf 7305793459875714990136) (lf 3318163) (lf 3318163))) (node (node (lf 1826959) (lf 1135043458626453624) (lf 1826959) (lf 1826959)) (node (lf 127008023109831) (lf 9150666024534118629430) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 7305577262904345001996) (lf 7315742795) (lf 7315742795)) (lf 3227975))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384971431) (lf 1135043453861691408) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396716473473078771784) (lf 9150593986731289870426) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16577650871) (lf 118758396592166) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 878297596391964716) (lf 10403094675) (lf 10403094675)) (node (lf 1515703) (lf 9297942734051098345516) (lf 1515703) (lf 1515703)) (node (lf 66526963769417) (lf 14967046232) (lf 66526963769417) (lf 66526963769417)) (node (lf 974943) (lf 115462680232016) (lf 974943) (lf 974943))) (node (node (lf 14698111123) (lf 981891934036115520) (lf 14698111123) (lf 14698111123)) (node (lf 9298023808194401632412) (lf 8855301942174068244526) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 942183) (lf 97865662087176) (lf 942183) (lf 942183)) (node (lf 3293461) (lf 7969885255928744820796) (lf 3293461) (lf 3293461))) (node (node (lf 352291) (lf 94562832187408) (lf 352291) (lf 352291)) (node (lf 48933703852041) (lf 1080969471201968192) (lf 48933703852041) (lf 48933703852041)) (node (lf 13429788193594314358828) (lf 118756651761676) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3408207)))) (node (node (node (node (lf 155659) (lf 3277145) (lf 155659) (lf 155659)) (node (lf 12349390984) (lf 100060390408208) (lf 12349390984) (lf 12349390984)) (node (lf 14027415749) (lf 9150666030031676768320) (lf 14027415749) (lf 14027415749)) (node (lf 7584194641) (lf 909804096717406220) (lf 7584194641) (lf 7584194641))) (node (node (lf 13624270987) (lf 94568939094032) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 7084369465202851627036) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 14966423564) (lf 16309182611) (lf 16309182611)) (node (lf 141303956054201) (lf 118759201898546) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1237015) (lf 864786796906020910) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 927836086473392172) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357895706) (lf 122608163848252) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067569) (lf 7674737338654227218470) (lf 8658067569) (lf 8658067569))) (node (node (lf 6936696433977169445004) (lf 1008919577168183374) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1153027620231151800) (lf 9150593962542034059310) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 7674674271766769500168) (lf 7315693637) (lf 7315693637)) (node (lf 3244337) (lf 7969930297422576746566) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 1116998268757737488) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100949364644900102929465358) (lf 1135026961187029064) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315699) (lf 114359142055956) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246853) (lf 119857706909712) (lf 10537246853) (lf 10537246853)) (node (lf 7852154901) (lf 981870486714122268) (lf 7852154901) (lf 7852154901)) (node (lf 134154915823764) (lf 81370236551188) (lf 134154915823764) (lf 134154915823764)) (node (lf 9298289549712696230074) (lf 111063291478076) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12416376969) (lf 878307492667850806) (lf 12416376969) (lf 12416376969)) (node (lf 4094124061) (lf 8855419034664868462636) (lf 4094124061) (lf 4094124061)) (node (lf 794719) (lf 108858899685446) (lf 794719) (lf 794719)) (node (lf 17248952545) (lf 7674692309255023198258) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319063) (lf 1008926176385433690) (lf 1319063) (lf 1319063)) (node (lf 11953940559313576148996) (lf 1008906378532159542) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781959) (lf 891787499184635912) (lf 16577781959) (lf 16577781959)) (lf 3440961))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (node (lf 103915460059277) (lf 1008923970718318608) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092016033906830) (lf 9298167932724164952142) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 936830092528189460) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 864780749122306076) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 9150666010240467468316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 13288333382) (lf 135804250415303) (lf 135804250415303)) (node (lf 140754468946108) (lf 114362497499206) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 972878684649324680) (lf 1008908582051905594) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115557187741) (lf 7084387489496965791790) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345441489) (lf 134153237332076) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326217) (lf 891813887463702584) (lf 3326217) (lf 3326217))) (node (node (lf 4362346525) (lf 85766739034128) (lf 4362346525) (lf 4362346525)) (node (lf 1035941177349128326) (lf 8855301948771138011194) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943787) (lf 7969660049559096819724) (lf 16040943787) (lf 16040943787)) (lf 3375433))) (node (node (node (lf 1188959098322862084) (lf 3391869) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1071961176664260774) (lf 774704902646890524) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206735) (lf 9150666047623862812768) (lf 15101206735) (lf 15101206735)) (node (lf 13872528070710259515480) (lf 101166478721066) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14161207443) (lf 94568939323436) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 8264961094718503436332) (lf 16711688377) (lf 16711688377)) (node (lf 15101272279) (lf 1564780) (lf 15101272279) (lf 15101272279)) (node (lf 2105591) (lf 134154378182736) (lf 2105591) (lf 2105591))) (node (node (lf 8043618171440365453450) (lf 1080971125838446656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 963865983540854830) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 108860778528776) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 7969930291925018607676) (lf 3490077) (lf 3490077))) (node (node (lf 1466531) (lf 1008900880973791248) (lf 1466531) (lf 1466531)) (node (lf 12101460473106039078920) (lf 8043708263219759530048) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7449960527) (lf 7674611223571009454092) (lf 7449960527) (lf 7449960527)) (lf 3211601)))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 1116992771199516688) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13960298692) (lf 981897974504865864) (lf 13960298692) (lf 13960298692)) (node (lf 140753663541456) (lf 9002947933666353479692) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7453250302387237781643) (lf 100066497314832) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945163411) (lf 837755297430192156) (lf 133602945163411) (lf 133602945163411)) (node (lf 14564352197) (lf 909804096918732812) (lf 14564352197) (lf 14564352197)) (node (lf 8389615707) (lf 103366441533496) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237139) (lf 927837191689322542) (lf 1237139) (lf 1237139)) (node (lf 138001260109979) (lf 1080958476085690412) (lf 138001260109979) (lf 138001260109979)) (node (lf 999919527894007962) (lf 936856481008582724) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8658034785) (lf 9002947947960004640806) (lf 8658034785) (lf 8658034785))) (node (node (lf 846763051944411276) (lf 1117005968225271886) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1597507) (lf 9298276001523035996206) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 828737105475076104) (lf 16443547845) (lf 16443547845)) (node (lf 3408183) (lf 972886377337913414) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3195235) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 119852807815184) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405666967755) (lf 1117024657037197384) (lf 131405666967755) (lf 131405666967755)) (node (lf 8389566579) (lf 9932996628) (lf 8389566579) (lf 8389566579))) (node (node (lf 1171471) (lf 131952334995472) (lf 1171471) (lf 1171471)) (node (lf 7852236821) (lf 1134992876326420508) (lf 7852236821) (lf 7852236821)) (node (lf 1761367) (lf 12819185706) (lf 1761367) (lf 1761367)) (node (lf 68727329366109) (lf 12617220156) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12416458901) (lf 981891933365026870) (lf 12416458901) (lf 12416458901)) (node (lf 68723570860061) (lf 9298167914032467279916) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 972888576562495562) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 7748569357542543196210) (lf 3162371) (lf 3162371))) (node (node (lf 1269911) (lf 1080987068958376032) (lf 1269911) (lf 1269911)) (node (lf 1613957) (lf 8265069186607118663734) (lf 1613957) (lf 1613957)) (node (lf 1974503) (lf 936823496532164616) (lf 1974503) (lf 1974503)) (lf 3178821))) (node (node (node (lf 10134560903) (lf 3277173) (lf 10134560903) (lf 10134560903)) (node (lf 103365704237196) (lf 1008926169741606928) (lf 103365704237196) (lf 103365704237196)) (node (lf 44535523123217) (lf 9150566962934502342742) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712130803) (lf 97867675353126) (lf 16712130803) (lf 16712130803))) (node (node (lf 5435957257) (lf 981891931620196380) (lf 5435957257) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 6862972516317008347180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 14966931530) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056887) (lf 13288439878) (lf 1056887) (lf 1056887))) (node (node (lf 3959660571) (lf 1135014320964337722) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021021) (lf 8855274920576303972398) (lf 139100906021021) (lf 139100906021021)) (node (lf 1013431976446263456) (lf 6936606350433440595976) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260685) (lf 909828285973217336) (lf 3260685) (lf 3260685))) (node (node (lf 6510092321) (lf 1008892084880637968) (lf 6510092321) (lf 6510092321)) (node (lf 48933166964805) (lf 1080966172667084858) (lf 48933166964805) (lf 48933166964805)) (node (lf 1126030764498567338) (lf 97865930522636) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3490121))) (node (node (node (lf 1188989885118226438) (lf 3359103) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 4362461229) (lf 9150359765465805717532) (lf 4362461229) (lf 4362461229)) (node (lf 131956429430990) (lf 666607518017028104) (lf 131956429430990) (lf 131956429430990)) (node (lf 13872528070710259286072) (lf 111062083518506) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 7748434236364146507923) (lf 981879287706239020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064487979) (lf 7084387488397454164012) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272279) (lf 16375513183) (lf 15101272279) (lf 15101272279)) (node (lf 2056439) (lf 134154512400466) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569877) (lf 1135014321366990912) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564859) (lf 1116988373153153070) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 118756383326216) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 103361341521980) (lf 3490079) (lf 3490079))) (node (node (lf 12282355879) (lf 819750793317302288) (lf 12282355879) (lf 12282355879)) (node (lf 12175256455500754599946) (lf 9298086860234290741312) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194343) (lf 6936804511016068513804) (lf 16175194343) (lf 16175194343)) (lf 3195219)))) (node (node (node (node (lf 1138823) (lf 3277149) (lf 1138823) (lf 1138823)) (node (lf 129204361732267) (lf 1080966172666970128) (lf 129204361732267) (lf 129204361732267)) (node (lf 13557596300) (lf 1135020364117164104) (lf 13557596300) (lf 13557596300)) (node (lf 7718199347) (lf 91269397528596) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887652990688889487364) (lf 105564055535632) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1089971177395601554) (lf 7600923335263932383260) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14161584277) (lf 9932890132) (lf 14161584277) (lf 14161584277)) (node (lf 16980599019) (lf 114361557975096) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 1008901984982138926) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 8265069181109560524844) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057755) (lf 107764958199876) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657838145) (lf 9002893906963499352106) (lf 8657838145) (lf 8657838145))) (node (node (lf 270351) (lf 1008923975214694486) (lf 270351) (lf 270351)) (node (lf 680003) (lf 7600923349557583544374) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 7969840191345168711688) (lf 7986798631) (lf 7986798631)) (node (lf 3359035) (lf 972891874896052304) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3178861) (lf 9463472261) (lf 9463472261)) (node (lf 7315234859) (lf 138546787188752) (lf 7315234859) (lf 7315234859)) (node (lf 131405666967695) (lf 8265105228598277226574) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104933028083) (lf 7674692292762348781588) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222795) (lf 138549404860432) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258023) (lf 8265105201110486532124) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003847) (lf 12819300408) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792889672658288700) (lf 111063828348996) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14564139157) (lf 1116992774085738550) (lf 14564139157) (lf 14564139157)) (node (lf 35738221912093) (lf 6863008546213539004462) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843297) (lf 114355585384528) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 7305757431078695960632) (lf 3227907) (lf 3227907))) (node (node (lf 1237135) (lf 1117024659922944112) (lf 1237135) (lf 1237135)) (node (lf 98530627489893313900199942) (lf 8265123229802647207990) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040037) (lf 1098953083654471688) (lf 2040037) (lf 2040037)) (lf 3293509))) (node (node (node (lf 13355835527) (lf 3424633) (lf 13355835527) (lf 13355835527)) (node (lf 7449468971) (lf 1117015860944044048) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192777) (lf 9298167937122211463254) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880279) (lf 108862791794726) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 1116999920441557020) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 8043564137036567134252) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777753) (lf 14093639762) (lf 1777753) (lf 1777753)) (node (lf 1007727) (lf 118760812511306) (lf 1007727) (lf 1007727))) (node (node (lf 10537361547) (lf 927848738507571264) (lf 10537361547) (lf 10537361547)) (node (lf 139100905906333) (lf 7600923345159537033262) (lf 139100905906333) (lf 139100905906333)) (node (lf 843877) (lf 81372987424776) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 101162318266424) (lf 3457297) (lf 3457297))) (node (node (lf 1581217) (lf 783720896249823248) (lf 1581217) (lf 1581217)) (node (lf 48933166964745) (lf 927847081589669952) (lf 48933166964745) (lf 48933166964745)) (node (lf 13429788193594314408036) (lf 108861046964236) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260747))) (node (node (node (lf 2885787659) (lf 3506559) (lf 2885787659) (lf 2885787659)) (node (lf 7583834159) (lf 783712101901647900) (lf 7583834159) (lf 7583834159)) (node (lf 12470404365078690807826) (lf 882780300131205128) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130777) (lf 134151828045866) (lf 16712130777) (lf 16712130777))) (node (node (lf 1243008891726479364) (lf 1080971124496269356) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 67623924883483) (lf 864785691287486508) (lf 67623924883483) (lf 67623924883483)) (node (lf 2040025) (lf 945847187588923430) (lf 2040025) (lf 2040025)) (node (lf 2023663) (lf 884828) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280084) (lf 119859854393416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575929) (lf 9150512897748741242926) (lf 4362575929) (lf 4362575929)) (node (lf 1990891) (lf 7674593206973476683784) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 909834883042984004) (lf 3227943) (lf 3227943))) (node (node (lf 15503646887) (lf 927837185984806928) (lf 15503646887) (lf 15503646887)) (node (lf 14698537163) (lf 9298122889031309770816) (lf 14698537163) (lf 14698537163)) (node (lf 16040943791) (lf 7969822179145682452492) (lf 16040943791) (lf 16040943791)) (lf 3342675))))) (node (node (node (node (node (lf 155653) (lf 3539287) (lf 155653) (lf 155653)) (node (lf 1515687) (lf 1116988373152940048) (lf 1515687) (lf 1515687)) (node (lf 15772246155) (lf 8855446067257749012544) (lf 15772246155) (lf 15772246155)) (node (lf 1974385) (lf 7969840193544191967244) (lf 1974385) (lf 1974385))) (node (node (lf 11476770955) (lf 105564055560256) (lf 11476770955) (lf 11476770955)) (node (lf 7583834129) (lf 8855220867485170778140) (lf 7583834129) (lf 7583834129)) (node (lf 14430134419) (lf 74774039224328) (lf 14430134419) (lf 14430134419)) (node (lf 16712114361) (lf 111062620389426) (lf 16712114361) (lf 16712114361))) (node (node (lf 1286293) (lf 878301994572759086) (lf 1286293) (lf 1286293)) (node (lf 103916399648939) (lf 8855301941074556616748) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398212635) (lf 1004411580903374904) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445859000902036996286) (lf 7674674288259443916838) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88521223348365) (lf 136350381572168) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197728441) (lf 8855419035764380090414) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 7231952413996934955016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 7674755370644922777670) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 129205167055019) (lf 981890277923356688) (lf 129205167055019) (lf 129205167055019)) (node (lf 61028197556295) (lf 1008926169741606984) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880275) (lf 107762072190996) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537246859) (lf 113262784528400) (lf 10537246859) (lf 10537246859)) (node (lf 7852204083) (lf 9150449837458353291292) (lf 7852204083) (lf 7852204083)) (node (lf 16443285653) (lf 1004411578487455764) (lf 16443285653) (lf 16443285653)) (node (lf 16846250203) (lf 134152767569976) (lf 16846250203) (lf 16846250203))) (node (node (lf 10134659209) (lf 1116999921649516590) (lf 10134659209) (lf 10134659209)) (node (lf 35738222026781) (lf 8855401020266358947884) (lf 35738222026781) (lf 35738222026781)) (node (lf 1567305453124927516) (lf 972886377069330495) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 17249018097) (lf 7305739413381651562546) (lf 17249018097) (lf 17249018097))) (node (node (lf 188431) (lf 1117010368419266646) (lf 188431) (lf 188431)) (node (lf 1613893) (lf 9150449851752004452406) (lf 1613893) (lf 1613893)) (node (lf 1892519) (lf 7969876220142187741192) (lf 1892519) (lf 1892519)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3342701) (lf 13221666949) (lf 13221666949)) (node (lf 7315365933) (lf 1117005965339246608) (lf 7315365933) (lf 7315365933)) (node (lf 8191291231262545068174) (lf 9298140911126400680014) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712114405) (lf 891794096254402580) (lf 16712114405) (lf 16712114405))) (node (node (lf 927837190347636870) (lf 878301993364799516) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 93696104730988573316399126) (lf 8855446047466539712540) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215052822) (lf 13154115652) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140754468946164) (lf 13154222148) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 828750302433935496) (lf 107214866546746) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 8389107741) (lf 8855256906177794457646) (lf 8389107741) (lf 8389107741)) (node (lf 106390194929471084095537184) (lf 118754504335448) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3350935) (lf 882806688208945208) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627507527822) (lf 774704900767711248) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393151111) (lf 864793387868880954) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 7453151215494289850380) (lf 7315742763) (lf 7315742763)) (lf 3260743))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 131403384971407) (lf 6420241642551826022428) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396644407632502259728) (lf 9298167939321234718810) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9150697582724241866934) (lf 11140825126) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013707411) (lf 837764099630121004) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 7084369473998944649260) (lf 16711622839) (lf 16711622839)) (node (lf 12691900407449987498056) (lf 1564764) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 909407) (lf 118761215164496) (lf 909407) (lf 909407))) (node (node (lf 12550627467) (lf 1008911880586788928) (lf 12550627467) (lf 12550627467)) (node (lf 1135011022429847708) (lf 9150449847353957941294) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 942187) (lf 101164197019656) (lf 942187) (lf 942187)) (node (lf 3326229) (lf 891816086486958140) (lf 3326229) (lf 3326229))) (node (node (lf 417827) (lf 927836086473162768) (lf 417827) (lf 417827)) (node (lf 12101460473106039095364) (lf 1116998268757803072) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1957999) (lf 9395994636) (lf 1957999) (lf 1957999)) (lf 3440975)))) (node (node (node (node (lf 286739) (lf 3342681) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 963870381587218448) (lf 1400875) (lf 1400875)) (node (lf 14027415693) (lf 9298239982621621616704) (lf 14027415693) (lf 14027415693)) (node (lf 13577380161132323242064) (lf 7969930265536739541004) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11476885643) (lf 107213926793232) (lf 11476885643) (lf 11476885643)) (node (lf 3959873587) (lf 819740898920677404) (lf 3959873587) (lf 3959873587)) (node (lf 133605361377491) (lf 860285394758287372) (lf 133605361377491) (lf 133605361377491)) (node (lf 16711884985) (lf 11946131506) (lf 16711884985) (lf 16711884985))) (node (node (lf 5838659603) (lf 878307492130979886) (lf 5838659603) (lf 5838659603)) (node (lf 138001394393259) (lf 963864884029227052) (lf 138001394393259) (lf 138001394393259)) (node (lf 120410684874907) (lf 1099000917242314812) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067553) (lf 7969885243834116915238) (lf 8658067553) (lf 8658067553))) (node (node (lf 720662262378037388) (lf 1008919579315667022) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9445602264933595545760) (lf 9298167915131978907694) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852564549) (lf 7748461248061741924360) (lf 7852564549) (lf 7852564549)) (node (lf 3309873) (lf 936857580318883910) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695816810658) (lf 1135012667535654928) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 100949364644900102929432590) (lf 1080987063388209224) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16309182643) (lf 115458653700116) (lf 16309182643) (lf 16309182643))) (node (node (lf 11610988677) (lf 119859854393360) (lf 11610988677) (lf 11610988677)) (node (lf 4094107669) (lf 1008892084880998428) (lf 4094107669) (lf 4094107669)) (node (lf 1098997070428668052) (lf 81371108990996) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2072701) (lf 114361826410556) (lf 2072701) (lf 2072701))) (node (node (lf 14563860617) (lf 107214598111286) (lf 14563860617) (lf 14563860617)) (node (lf 8389107771) (lf 9298140892434703007788) (lf 8389107771) (lf 8389107771)) (node (lf 778331) (lf 1099000917913403462) (lf 778331) (lf 778331)) (node (lf 17248952513) (lf 7674737345251296985138) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319055) (lf 1080983768276009050) (lf 1319055) (lf 1319055)) (node (lf 11953940559313576148996) (lf 1080963973643829302) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 7748569334452799012872) (lf 16577781927) (lf 16577781927)) (lf 3506497))) (node (node (node (lf 4764803079) (lf 3178869) (lf 4764803079) (lf 4764803079)) (node (lf 103365704237196) (lf 1080981565829988368) (lf 103365704237196) (lf 103365704237196)) (node (lf 1712209) (lf 9150666037728258162766) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 936830093601931284) (lf 8121147479) (lf 8121147479))) (node (node (lf 44531361882121) (lf 878307490923020316) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 9298239962830412316700) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 14966898758) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105000128700) (lf 115462009143366) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 972878685320429704) (lf 1008913531397734458) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 139101174472891) (lf 837765193034842158) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709622460577) (lf 134155384815724) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178765) (lf 9002902921859335503928) (lf 3178765) (lf 3178765))) (node (node (lf 6509830173) (lf 927827290380009488) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575395639430) (lf 9150449853951027707962) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250187) (lf 666609717912698892) (lf 16846250187) (lf 16846250187)) (lf 3408201))) (node (node (node (lf 9740205138888510980100) (lf 3416479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1071961176664260750) (lf 8043555121041219354652) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16174948559) (lf 9298240000213807661152) (lf 16174948559) (lf 16174948559)) (node (lf 13872528070710259515448) (lf 103365502009386) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013756563) (lf 107213927022636) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 8855256905078282829868) (lf 16711688377) (lf 16711688377)) (node (lf 16711885015) (lf 884831) (lf 16711885015) (lf 16711885015)) (node (lf 2105583) (lf 118761349382226) (lf 2105583) (lf 2105583))) (node (node (lf 1286173) (lf 1116998271643877440) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 981880382318772270) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 111059801817096) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 936852082760745020) (lf 3522845) (lf 3522845))) (node (node (lf 1368103) (lf 1080958476085461008) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 8265069192104676802624) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 765688908641288204) (lf 7449927759) (lf 7449927759)) (lf 3244369)))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 1204357) (lf 1204357)) (node (lf 90068884532266470469812234) (lf 1135007169977434128) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114362766885004) (lf 1008919572671742024) (lf 114362766885004) (lf 114362766885004)) (node (lf 1990771) (lf 972854491500707852) (lf 1990771) (lf 1990771))) (node (node (lf 1155085) (lf 107214597963792) (lf 1155085) (lf 1155085)) (node (lf 133603213598867) (lf 8855274910680699322396) (lf 133603213598867) (lf 133603213598867)) (node (lf 16443449555) (lf 76972190040076) (lf 16443449555) (lf 16443449555)) (node (lf 8389615675) (lf 107764488110136) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237127) (lf 963865988708352046) (lf 1237127) (lf 1237127)) (node (lf 7010609527555859234970) (lf 1116987273641525292) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1126021967331868826) (lf 945863680263340100) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658034753) (lf 7674692304856976687146) (lf 8658034753) (lf 8658034753))) (node (node (lf 846764701413179532) (lf 1117005970372755534) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 565315) (lf 7084387493895012302902) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 9002839845076273135624) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 108858899660870) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3228003) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 123151745351696) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 1135039055815114824) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389599349) (lf 134150351650836) (lf 8389599349) (lf 8389599349))) (node (node (lf 3154255887) (lf 131954482479120) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 8265069172313467502620) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 14966669354) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329366077) (lf 12617351228) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14563942549) (lf 1008913531129298998) (lf 14563942549) (lf 14563942549)) (node (lf 4362575917) (lf 9150666019036560490540) (lf 4362575917) (lf 4362575917)) (node (lf 1827035) (lf 111057922941002) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 7969930286427460468786) (lf 3187075) (lf 3187075))) (node (node (lf 1269903) (lf 1117015863829921888) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 8265105215404137693238) (lf 1630279) (lf 1630279)) (node (lf 2040039) (lf 9002947931467330224136) (lf 2040039) (lf 2040039)) (lf 3195205))) (node (node (node (lf 11208302727) (lf 3309941) (lf 11208302727) (lf 11208302727)) (node (lf 12617883788) (lf 1117012562409111568) (lf 12617883788) (lf 12617883788)) (node (lf 62128917192783) (lf 9298140915524447191126) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130791) (lf 101166210285606) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436088337) (lf 1008895937198424092) (lf 5436088337) (lf 5436088337)) (node (lf 1515577) (lf 7084333445201925619756) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 13960208464) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056879) (lf 134153707094086) (lf 1056879) (lf 1056879))) (node (node (lf 6107144219) (lf 105564055601216) (lf 6107144219) (lf 6107144219)) (node (lf 106115557073053) (lf 9150422825756193669166) (lf 106115557073053) (lf 106115557073053)) (node (lf 1153045214564909216) (lf 7674476113383164837896) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293453) (lf 9002920936257845018680) (lf 3293453) (lf 3293453))) (node (node (lf 1319069) (lf 1080949679992307728) (lf 1319069) (lf 1319069)) (node (lf 40136939708425) (lf 1116994970222919738) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792478765) (lf 101164465455116) (lf 68726792478765) (lf 68726792478765)) (lf 3162443))) (node (node (node (lf 1188989885118226436) (lf 3383707) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 3154485265) (lf 9297933718055750565916) (lf 3154485265) (lf 3154485265)) (node (lf 1728595) (lf 12818907144) (lf 1728595) (lf 1728595)) (node (lf 13872528070710125068344) (lf 114360618450986) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1220629) (lf 1008900885470511148) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 837764093523214380) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885015) (lf 16376389748) (lf 16711885015) (lf 16711885015)) (node (lf 2056431) (lf 14496268376) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569869) (lf 113260637044808) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564855) (lf 1135002771931070510) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 9127559176) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 7453376426261984362564) (lf 3522847) (lf 3522847))) (node (node (lf 11745419399) (lf 837765192095219728) (lf 11745419399) (lf 11745419399)) (node (lf 12175328513094792527882) (lf 8265105220901695832128) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194319) (lf 7453313345080875483148) (lf 16175194319) (lf 16175194319)) (lf 3227987)))) (node (node (node (node (lf 1204359) (lf 3293533) (lf 1204359) (lf 1204359)) (node (lf 102815948431499) (lf 1116994970222805008) (lf 102815948431499) (lf 102815948431499)) (node (lf 13960249484) (lf 981902372551442504) (lf 13960249484) (lf 13960249484)) (node (lf 16577896691) (lf 93468420816916) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887652997286160605194) (lf 107215269134352) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1089973376418857106) (lf 7896071240443822080028) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16443400341) (lf 14966489108) (lf 16443400341) (lf 16443400341)) (node (lf 16980599003) (lf 115461069619256) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 1008913530592428078) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 8855364991469339918380) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555816989) (lf 107759388057668) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050873) (lf 891806190882308138) (lf 17249050873) (lf 17249050873))) (node (node (lf 778273) (lf 1008923977362178134) (lf 778273) (lf 778273)) (node (lf 1614019) (lf 7896071254737473241142) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 846751502910849032) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 972891875969794128) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3195245) (lf 10000343173) (lf 10000343173)) (node (lf 33538124898317) (lf 963883575726948368) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405532717255) (lf 8855401038958056620110) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712114419) (lf 7969840197942238478356) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892706443) (lf 138551552344080) (lf 13892706443) (lf 13892706443)) (node (lf 93694038668630720082395158) (lf 9298122869240100470812) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 47834326425623) (lf 14966784056) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672121417788) (lf 114362363281476) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12416458889) (lf 1116999922186387510) (lf 12416458889) (lf 12416458889)) (node (lf 68723839311917) (lf 7084369475098456277038) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332555800657) (lf 114356457824336) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260675) (lf 846777891189915704) (lf 3260675) (lf 3260675))) (node (node (lf 1564823) (lf 1117024662070427760) (lf 1564823) (lf 1564823)) (node (lf 98531217785703672605851654) (lf 8855446061760190873654) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040049) (lf 1098953083654602760) (lf 2040049) (lf 2040049)) (lf 3342661))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (node (lf 7449468967) (lf 1135030259721961488) (lf 7449468967) (lf 7449468967)) (node (lf 53331750363153) (lf 9150666042126304673878) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880247) (lf 111061815083046) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 1134996726765027356) (lf 5570207763) (lf 5570207763)) (node (lf 8120705081) (lf 8264925065921484406828) (lf 8120705081) (lf 8120705081)) (node (lf 53332287348809) (lf 14966997074) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007711) (lf 13556744266) (lf 1007711) (lf 1007711))) (node (node (lf 12550643867) (lf 963875884313002048) (lf 12550643867) (lf 12550643867)) (node (lf 864795044787617948) (lf 7896071250339426730030) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 876645) (lf 7453151213295266594824) (lf 876645) (lf 876645)) (node (lf 3490065) (lf 1098979471933538360) (lf 3490065) (lf 3490065))) (node (node (lf 1843361) (lf 819749693805658128) (lf 1843361) (lf 1843361)) (node (lf 48933703852101) (lf 963875879145504832) (lf 48933703852101) (lf 48933703852101)) (node (lf 13429734148749317144620) (lf 111060070252556) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3293515))) (node (node (node (lf 5033271307) (lf 3539327) (lf 5033271307) (lf 5033271307)) (node (lf 7583686673) (lf 7600842270470639566876) (lf 7583686673) (lf 7583686673)) (node (lf 12470512451469747699730) (lf 909801897895477256) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130745) (lf 101167015591986) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537312403) (lf 1116987276527599660) (lf 10537312403) (lf 10537312403)) (node (lf 94902964506261946789871642) (lf 7600923344060025405484) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16711950553) (lf 972868785353195558) (lf 16711950553) (lf 16711950553)) (node (lf 2023647) (lf 16375513180) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280076) (lf 123156241842248) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362543137) (lf 8265105211006091182126) (lf 4362543137) (lf 4362543137)) (node (lf 1925315) (lf 7674611221371986198536) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 9002920942854914785348) (lf 3309863) (lf 3309863))) (node (node (lf 15503515783) (lf 963865983540641808) (lf 15503515783) (lf 15503515783)) (node (lf 15772278987) (lf 8265123235300205346880) (lf 15772278987) (lf 15772278987)) (node (lf 16040911055) (lf 828739303424589836) (lf 16040911055) (lf 16040911055)) (lf 3359063))))) (node (node (node (node (node (lf 90119) (lf 3178841) (lf 90119) (lf 90119)) (node (lf 1368201) (lf 1135002771930857488) (lf 1368201) (lf 1368201)) (node (lf 129206509461643) (lf 9150593972437638709312) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211053) (lf 846753701934104588) (lf 7584211053) (lf 7584211053))) (node (node (lf 13624254603) (lf 89620666875920) (lf 13624254603) (lf 13624254603)) (node (lf 1369155863667130412) (lf 9150368772665060474908) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 16309248211) (lf 12818939916) (lf 16309248211) (lf 16309248211)) (node (lf 17249018073) (lf 114361155321906) (lf 17249018073) (lf 17249018073))) (node (node (lf 1220741) (lf 837765199141748782) (lf 1220741) (lf 1220741)) (node (lf 103916399648923) (lf 9150449846254446313516) (lf 103916399648923) (lf 103916399648923)) (node (lf 50033349713947) (lf 105015977672764) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105473) (lf 7674692302657953431590) (lf 2105473) (lf 2105473))) (node (node (lf 103914654638221) (lf 136352529055816) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197728417) (lf 9298140893534214635566) (lf 141300197728417) (lf 141300197728417)) (node (lf 1876069) (lf 7305739390291907379208) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 7969903275824812474438) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 129204361715851) (lf 1008911876090232848) (lf 129204361715851) (lf 129204361715851)) (node (lf 43435743043599) (lf 1080983764853276744) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880243) (lf 108861583835156) (lf 16577880243) (lf 16577880243))) (node (node (lf 11610988683) (lf 117658683621392) (lf 11610988683) (lf 11610988683)) (node (lf 4094058517) (lf 9298023790048298139676) (lf 4094058517) (lf 4094058517)) (node (lf 134154915823812) (lf 936830092729516052) (lf 134154915823812) (lf 134154915823812)) (node (lf 16846250171) (lf 107764756545596) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416376981) (lf 1135002774548742190) (lf 12416376981) (lf 12416376981)) (node (lf 68723839311931) (lf 9150548925446248644652) (lf 68723839311931) (lf 68723839311931)) (node (lf 1567320846287716380) (lf 972886377539240006) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 17249018081) (lf 7674674294856513683506) (lf 17249018081) (lf 17249018081))) (node (node (lf 86441664369572614215221262) (lf 1135024766928781398) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221259681833026) (lf 9298023804341949300790) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16040911047) (lf 7674737322161552801800) (lf 16040911047) (lf 16040911047)) (lf 3375425))) (node (node (node (lf 882786900221427845) (lf 3285391) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 7315234829) (lf 1135020364117164048) (lf 7315234829) (lf 7315234829)) (node (lf 8781650092566125297806) (lf 8855446074954330406990) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980549861) (lf 7674755343157132083220) (lf 16980549861) (lf 16980549861))) (node (node (lf 9346855575561) (lf 837759151358033948) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669491) (lf 9150593952646429409308) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748167) (lf 14966882372) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153060609606975676) (lf 134153572876356) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 972865490509791368) (lf 963877535123947578) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 68723570745373) (lf 9150404811357684154414) (lf 68723570745373) (lf 68723570745373)) (node (lf 106390194929471084095471648) (lf 7248535644) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3211529) (lf 7453376419664914595896) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 783712100156669968) (lf 1318945) (lf 1318945)) (node (lf 1035945575865442498) (lf 7896071256936496496698) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7181262891) (lf 7674512144379207122956) (lf 7181262891) (lf 7181262891)) (lf 3293511))) (node (node (node (lf 40133315338247) (lf 3219847) (lf 40133315338247) (lf 40133315338247)) (node (lf 131403384938639) (lf 6715389547731715719196) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716465226540187664) (lf 9298239996915272777818) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2039929) (lf 11140956198) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 864785697394393132) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 819749695013699628) (lf 16711622839) (lf 16711622839)) (node (lf 1549291054346977352) (lf 778332) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 115457138689183988937637950) (lf 13959397456) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111115) (lf 1008913531800387648) (lf 14698111115) (lf 14698111115)) (node (lf 1135012671898615964) (lf 9298023799943902789678) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 106994141370981130044981282) (lf 103363220307976) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 7969903270327254335548) (lf 3375389) (lf 3375389))) (node (node (lf 1368227) (lf 963864884028997648) (lf 1368227) (lf 1368227)) (node (lf 12101424440460528091144) (lf 1135012667535720512) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7584211023) (lf 9396125708) (lf 7584211023) (lf 7584211023)) (lf 3457359)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438747504683) (lf 1008906378532012048) (lf 32438747504683) (lf 32438747504683)) (node (lf 13624713357) (lf 9298276011418640646208) (lf 13624713357) (lf 13624713357)) (node (lf 16175194321) (lf 936825694481678348) (lf 16175194321) (lf 16175194321))) (node (node (lf 13624369291) (lf 95668450738192) (lf 13624369291) (lf 13624369291)) (node (lf 102816619585683) (lf 8264961085922410414108) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605092909203) (lf 860290892316508172) (lf 133605092909203) (lf 133605092909203)) (node (lf 9445854497302812229816) (lf 11946262578) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3691175943) (lf 95668450951214) (lf 3691175943) (lf 3691175943)) (node (lf 102816351084699) (lf 981879282807144492) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407790235) (lf 891820484734795844) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658067521) (lf 7748569350945473429542) (lf 8658067521) (lf 8658067521))) (node (node (lf 846764701413228692) (lf 1080977171206242382) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1153027620231151776) (lf 9150666020136072118318) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 2007269) (lf 7969822176946659196936) (lf 2007269) (lf 2007269)) (node (lf 3326257) (lf 9002947965552190685254) (lf 3326257) (lf 3326257)))) (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 113254932742160) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100949364644899552838074382) (lf 1117015860944044104) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224480056519836713138) (lf 118757188632596) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11611119757) (lf 123156241842192) (lf 11611119757) (lf 11611119757)) (node (lf 7852236857) (lf 1080949679992668188) (lf 7852236857) (lf 7852236857)) (node (lf 134154513055892) (lf 12819152934) (lf 134154513055892) (lf 134154513055892)) (node (lf 68727732084845) (lf 115461338054716) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14564139159) (lf 927848737836482614) (lf 14564139159) (lf 14564139159)) (node (lf 33539064438813) (lf 8855446056262632734764) (lf 33539064438813) (lf 33539064438813)) (node (lf 778327) (lf 936859779543466058) (lf 778327) (lf 778327)) (node (lf 17248821441) (lf 891810588928819250) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564833) (lf 1135026965952036954) (lf 1564833) (lf 1564833)) (node (lf 1459221259480481796) (lf 1116992771199664182) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15503777959) (lf 7969930263337716285448) (lf 15503777959) (lf 15503777959)) (lf 3522881))) (node (node (node (lf 4765048839) (lf 3195253) (lf 4765048839) (lf 4765048839)) (node (lf 12617883818) (lf 1117010363385823248) (lf 12617883818) (lf 12617883818)) (node (lf 53331750412361) (lf 8265123247394833252438) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147447) (lf 972858889547218964) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957261) (lf 107212853280796) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 9298275991627431346204) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 13557555274) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754468896956) (lf 118760544075846) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 972878685320413320) (lf 1080966176089964602) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 103916399599773) (lf 7896044228741662457902) (lf 103916399599773) (lf 103916399599773)) (node (lf 141302345441441) (lf 76974940848136) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195149) (lf 7748542339243313807416) (lf 3195149) (lf 3195149))) (node (node (lf 4362346513) (lf 963856087935844368) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 9298023806540972556346) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 91268860657676) (lf 16846250155) (lf 16846250155)) (lf 3424585))) (node (node (node (lf 9740205138888510980100) (lf 3506557) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1071961176664227982) (lf 8264916049926136627228) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132506252353743) (lf 9298276029010826690656) (lf 132506252353743) (lf 132506252353743)) (node (lf 113643749955258445950812216) (lf 107763548586026) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161240211) (lf 927836092177694764) (lf 14161240211) (lf 14161240211)) (node (lf 2039993) (lf 9150404810258172526636) (lf 2039993) (lf 2039993)) (node (lf 1777879) (lf 1826924) (lf 1777879) (lf 1777879)) (node (lf 2105567) (lf 14093615186) (lf 2105567) (lf 2105567))) (node (node (lf 33537050976269) (lf 1116999922857476160) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 1008901980485648430) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 114358336749576) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 9002947960054632546364) (lf 3359007) (lf 3359007))) (node (node (lf 10847144907794593103878) (lf 1116987273641295888) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50033081278475) (lf 8855365002464456196160) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449731119) (lf 6789203536828359393292) (lf 7449731119) (lf 7449731119)) (lf 3342673)))) (node (node (node (node (lf 1335429) (lf 3178845) (lf 1335429) (lf 1335429)) (node (lf 102816082665643) (lf 864793387331960848) (lf 102816082665643) (lf 102816082665643)) (node (lf 114362766885004) (lf 1080977167783411784) (lf 114362766885004) (lf 114362766885004)) (node (lf 7852679251) (lf 76973062455308) (lf 7852679251) (lf 7852679251))) (node (node (lf 15944059559941) (lf 102265520603152) (lf 15944059559941) (lf 15944059559941)) (node (lf 837769598262853778) (lf 9297996768450533867548) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14564352149) (lf 76973062479884) (lf 14564352149) (lf 14564352149)) (node (lf 8255135803) (lf 108863999754296) (lf 8255135803) (lf 8255135803))) (node (node (lf 1499287) (lf 963877534318641198) (lf 1499287) (lf 1499287)) (node (lf 9224227824150620029098) (lf 1135001672419442732) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126021967331803290) (lf 972885278027612228) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8657969249) (lf 9002857878166480322602) (lf 8657969249) (lf 8657969249))) (node (node (lf 270363) (lf 1135020368882270286) (lf 270363) (lf 270363)) (node (lf 581699) (lf 837769591081353270) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 7305757404690416893960) (lf 7449927719) (lf 7449927719)) (node (lf 3506487) (lf 1098987168514932806) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630618117) (lf 3260771) (lf 4630618117) (lf 4630618117)) (node (lf 4094009387) (lf 131948912115728) (lf 4094009387) (lf 4094009387)) (node (lf 131405666967751) (lf 1135043453861691464) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389566565) (lf 6936804515414115024916) (lf 8389566565) (lf 8389566565))) (node (node (lf 5301739535) (lf 136350381572112) (lf 5301739535) (lf 5301739535)) (node (lf 31339772796967) (lf 8855364982673246896156) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254355) (lf 12819251250) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727329235005) (lf 134153036005436) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12416360585) (lf 1080963977066709046) (lf 12416360585) (lf 12416360585)) (node (lf 4362575901) (lf 9298239971626505338924) (lf 4362575901) (lf 4362575901)) (node (lf 1827031) (lf 945870277333106768) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 936846586276347954) (lf 3195139) (lf 3195139))) (node (node (lf 1564827) (lf 1117015865977405536) (lf 1564827) (lf 1564827)) (node (lf 47834058006599) (lf 8855401025763917086774) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712081637) (lf 972852292477452296) (lf 16712081637) (lf 16712081637)) (lf 3227973))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 1135026961187029008) (lf 1433647) (lf 1433647)) (node (lf 53331750412305) (lf 8855446079352376918102) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130775) (lf 103365233573926) (lf 16712130775) (lf 16712130775))) (node (node (lf 82209907356971112272592904) (lf 1008913529384468508) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4362543159) (lf 783720897994670124) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061472918) (lf 13959422032) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056863) (lf 114362765934666) (lf 1056863) (lf 1056863))) (node (node (lf 6107389979) (lf 107215269199936) (lf 6107389979) (lf 6107389979)) (node (lf 139101174472877) (lf 9297996778346138517550) (lf 139101174472877) (lf 139101174472877)) (node (lf 1153045214564843680) (lf 7969624018563054534664) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326221) (lf 7748569360841078079544) (lf 3326221) (lf 3326221))) (node (node (lf 12953329821) (lf 1116978477548142608) (lf 12953329821) (lf 12953329821)) (node (lf 48933703852103) (lf 1135009369000837178) (lf 48933703852103) (lf 48933703852103)) (node (lf 68727060930605) (lf 103363488743436) (lf 68727060930605) (lf 68727060930605)) (lf 3195211))) (node (node (node (lf 1122439) (lf 3408255) (lf 1122439) (lf 1122439)) (node (lf 7583686701) (lf 6715398554930970476572) (lf 7583686701) (lf 7583686701)) (node (lf 63228026216531) (lf 9127583752) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130805) (lf 118758665027626) (lf 16712130805) (lf 16712130805))) (node (node (lf 1946329107) (lf 1008913530458210348) (lf 1946329107) (lf 1946329107)) (node (lf 67623924949035) (lf 8855274919476792344620) (lf 67623924949035) (lf 67623924949035)) (node (lf 16711950553) (lf 882796792805621798) (lf 16711950553) (lf 16711950553)) (node (lf 2056415) (lf 14496399448) (lf 2056415) (lf 2056415))) (node (node (lf 85835946946058649289785356) (lf 113262784528456) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564847) (lf 8265069182209072152622) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 9127690248) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 7674737355146901635140) (lf 3162407) (lf 3162407))) (node (node (lf 15503581351) (lf 864786790262095888) (lf 15503581351) (lf 15503581351)) (node (lf 12175328519691862294538) (lf 8855401031261475225664) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194287) (lf 7674674273965792755724) (lf 16175194287) (lf 16175194287)) (lf 3277139)))) (node (node (node (node (lf 1335431) (lf 3342685) (lf 1335431) (lf 1335431)) (node (lf 129205167038635) (lf 105557948629008) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 1008923970718318664) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 97866467393556) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887652997285959254020) (lf 10939334672) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8929061901273685835922) (lf 8043645193033766928412) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443449541) (lf 747678908379611156) (lf 16443449541) (lf 16443449541)) (node (lf 16980598971) (lf 118759604551736) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 1080959579020197934) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 9150512896649229615148) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 122608700719172) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050865) (lf 7969930282029413957674) (lf 17249050865) (lf 17249050865))) (node (node (lf 221207) (lf 1080981569252753494) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 8043645207327418089526) (lf 1630403) (lf 1630403)) (node (lf 1958119) (lf 9002857859474782650376) (lf 1958119) (lf 1958119)) (node (lf 3440955) (lf 9002983999846767853648) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723179) (lf 981897974504865808) (lf 59927477723179) (lf 59927477723179)) (node (lf 113813078204559) (lf 9298122896727891165262) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549875) (lf 846758101054357524) (lf 16980549875) (lf 16980549875))) (node (node (lf 11745222791) (lf 774708756574732316) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855654) (lf 8265123215508996046876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426781003799) (lf 12819333180) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852675792886373586534460) (lf 115461874925636) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14563942537) (lf 1135014320695902262) (lf 14563942537) (lf 14563942537)) (node (lf 68723839311901) (lf 819750794525327406) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555735073) (lf 115455097012306) (lf 53332555735073) (lf 53332555735073)) (node (lf 3285391) (lf 846777892263657528) (lf 3285391) (lf 3285391))) (node (node (lf 1826967) (lf 1135039058432458864) (lf 1826967) (lf 1826967)) (node (lf 98531217821732469624815622) (lf 9150593966940080570422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136355549855972) (lf 81373255860236) (lf 136355549855972) (lf 136355549855972)) (lf 3162439))) (node (node (node (lf 13355901063) (lf 3473785) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943849737030778894) (lf 1117024657037197328) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843385361) (lf 9298276023513268551766) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577781975) (lf 114360350015526) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570453523) (lf 1135014318951071772) (lf 5570453523) (lf 5570453523)) (node (lf 12953526455) (lf 8855220876281263800364) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769431) (lf 14497079384) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007679) (lf 13556875338) (lf 1007679) (lf 1007679))) (node (node (lf 14698127515) (lf 963877535526600768) (lf 14698127515) (lf 14698127515)) (node (lf 1135012671898730668) (lf 8043645202929371578414) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 942181) (lf 7674512142180183867400) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 1098979471933669432) (lf 3178773) (lf 3178773))) (node (node (lf 15101075617) (lf 837764092583575568) (lf 15101075617) (lf 15101075617)) (node (lf 44535120437257) (lf 981890277923422272) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429788193594314407980) (lf 114358605185036) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3342667))) (node (node (node (lf 5033517067) (lf 10939293712) (lf 5033517067) (lf 5033517067)) (node (lf 4362444817) (lf 7895990175650529263644) (lf 4362444817) (lf 4362444817)) (node (lf 12470512453668770955282) (lf 945830694914506760) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 17249018101) (lf 103366038880306) (lf 17249018101) (lf 17249018101))) (node (node (lf 1220755) (lf 1116999921515298860) (lf 1220755) (lf 1220755)) (node (lf 94905178124558541550665770) (lf 7896071249239915102252) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 91266713640998) (lf 1794139) (lf 1794139)) (node (lf 2023615) (lf 16375513196) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736230924) (lf 123158389325896) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8657575993) (lf 8855401021365870575662) (lf 8657575993) (lf 8657575993)) (node (lf 1925283) (lf 765686709618032648) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 7969930296323065118788) (lf 3326247) (lf 3326247))) (node (node (lf 100617059360903) (lf 981880382318559248) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893197963) (lf 8855419045659984740416) (lf 13893197963) (lf 13893197963)) (node (lf 16040911023) (lf 828739304498331660) (lf 16040911023) (lf 16040911023)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p35724 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x425a862c5911d8941760e8905ca0d3171c83450578c5a415a800c3952001430e0ec8554a03f015c80f4fff83d63ffa81ac36b206940be1cb902ea07b14d481e4fed86ee3fb2135c37704d509c61bb8270889714e4225422b83d208aa117c1e9045d08b60f4822c8a2314d42884409874210227e5c1eb1f95111629c8444888714e422144498a721122166c37505990b461ba82d085a70dd4169431d86e60c7218bc373062d0c561b983148403079c100423183d208c214bc1eb052d0a6e0f5829a89230e8c24843cd873e0f3226cc53709b1135e29b84d689ab14dc26a42cb86ea0b2a167c375059d3f2605d8fc89f9b0dcc7e6429f83d60a7a14cc1eb05310a760f5829c846707a411943cf873e0f3a1e5c39f07950f1e1cf83c687930e7c1e444d18a6e1342269c53709a50e2e1b8838a871b0dc41c6438986e20e227e7c5f51f9d146629a85188a2b14d428a45138a6a144a28bc5350a2d154e29985528aa314cc2a845578a66155a857c2e7215d42060f49080a0c3075c8304ffd8a6e3ff20cac1eb0329401e1ba9006a183163c32450bf80720eb285ec5750c9142ee3cb8803905a200a3cac85d0f2942e60ae818aa16f075c1c750b583b60e3a859c70504ce0712858c0bf017600b21d6c395075942be1ba8659022e0b3a856c52b0e3615127dfc1651f7d42ae0a9817aa1530734417817b0edb1ec43b650a78d3e0c5a2a4c52b0a9142962f985f10b09428e1ba811705954286335909f904e216e42e885aa13b1bac37986c4a137056c051818aa1331c7c81885a90b09425e1d085d10b090c661b98318a12b06a40d98144a1274234848c1d50366063a2d6c6ed0d9516a62d685a90e09423e10b8316a11b07540a2508b84fa2d92818c71f20611d264108748a113045c1685087873e168c1e5431b86e60c6a842c3730d3e0c6a841c15d032142062e88091046141fe38486350d7509be1bb826ea0fb0dc40eb8388842b41d410a507b84d641e62ff85fb0b0913a625a84e8842b078c03d821487231cbc1c84433881210cc20e507796e62f9413c8a38a0eb1e043a64d51819e034c6a850738e161aea838c11909a941be1b9861f0c460c727efc3990b8e3f7c834506d806e419a835c1a90366051a834c1e300fe0852833c58b075d1eee41087baa0cb06a40d9814c8ec720843b147658f4a1d92355c5730aea1aaa831c72f03be0e3a830c3590e460e3a82fc70f07014176295871708c2151a1d5c3950b160eaa82dc60b1d791a26822871d0e09156639785588cfb19f43448704a0b301fc10945598a66077c2ac414f9d8a1624763414b829606ac0a7505781e21242160c36d058101b601983ab00da41563a387b4a0a700cc1d55051873e016c06183ce852700b47ea8293059d413e29b8fd7209b00b40ac81c48f0b21d43c2504b904a41264368768a08f04640a650458d361a642c2504386e20e42820c69d0d9540fe0aa850a888f14e40618446a07b1a842438514a0771eb4415c82d105540e602080e1005940de08b81db05c2053281ac69702ae0c02819c3730d4e40c62f887048aab14cc2aa41958c5a03c414d4193832606a40ca501b8ace406c2f0502f8b3a013c1df502d811a15e42bb857304660584016474790ce1d1a815c5f70c2540a60268070a04f1a7c38250258e3e1b12811c6b30bc1408639a87b2a03f15bc2b483caa03b159c80dc83b10ca20c280cc5c30bb9405e0ed8148a02b07540a45013816206040c281c4a0230c2c0e2500f8eee20ea806c3ab0bc2402e3db883f90ae20fa804c1870161401e3318123059d401604190048fab1f5443287b29b1f032c6c750058102400e0988125038940062c68039075d3ffe31586a905393ff6331812309a93fee0e681a70a8a1dbc43a88229ff30e6c30b80dd08fd1d8642387609fef1f54432874c8cef19dc33f87049feb05c40504ff388da3fc62fa86129fdf06b40d5826f0df60b427f6c5f704dd3fae3c8887510b13fa634e85149fcf353c1238d769fcb0214058467b8a6615622f1c67b0d0e1c122efc5e30aba177a070c0e301c20712223c601088d09b61bb826c8d9f14e4300844a8d9b1b3437486ce9f8707ac7e1477f8a72111a3a2c7450efd1f1e41087c69fc721343dfc8650fa91cd639a87be9ce7104477447f78b8a170c739478190ca1e023e0c11903891cfe39f87f68e731ce43e04fe18fb2215c3fa4fdf87ea1e0e3a187829fbb1f54432883a8ef3219c3bc47dd8b1e1644763426986ee09a23a1c7430fb93f6e2c88dd88eef21943bb4fd990521d6e425875a9faf0474090802c9fab047c08d802c9fa70454089802c871f0dc41c74fd18d3a057c28a4fcf8a6a11b41fd84469f9b0d2c0eb838e9f97039414d4fc98de21bb410c826c9f8f3bdc1238de29f8b3bfc1238de89f870394311829a9f7706ac0d981909f73079c2ba829104013ede7db8fbb1f713f0674d8ead05423a1a7ddcfbb1d6d3efe37886e9043a0c6a7dbcfb7055e0a847484fbd8de21ba40ae83189f770a9473f4fb3924225ac44e827d121924867d9892104f222d27dcce931f6f3a941548e7c9f6b09ec14289f49f6709ec14288909f631bc43778faf80b201740e24fad84f60a145024fab8dde1ba40b485149f530b8c08b814a87530e541d44fa79f4e3ea40178dbe9f53356c7d3c031006a353a7d2c1d30701) (ReplayFast.packedGroup 6 0xc028dec111237947260728296a38f048c26b51c58232135a8e1c5452383419c35d51bf89f2430a8dec52f06d6194414682c10f321b9a8ddc0b7016a2dea35ec70d0d7946e6858826ea35746ac24086f30a2946de1d183a10a2546d605791b3820a064a8d8c0c304dd46be13e8ae0a06306cc08a811321ce042481851ad8ca20b028d5c4810a2613542018fd6a353100c0b38516a0bf417c0a6814b020e3f4a82fc07700f23f4c82f802ca3470fec8d15133a2661f928d3c1110ca240fa8d2c4ef09ad468e37486ed2343145c8cfc1b50efd467616f904323371bac376918ca333440c0be51978ed61e828cac72f0aad464e02080b08ed314843b45191843209b28c7c2e3228b07cc13582690df645128c6c1f304de45160dd82d09f5705a48a28faaa31712047fe51898b5e01841e6514b8692452a866c0c32199458e1b99162a30f00f4029802c89731f4c0aa8693034e12e42845185822e0522883c22f045617448835175843a45d28c1c7ff104d20464088824a30305f48bfc76b0f5945f639690b4a2f71bd488451798ffa45de4118548a2eb0a3c0165173842e42128a3c153228d45c60ac815b005945be101826ea28f0ccc8a3516d82ba42128b5c6eb0de61b2a8b4c7571089459e390869f0d95459632d8704a2c71a8c18c91618c4e1c128afc1d722bb1cb41c7515b8f5a20ac2a451598b9e08ca8abc6a70635455624085150de613528a9c217221206d484251518a42453e3868546a29b1c8c85a514ba16a452610b86e90dda0c6c0da9108a28f1a541815145832a0c623e0c5370f81450e39590f6a283214c3d4513f8a9244f61f5913b8fa220a289cc10301fa00b289bc71f1fe53f3e7e783fb018202f42898489005944d63f48838a2671ffc262513189e6411a897c15f21cd44b62409070a25742c41364109815604240c6512984d209bc2fd8230a1e31a74878512783760512892c4712055448e0ee8554a243086c2e9511f9faa0b4288ec0b90859446e3969104a2331aa428c510583b6441288bc4dd222b0edc889c65102221312888c117059d43562f390d4a21f1cbc0ef9104a21b005414d510b8d46058414a831ca213085c136510782d2145a882c2e92085440e3b68870a203055c34b8302a1ff0a3c16550fd8466094287dc1ad0376051a35ec6bd0a8d43e60ee8556a1ef07642ab50f58b46110a879c15f0a2d43c62408510a1df179c21550ed82aa147c875c6930a15436e0e690daa1d302bc873c1d5020a0632872c3fb088d438e1fd90e182d21aa428b50df8eba1eb286ec6470d89436e82e90d9a09605f286bd03b0a8d435605b842aa1a7179c1db842ca1a30edc1f450cf8bee09b2866c60104d9432e0ee90c989f21552859c20d012a094284cc73f0f71423e1a4829ca11306ec0a6507b8a8a1af635e906790a620921c8c3710721417e07f8148a0b320d4411405380a2014c0e2400f801e1dca829c1db208540fe0d38838a0630294016482d8d2620b2811c70d0a421512809c5f704d540363d1882ea01303c4316829c9ff7079c84c4ff586ee42ca7f7c041202510ce1d0843285270dd41494fdf8a563fea7d2c395201921f61ba908890f70ddc83d406d872a01b243cc0351fe921de2c4902290eb1a6c818486d80fe3f7a435c377211d219e1b4905e90cb0e54833485d872a414a42bc5c720b1212e3968612905b14b481f4821835e3fba409c03b201108460f182108427078c10943f987320fe22a3c52b0a8d0ee61cb83b8877f0e5c1df42c386da0b0a0f8c1e103e107be0f081ee87eb0e641fa42c586da0b1215fc36d057d0af61b682bc85ff0dac17f425f86de097a3d8c3691f490e061b48380874f0e541d343af872a0eba23ec39b08f90eee1cb83ba877b0e5c1de43c1872e0f0223cc39b08f111ee1cd847a8a1714b4285442b8a6210aa3b8c7b10ee11ebe3d887ae8f471ec43d147998f621e620d3c82d034d1dae416876a8fd320b43f447d3905a204a3aec82d0eb91e9641687d28f1f1e943c747578f4a1d5a3a5c7a50e95003e410800e903b208440e475590421d523fcc8210ff1212642588488fcf212c3f347d190961f423ffc85d0ffd1f3e42e87ce90a721b4435481190da20423cec86d0f3920d643a88348e8321d43a0480f90ea203a3fec8750ff91f8643a87e08f3721d43cd479190ea1e42423c84710a5206e423881a9017211c405481990ae20623f6c8570fd91f6642b87d88f17215c3c5475190ae1d42404c86710111fae43387ea8f13219c3c4477590ca1dd2399c8650e651fc643287f08dcf21f4373487390ee1b9a41cc87b0dcd20de43c86e6906b21cc3734567906e159a419c8350acd20c641985668eeb20c42b347739072159a0d3c773034d1dc63ba81a68edf1dc40d347418ede069a007c741001d1cf639e800e8e771cec00747378e6e003a399c733001d1da60e6852b0a8e2094436876902a605ec43586950d76208c43a879b05560c02863c4090862107217ec36b05f90c061b5830086070dac18145098a5a1422260c52f0981130e29784c2898b14bc26244298a6210a2217c531085d10b6298842c87e70e641f943f787320fda1f8c39907e111fe1cd847e8a8b14ac2a245418a5615022a1c52b0a8542b60e990aca14f0dcc8534fe98a6a3fa21c8c1df072116b637a85aca0e314dc838509783d2)) (q (ReplayFast.packedGroup 6 0x1d4439d520b8d2e482c8e652d1833215228a0c1d30e361a4c28d833924aa450435d52cf81ce124282bc3a320ad430e39090c2a59b170c955c58b25554b2e2389142a593076c1769042a58f427c33750278e3e409a962c2e305a14b0e2a6847283df013c0f752c18f3a0c0295fcd630556356a3b0c56508fd1d4e3b08752a57b1a7428852bb80fa026a95cc141025e071295bc30505390fd603e83f4a56b13fc23c43f58b860fd2959c69f0d8d1e2e33192088ef707bc144878b0ef54ac60a3820902914aa638a8381193219ba950c0df0c3611fa6a5c5c50bc133c634685be99331ebc4314c8799ca32dc6438cf119320a9c65f4cf199ca330c67892a11975346e4238840990f33946618c8706e60dc468d835d0312352c64c4d1b99e232ec9508c990072321c68d92a8a54333ac2c5813b19be1fdc09b8c752542012c1f092849a97352c421837306e24aa4937835f19661ab4675858b0b8a08ec2f052a990860dcc1b88235049633ac659858b0b8a02bc1b086ad0bc1352e01c8d1b8f7621946754d038a0211fa678ccb71a06321c64c87f7056e0dcc1ba837706e20a841528cbf19e206241b0835d049632cc12c8b3d05ba190c5a34d03854632da672cd0319860dcc1ba837706e20a5c8e48299004632642bd8623046633c46598d1b25520d7c6a58ce50d6633aa954c6f90de21b126a5c23519d6171495488430bc1346e6788c99056632fa681cd030b1a162468d4d0386e60dd4681858b24d2352a957c5c50bb94ab60b680faa5570ebc80585dca5531eec80052a787be01b2681c28b1a054a961b9837523914a8e2e28876a53f01f428083f6a533146c523527d89fa11ca936c27504fe2d8a66ac27d050a2d62657c6130b7d1fde6578207037a06bc10287f702893326103814c8fef4a7c657837506ee1694100801b00920814103927d037a06bc66492a3197e1fdc9368cc28fef31d42c692a107aa0eb43de874b00de4a64069818919aa464c2068235049633ac67287f70d663e92951cc75254a1284661858d25420f541d687bd0e9601bc94c80d325463352952c1bd035e053294fccf1195e0814103929ea54710346678ce519d6170c2c586b9048a3e92950c03318e94a7e0de81af0946053294ec57b04654a6e34185bea533032c64352978f8e1dca93dc37306ea0ddc116927b04554a562bd8648a5270134942d28507594a461b9837506ee348614c82970aea00741004d0386e60dd469092691a054a3e0428232a51b01ec04d528b8f762172944c37306ee4a1e2e8809104654a163de80718e9601c2941c47d25031cfc3e2527f8df206dc2498514a4fb0dd41bb85af8b5e0184100527b8ae649e600d8200a4ef015c1e645c780fe171c1fb527580fa027a939c0f10c5a0a7a938c83f0bc149be1b9837724c149b6250814ca4d706f40d78144a4d3188c14c526790ee45a404f526580f6027a931c0cb01354986042822a877f01341df525f89f6052492ec4a50d1d496e2d183cca4b3186c06f847ca4af13ec347523588de48d292ac33910cd494e1b586951069494619683391789493e19381110ca20a3416b82c110ce1e443d3524da49a493c60a84591469493e2308455145d493651b8c1708ae30b2923c5750796491a925c1e903ce09aa924ca4b08a630ea923c48f09b149160e981d1144145863159160a4872e845cc845d14114906327828d05b20afa91fc6351eb1464601690b1232148f6136826f043607dc2c2523b83ba04642aa92398dd6135a91bc64d09c219aa91ac72b0cf548ce0d98518a3a704640a351c18a361a4c38681cd22a20d148e048018116020420b47e783a202dc8e985488dab02dc40087fd0fce208c21686d5242548c60ed8388a45f012c019807120aa0ea2916c1690d521452915c71d0c861a3a8e1c70d238548a6393868ea44f1c9c861522583ba488e3908556a443054c90fc695060148761a89084a32b077c8ca521b86a21b2a90cc70d0a36151a90bc7270aa948563768fb104dd484e0e8845d0a91484617591eea41f14840be520d8f2a1e7a905c79d10e51afe83386bea3df1ca48215039810a07a481c50d9839a055428e90d90a89465e0e691969b97091c6ea4c2982a60ccc34a91ee965b05cc0ba8dca94db29b4596851d14e929b628d852114d92aa69058aa909be30a428d8c3695532aa42908c22a417138c26e8c530a36317a904c12309b11af634986bca40f1934337520581de03ac0e2520386e605740e2520182ba0c6a626d201189a30cc22c8c18989b114c22f8c4ca403297c5228451147147fe3748612a3fb04140a341098212040401651fba3f631ac52f8457189947ee8fd846108b231228fdca5b08aa29128fcc601018611228d6c111235947de2308c2ea3eb47247db51f38f3a1ea28b6c35322d947c66038be5089e2fc28f7c79b060547b68f68a45089e28e28f6c45d08ae30628f5c2d71425465e0a986970a3a0c0c8cb817ca3d3102420d517382ba45ca3cbc1110ca2069c3cb82c0a3cf02fc0ff826ea3cb03fc083802c9f571ba47d551e3807602c28f0c48109a947568ea8163052d46c630091b0a3bf09a48eec1bb05a547560ca91d50531476e2e78230a3b30ac415582c0a3af465c0bd51d58c5614528e9c42b23a31f9c41451cf815e420e1a7908282030564080818ca39b0a3481a51cb851a) (q (ReplayFast.packedGroup 6 0x74c271915aa72f0b749cad105160940ee856903b0f61456e38d915b0f614e3657d827b15ad4e16026806ca6d72c1c886c28513dd2ce601180b095e32bc413e827b13c12bc656a8609850a276a1bdc6f50dda4434304837b048a3a4c2c786c71d6e2bc459c827f0b764e1259cc6ed071616ec9c14af187164e321bdc6ed221a18241c586f515e22c1459c837b0b1e1b1c9b58ea496731bb41c58b050dea163c3638b370b764dfc59a4af18dda18241c586f515e2163c3638b3926f54e2e27192e1a5de152259cc58f25c12bc6376860907161bd437d8e930b1e1b1c9c58b090b7609ec59c8ae305b62bc49c9c1f325894e2e2c7938b1d6d18262c78608a16f1d5495d46098dea1bb43638609048a42dc59b92e18d721ad477e50b785d21bd437686c70c1242dc35a92e0a723193c33952e1848a4dea050c8270c9e4b8204ec0a10006027285bc24526f61ae477e46098dea1bb4363856d0ad63adc304823b26da39b49968085216e4e349c58c0d04fe29829c6c2810506175c51652f180ae421a304c5911d4e0b5410482051cae18249c58b368c13359c2c3860b1d5a18248318473083e10dc75483d525e2408442e46098c163ab43048d670ad24e2c58b8b0907c20f547588ea9086e0f1c2758b330f62074c8ad538b8d663aca9c4c45716394e1e84f8548a6f72c249b9c28513e1443675a858f221a3a8c1578efea21b3ad42b6856b0dea1bb4363937b046e4db473c8085265a42dc9c3828126e542de37a86ed071e42dc16f81a90162443418c53879d6a1bb49b98eb505064e1a979d2f30ce54dee75a8eff0dea1bb4363937b27162cda9bdceb50dea1bb43638eff0b7615b49bd9389050a4e329c7c6c715e54e364f8938b8d6e3bea9bdc6f50dda0e3c16f81a926f60c647e582b31c654e265848635160d4e1e1a18a2ca70b0b7452f5383981a18d4605538184f22b7a9bfc63505ba3d0257cc34316cd2bce579833906422be2579caf3065a2c229bec07d03c94dee75a82a905663a3c97a8e32a6f300cc3de874b00e94dde02b83caa6eb033c4f6537386860d0419a8acd216e30329b8c2e91609407e80f8ed2a6df0b8c7e5536da6da090e12282431bcd4db66eb82471d69407e21b901ea6d71ad459b450582b203ca0f2c1e50a09485e27b9216a323492c8c8523da0f248f23cbc52f0f2d47fe37a91fe8867172421942938b020a4a7d2c58b1f494bf62c492fc8d7b146c35e46d588a61b523f3c4570fcd483e0e6920ea06306ac8184769865a1da299cc1cd26714ca628e9328a04f0dcc8135341806e0eba90ac0bf2429434e22890d2a6631cb4821411f823e4d02904c66324114b1608b92c4a47713cc91d5221866648828b9c35122e545460e69150a2630774898506d872a41b242bc1e310ad1ec638d87b0a44f11ac9984fd189ee489a4a8c5351fa123769b5936d12a20c9446e536d864e0cfc463536b928225c419988caa6d3033c0698d4ea6cf23bc47a844f11d54d960f581e926c70d7c9b0c36702ba0c729afc3ff017a11128e3c663238d4d762cf85a10e094d6e32782c0a6b30214040826ca6af151c9aad1d108594d4e2408f90a6a34d446128a3308ae304a926ca4324993e460af85149f0f3e4c7c885011f0d4d469a8845d08a631029a8ca53089e28fa8fec1d523f94d3e6db83d91f254d361588d789ef31bec37a862f214936a62bb856f0b7d36966d283df07b23de26d2cda907a236929a5c1b303560632923c01d023a491a521ca432696114c22f8c46a697290c520845114b14d262e484089487117422d844f14854d1e2d383caa68b1c0c37d85370242135c9a1c05b03894d060fc82d0a67f2fb42298be097672ecc2298baa885302dc22b84289aaf4cfc06980cf1aad4cfe6d780cb1c194cf6141828515f54cee8b0829ca4134824091849509ad4ce628e8544a643137c990533790321fd299ac52b0a5e3162999c5f90b094cc61fd91a30aae06a40d685170dea1dfa997c0b708b2179c216472f83be1cbc2aa532d810a08c2995c6ed0dea1b12964c72925914ca60aa9324a64f07340bd5325839a05f2991c281050a27aa990c713240d4c7e2998535184a2aac2908c2aa63b0aac65c4d0381ba340a98dc4b524b14c660c480850496464a98bc2e102914c563108490a627188c3245311991605c4674530f8e2643623b0c5010ec24a7a986c00901f54c2e06d80fa9577147c55d530980020eb2983c21724394c160189028a6070d4c36453018312464a97fc64306cd3536042822e9a931d2c3e44d0d9a9a352435c8d0c98cf319c56652fd8d6618e297dc2590ef5319e633851d18d94be621092f08e872f2c13e8b4a8e7b04ec65e400d8a020e6494f87db0e861cfc3b9800d08fd14161cc92a101be1cf2281c5050a0640fa967c5370a6a4b3a950c50125414bde31192f581ca0a7295bc623256d4bce42d8836a5e3013c2ce83bc8e7b1cfc39e52718b8a49c442852efa13e19ca3eac7d510c94bb62e187f50e7e1f643dc83f700062192975c5c30a020fc2951c24125454ba62bd8490a5cf14d429c92e58122174420444bb8c460a72213c4bd0976109c212903ea5c7006c05852e190b619ca96fc30506bd4b7629b853520ad4b6e29b85350a720f1c1e485730036102296cc30506b94b5e28e8c54a5ab139c40487b4a5a7037430b800e8ea3) (ReplayFast.packedGroup 6 0x124035540582460b42a01c7af24a9500622d89eaa7ff1f949fcc85b0cd94f8e57e828513c94f8622e871303a2138c2a48fd99fb2035a0f7c59d03dd4f5e14d8318a7a71fa42165323a6462c0a9e3c45f08a227929d2cae5050a27729cbc0ed272d4dee0e5833f10cd469608c91a4a5874b24539509f8db219b282dc3b509ad407e31a9151213e19b20bfc52122a2412c0bf4fdb90b219b23b4c70d0ed10e0e1e580bf04d10dee376910526f60e0c1bd905b047215bc936860104c64e6c132858f25e24e549f1901f1fb60f449ec92c327493f6e7ed90c4a74b1c0c380932b06ce0d7c0c6822327ad4e8616c8a0887070dec9bd838320b600ec2b787030e0249b43008591040e4bc49ca939b27424e940e28265017642c49e393f923c603f41e88149244613e423953cd85020a0c51550f7847639aa82dc38326f61bb482d905321ed4ec65c7827514bd43de936820b04c608e282dc3830dda414c1c1937b0ad615a4105859120b64f4c9d890f71a9a4f329d8c56927a6164413193e1278e4fe41ea9394a0b716442b593b120b649b42c385690c0207d413183cb27c24f1c9fc83df270949b69368281050609dc4fb53cda7c24f1c1ea93f884734f3411c501f9f8e407c1e98fdb848e3f6a1c1c20907054ff6111835ea7f73b5471382ab1d054f1e9e38ec4a7f339c411d8ed2a72b4e541408283143d4fa604193e88883110420953f7a65a0d2c7f253e5a7ca3b129f3c15b02ca0d929f2c2471bb14f8e6ed93df848e3b4a9eccee9048e377a9e3c23b1cdd43de87b828104ee2d629e0c71327154e0e242802ca68b4d149b4d36907c60f746b453699d7a0f846b753459ae63b941ef8ec0a1ef2dc41398be2a0a305a418e4383a6f60dec2b486ed21ee0e0c2c89383040a28dc9ec93c3048e4da49a2860127be41429c1c38321ee1bb413f8205220a16442b4926d17c618049ec93c3048e421c828801127424da67f38fc707c23f6a82dc0d326d2098c9f045599dee08ec73b438384ee0a0c14090f7070616442ac905b0e5e11ca82dc601086e4f0c4fc45598b1e287c9ec85d7265628b21c1c27705060a0487b85870ad21644102905b143e27e41c185590c02414492693c0a0b7416c30593d8a0b73b946b78ee907c2164482d50f78dda441434693e32706297c51b82050b1e43dc936860108e6153499593e514c218d49e35383a7c61bb49a2868d040a163c9f190f70dda1804239854d26564f94882827f0b1e4e549c193c6a7c70a0414182770dda4f8c88289f6a7c743dc102858f05020a0c376860108e615349959105143e28b42eb93e6847339e411c8de6a74702ec9d150f7a7e643da9b4d36901a635349f0cd77047635823eec58f0fba0f7c6bc53cd848e08ec6e852bfa57e35e29d8cee92446091c1318d4d1bbd2fbe5f784571809488e774823b1ce943de9f1926d0dda4e542c78591040a4f349d890f724460d9a9e6c601249a4f349df824727c14fd69fa8380a77f35bc9df8ebca7eb326433953e3a7c64fce3769104a78335bc7748ebd1cbe012c9e0806ca7c7164413b8283050227dc1028601143e28842288ee9048e4f049f0cddf27ca4f7e843801127414b1e31a92c70a914ec60ec93dea73706d49d88268899b017c26683cca72f0c1c14e5395946e09fc5f15345a20a49b69368a2904e6280a828d345272a18043818701079e414400d93e2a68b18049a253958c021c0c38084cd268e006c05f93e0a6f70dec9bd939b0dda4e545899397063e15a437d85bb166a1c542c8820700ee4b144f68aed04f2073c16d864f15be0e0474a86010f560f2c42d8e9707a619ca9cbc5690dda082c2dd8591166a2c4c9cb8d651d2a4ee41ef93d31d354fc638486350cdd4fbe0678de2a7371bb4882939aa7a335e49d6c0d31dd54b8e00892e2a7374dec1bd85bb166a0c7c16a8b050b1e0b8c576864f13da1c540e783810f56216c9cd866ca6f70dec37693d1275a414c9bd53ed9dd64f3e1528e86a6f715b437d85bb040e4dec5788aef228a0b44166830502360a729d6d3d10dda414c9e74aefa75a2bbc16b8b06a7733a549dc8d649ca70aac72953eb8fd221829f4c18301614f4617493d0a7cf43146bb83d51da64f9638187010c02421c00d80bf27c7017c9f0d129202209a29a2d347078e006c05f934522520c2c13447c78efa1f1c81753dfa6560d9a9eec3d31d95407e862901f1ded4f0e9e193dba7b635a41e98d6aa7b70f6c1f08eb8a7b343146bb83e11ded4f5e0709186a7ab074c8ad53d3886e01841e553d184124f3e57886010ad21bb42c893cf2196182c99e8af10c0211cc6b793c120b60f1c1f084ef1dc94f3e99e8569218a35dc9e683e107aa3bdc76984eb078d4cf699e89e2a79b49342398ee8a797193427087caa79313cc8e253c78fba4f166bc83d51da94f0e6b98ec107aa3b3a9e0cd6f20b64efe1ea8ecaa6f7163c9bd47cb876e434426287fd0f954ef621b93bb80c2421a9bdcea31d4a3a8499586b326f54ee61ea8e96a27744ec2a452a781a64a9a9dbc0311ad1407e1ee83d3203e3ba29dac67327671f4442f53b18616023489453af861608c29cdc6f50dda4e6a9d6c2d905ba2b929d5c0e903894ea60e9938aa74f07349c553a583763f4c9d1c08504d14e860d681871fca09a29cfc3b709894e761a6829ca73718d43628b36a733)))) (q (q (ReplayFast.packedGroup 6 0x258482889409213242448390a4a9bf18c433854dda9ba281413f8b64a9bb09d41398a2aa41b483417e54b78d26147c0aa94b6a9ab41642a454378c6a1c4ca1b54cf82d240f27efc51d02aa3f7a825c5212096483aa60c5cb04594e3e00d80bf22514e06602827f14b14cce0e681532832403417e51df847639b26e5cdcb1d45474664c87b096472c8c4b5827f11692c8e1408283113922360f481e703d6477a27bc88d0b7a13da091c6fb023e401c0919347291e136227bc88d266613dc964938091f7113c1db91d10a91223627b888d28fe533c446c6ed219652ac2f985f506f6535c37d85f11646530427b86f50dda1794a22947d29aa1c4ca6d88fb05c64b1408f911129ba223416e8fb90c464f5418f938ea9bb2b5457e89e1076e52f48e8d1d12239530e16e938a91f713dca6a85f50bca23eca6154db88ba517aa6cc3b71d95535e2f985f50df619d408c84ef2926135c85294bf803e0f2a47dc88d11f652faa6acaff13ce09e456c54d38172113c8994b23a9a6138c591867511ed534e58888ed11d6137c2c28675161953462718b12a99f4ccc88d8b34a99b50cc95f83d927f5532e238867aa9930edc2298f48a98f077437684f30aa9530e57e89e108a6530aa62c1cb066e0e02a61cad515fa2bfca2b8ae4a8fb51f457d54c1a23652aaa5fcad104f22772a5cd4b90f5552f60e884570a9152ee31886c6a973216c33848e38aea15ec301488d8be617c427b837b111a238c13c88e091c717cc2f884f706f62234852827911c552de0bd9103a20641faa5ac63f265552ce318932aa8ff51fc58354b1866e2beaa57c48309a9526e384949aa95b080410554ab86f65072a54d4a70a895296a528826a94f209c8e194a590b6528e36c866aa94306cc7f4549f851a209c41187950f36490412c82fca9370734a2e5499890e0fec288549583ce07ac166548d8b963532a2ec3450a4218d4a1bd45d0a89475e910833302a6475aa0ec59f0b7d4cce30284f70dda4414a0e53238bfa4cca47dc1d3264513de30085f709ee0dec47c88fb20f21bb437d910527262c145768675164a4f8c59a943721962cbaa1bc9ed039e50dc99153e38dda1bec31e82ef24ad4c8e38d82db09be45de2a484c3104d19d627786748da702dc1db86d5085a13143f086d322ed48a6229913289ef526499184f727c617ec2ff837b0df6525431e82ef245151de31d86c4a82f0d1453453e383be48429d2c4871f2141367e9904ca67b04449cf44c390b6130c3189206a6474fcc99e9322a71b07d4031536b85ae505a99ed33d27e617ec2ff837b0dda1beca4a938d09b6138c9b582ef0c7a1a3a9c6c37b0bfe17ec9f994950c0217dc99e847304ae4e3437686fb28ee0a140e99419104e208c3ff879b0fc24e949f1948d05de13d483886210d1d4f8e9f181f305ca526c1669145078e279c1458623052208341db90d31f1e277c7a481a1055e0bf29d2c25727e64e34a3b81d32832209c42d87170df64daca459393274951de9f9860127c61c5c99e86fb13c2484c41187e1265e51dca4c5443806a510aa4ec74d013d526e0f982e5280952661bd85ff0bee16fa99ed3f32679525e2c2811907460e7c26c5495911a0a1447388e90b09048626a84d102420f2aa49c3a3073e1342a48c32127a9523e0f583a30c5a1612a46c9e513ba445c4f3519d85be4674410c1f3104123f647e88ff0b0923de47a88f70b09522e16d93908987194408886f50df61ffc3ca84c2a9130aac7454b2796462cc426e8b269647138c2708b22a90f114ca42c0b72265520e7eb84d68987130c8d68475051618ba33ac48320e119c633a86d30ce12236446888b0b090dee2dc837aa9035204139946ca9032d6413a8a1ea8ff27bc13c8ae0a8fb2b5c13c89e2a88b51144f5547ba89209d45b0547989c244caa3bc3b5076e2bfc08c84f509ad51d65ad844f16b151ce0af818ca0b7046482d5471818a0712a30c6350e265182a37c1cd139151b65ac827f13f151ae2c7932aa8d3193c9c8828d271621640cc879126b5519e27791e0a8cb193ca31c713274d5186a2e8540a8bf279422789e2a8bb209c412885b10a619bca2dc6d920fd50c6a188542a8b302241174f119e22096478f5457817244ce0889132a8ab1a4c0aa86bb220605eaa29c69505fd44ce1db86512265514619c940ca89f193c9c5544d845a08e2a25c5210a3627249a98a24a893289ca23c27314015116581827915b9510e3a8809ea88314b4905543f8e26152215ec791057950f6011801d01890af63cd82bd2877096417f42d382460b4a0bfc34502fd1afe38986350a4245441a286bea8734e8c894520b86da482a854d0a90a8d50d62309434a86f4e244f6543588aa2792825d04b0a8950ce7758e2b05563a1aa18d04b264950be02b8444a85b09dc1418a04a85709dc14189f2a84f509c141942984fa2b72a13ca0104ee27aaa12c7c703dd508e1f7800ea84306a428a5133a26610b29d5c16127560c62a0fc521067e40ea7b7c6351edd50769368af0a71b4e3456e8b110c02114458d538d88b611549c686011615506e19a93d4a1af1c6c86b87b0a8331c5c2a45417866e4f52a0ac1a50859504e9368af1270327b49c08b0486f715c41bd5411a7360712a07c4e3281b113c9ea540b81da07129d9d3b307d53d7635c86b51eb950262ce83c0a80f) (q (ReplayFast.packedGroup 6 0x4eac5db8787159a4fd4a7c81d31b4a52129d5c0ad014e3f4c38187012a4a10ec9d5806306c200b40b09543038953e616a93d529f653e29d5c0ad014e3f4c21d8063005a4eacaa1c13309612b2e5658fad211628aaaa0ca0104f6289aa9fcfad145554f66b983d91d9d54ee32793f4aa73402497b84a8aa4b3b943058ef6a9271beca4982cf2a4a4292a9bcb6f04f228d2a9acd7301a63b925b8cb7104f22f8aa99ca8d1732507c5d855318e123022a97c32b1789502e381870101d2502aa96c6f50dda0d6c365552b843a024aa94c719070144ee0468f7e87d344ec1f455278e2a0e029d5c7030dea1c0412793ab1efd5496015829caa47127c3625521a2ea54547bf4f8b8c460a6a566cacd1f15547ea598bcb06562a8a565cacb181552ae389871518094fd638a93f4a70b162c9c247e380ba1f8a786c04d00963c32638c48509a92ede326864f176d2b2ea558acb283e31c2006c59d00193e2e606834515453dfe2e582329b5f36946d78f7f07aa3e2aa8ed4f91541546e2c7941caa331644a0e5517802643f2a8ac0230539544e2d383c695972b2c55255118e2a5312a87caa70a3a300aa49c11f0525520ea499482aa1b25bc31a8972952f0c8419b8339152d54160f48250aa075414a81950d09be25e2a82d505136d54362719502aa17081403147878f0e30125d7c2dd175d5216a428c2caa131c5438c8c32aa0f138c26f8b6aaa0b269426e8986aa072674270897eaa03138c26f8bdca9ff25744aa892912b2534c48554fd92be24ac4ab895b121a1384a6954fb8e2a0b54a6287ab10b6522c339864d17692b2e543827b159553e6a7c8ac48c071c0c37a87010dda4d74a0e856b0c0553e613d8a82a9ef193c5da54f595322f9ca4d8be0a9e31ec43d5932b10b6537aa77cc5b18622f045c69457189553ae0e993d50a9220bc3d7925529d3074c19b8a8915722acc47d8abca98f53049ea8bbf18b22e2c6249457185d51d62c5806ca2ff072c19b94c522fe05da448c5e528ea224453c8a9b1516534c54c48919122526c5d354c1866e0ce4567518183960cdc8c094c4a81b5034603547996c22fd45f680b928f152ce19b832115292b36566827b151144ce5f28bf917e244cc5d24a89866e0ce45444acd866e0ce456647e38e061bd438086ed0fc552ae6358c0704f62e2aa42c27b16dd51e65f08bed22662e82a3acbfb29362a72a36c4330835512632692d0a82b255c19b88cea823074c47d52d1876e10b43f287e10ffe208c968939ea81b2d945f28bf917e2534c5d25355973213145cd533d810602040e252258e061c0413182652821404638187012982516480851778022004c0624f4d81da0c1c14b4af980b60f2a262c64d076e505426249fb8b9608ba4a8c28d2359224638981cd22ed1ff604681c48fc716a4100417f839a05fa3c3cc0d29362a8a1bdd4ab0dda441427b837b0df617d42fb85f30be22be4a6e9481298e0f1c3fe92c505c6045ca4a82cf0f0e09fc139889113f627f42c283b70522188c19a82dd1e9a3ceca59835e8f0f0dec2f885f30df6045c167948f051652542fb84f7290217d437a86ed0bca1e1c44889f716b62d742c28453016e193427083b70522188c2168b4b0fca1f8c19487ff0f3a4e7c81a819f16be0c0434a8b6712a20d7436447878df6045c167949509ee0dec3c394f48ffb531c2fb86ed220a52042f885f30bea1794912836904fe09cca74871513e622444fd888f13fa193c2c2853109c2044499e84c3100a1ff441b879910b20b04903828b0c623de4a598a070d26121c4ff52258bee52042fa85e5244a27dc59e8b5b16ba114c05b9478a44b17dca4081dd0bea1bb42f282751442282451180b909c244cc22685569ff711349124af98bee17d4376910509ee0dec37d8af929ba512496282e30f0e53aca368ffb09c609fc4fd833505ba50327fdc5f713ee17d45ad8457016e1c4c2f885f309ee0dec2f2812328da2d742719213076e4d523c3c5f10be61bec888948f051607b42fa87030dea1c042f2827504e6288444e80b91ff60a4450b8329041e097c3c3879d206a0bf4512815312a22722a24c6ed220a13dc1bd94490bee5212a24c5f70dda441427b837b04ea09cca248a0926ff17d451085e5143e138ca6994d714453dbea6b8b8095f317dc376910509ee537430794f10be217cc2fb85f50dda441427b837b0df653bc888949529ea22442c2862305220d7c57c827f140e0cf49bf4af996ce2be4a3a8f6ea9eb17c42f985f709ee0dec13a8273145a22742c283430c6a188c14894c106be285c1078f16a9df17dc376910509ee0deca779485a90a53a4a79c2d9167953be2fb85f50dda441427b827504e651245168a2114120d0c16c94eea9e30b8c16a86ed220a13dc1bd94f1290b17dca7585f50bca51b4a6b84e3290a09fca0d844f13f553c617182d50bee17d4376910509ee09d41399449145a2884504834329df287c37a85e509c6113ca6994612896288aa42c9f716b62cf4a3a9484a9db2ddc5a18b6f22662df2a3ad47516c15216a428b5c9123243413f8890a9d7280413f947aa9d309fc16d89f2a9cf137c0888fdea9cb138ca4d49a3895212c4310864893270e8c1ce84a6930b268c4c9898529a624ea837d06f063a523c2554029805600a488590a4a0df41bc32454e3836a0c72a70c1e903d6) (ReplayFast.packedGroup 6 0x28346d28a0913ee4dfc5134da586f602bca424acb9e222b2c16e93a095973c449e48bb71ece546c1bd86f50dda53ec5658da50d8e0c7c1ad94f1139228a450481cd08b6513a6d2cbb71ece3c446d28a29145a116c91f4da59e2233546d2864f283d2b2e5db844d015e13bc5655243a67e490c06a94f4a90b17d4a42831f20dd54fe57c84d894fb035453e924329ea4cfa53ec279015e29f2506c0af141948a65d38b6717e648a45fd553ba7d619aa523c279299e2414523891caa6b29dc5418a4714f554ce5a48b8d16ea291e32782db2531285651d8a5d142a291c227864f05b61e1a357c8350d5e19aaa0fcf1127923d9c7c38bb703a6507c9c5845b015e2752a92caa32a3b09f453c5511981a09f45b355078c9e0b6c9fa54ff8c6219aaa04c04f2811048e2cf85b90be217d409154fb9f0e3a7aa75ca091b4b3694508547984fa2cf2014c2e90051503e22b8c1aa81b114c62453a98e1a4d5a014c37b015e00a294cc1d1281d2616a3c81d10e2653d45cc8b9b167a23ec5ce47878e2a4ea2014c78700520b541718985253213e4a064feb9fd64fc2a06c5f509b61794a0694eb039253ec5d08b9917362cf438988fb09de2e72a7dc1c90bea136c2f294f5267e13bca3c54f58c9e1c4ca07939117b6218441594bca9d72a645508a8b03a2193ca07c71308ba4e2aa06c5f509b61794277940ca53313e40e782790bea136c16a929914fa4e9c18f85aca74f4fd4a78864f168529f69d38a7b150629f4544940ea74f2b343278b43283e2d2294cc279211647b4543936b168d26162fa860f05aa261494c8a2b143e282451089c90c9e4e9c27c8a26a74f1c4c22793a6a5330c7c0a085f509b60b54376855720df283494c94f1141e41bc4e9498585aa2612a74c339066e2762a42c5f5141a521450f8a091442289c4e4844f28c952162fa86f50dda1b2c94cd485253253a44e589d3281e2732a74c1cb283e4fd43278a0ea533291c94c8a5ca90b5214a7a8339253328ec50a89d9089e4daa506ca2b13ae284c52d91ed26d526162fa84db0bca13e427785ad29d64a644c28a1f1412288c51094d3144d261638a898510c61ebc50694ed0f62072c4e94a0d8e2a5214a7a8a0d29d2113ca0f89caa9d728ac52d91ed0e3653aaa7cc96f04f22492a7ac9cd067e291a914c0b9245153be8dd94ef04f244cc5f8845317c953be8dd8b4716e62dec9148b80a9db1c54a938c991309533e488827912ad4f2638a871114514eae459827b1135437613c8b449b4b09ec4f9478786f602bc01484f90b3e16fc014878705d23c445db8b7108ba13bc9e4478785d213bc7b38bb71e22136c16a86f50dda27f49e482e30c9a369486e93ab0f0d4f2626d82d505c62b2a014c37b015e00a2301c6031f0d3356503827b14c1180e788860327922dc666a8b70a7931bb437d84e117ee07749e484370cf5531e78886ed0df6180c7b384e103ba19ec21b91c513f900a601486ed22454eae4ea8acd83962b3294cc9f7138e27cc837c1cb0c9e2b327b3ca1f1ece28da526cbf713fb29344fe4bb7976e4a625fbd3ab04fa09e45fb402980520ba47d64bb7a0de0a145db53d38a3a2d7a5bcc2850f622de43d680b708ae4f4a9d5cb5d050a2dfa94cd54114b12936511827b14993eb67c385b91f5a45fc94c93ab17c209e45b753aba53213849a7827929ae2fd29a7d4d716f94a6694c827929ae540294cd4d72a0d45fe8bf8a3509c2535c525517f89be138ca6b8a309f5b3e1c7d6908b1edf3dbc5f2827916e5422e5c58279180d3dbe26e8f6f04f2535c5fc4fad8df628e445b8a5b117213748528675149d3e1e7888f871f5a41bc2718b70a0df301413c8b889f5b0a1413e8b6109c62d627c3cf8714b2138c51b4f87aa82138c50f8f6784f627e2788cf111ece302c13c8b8e9ecf3eb48454f11aa7e297a5dbc27d16c12b2e3898a0d03a21524413885b0ce64e443268bb7050a2e72506c713130a21844158549136b074ca3749858ce64e4446ac64d141900a617480289123113c5234029959616e4a6b859f04122b2c2dc860f0bea081416a86f50dda17941e393ab073a0b8c01494b50d8a1b2c8528631063e224433888630f5e26144b2951111a926162f294f129fd22464da8985124500a61bd840f0bea167c1e380950dea179401481e903d6093c1b0831d02a241ac0b480f509364a64448896511aa1c548bf4891a69e53fa014c37b015a103c1ce85f50b3e0f1c05385f10c1e1bd42f290a51fa63d9c18f824b06c200a4a67802d00c602cc0da906f09364a644488f1126a23e1ca6380d5267e54ec5d954c7948228d41db8a4a9e233c44a765299a81a531c9a891ed1f0e312461783b718b13d9e1bd85e5049e08cca678f6711224a64758948529834cfc5135485a90a09e45445485866e274a94ccf9d1ed63e6c35c94ee912317949a7889126a24a64a7a534f8e2614ac1b494eb03a64d4494c95330c9e522c42c88350d2653a49fa5299a69e117422792989ecf5034a6394c123da3d9c7b1842118914eae16a8daf2a6a0b8c51c8a1f141628d44e5864f03a62b3619b93f49597167c1bd86fb0c0636a42df8571014e02b45658fd7290613541e2938295970b8c10486032a32546c2cf85bf0ae236a410286f50dda437416a837b15962b3421b843d0825369622d845f2a3a53ec5134acd85aa))) (q (ReplayFast.packedGroup 6 0x7445bb82d91595303e37d86ed220a3c445db8101136a27f40e882d515973e1c56549fd8c6a09e414282dd22822a14a4d8177170926d689682852a2104063769105176e0deca98810119aa54b4376910525823c441bd80290dea51248de89b50a3a28948d48f7f04a126d61bd80292a0a1bb48828f11258251248de89fd0656054c4da86fb181e444408f825120120a2c376910525820cac0a987131f66541437a86fb041a172c943913b05fa545c28c87a12a42289441586752672137c5264c0f945227dc78887131b4a2ddca4f85470c163d6a4fec6ed220a28a44fb92c128920cac0a989b506d61c4c2958fb305aa0b8c5bb864f051a527ca5a946b2646288422a80b90a921e5c26d89fd0232303a8dec6ed220a0cac0a987130df60b74a6287ab0f4e1e543cd91bd29532ddc171911105160bf41068250a89718c436251bd8c9e0a348e69241058246b417e810b13fa096427791e113fd0406376910525822edc788802929520cb434a8101237a21a483f851b225e28928dec6ed220a4b048de8695065a1c4c29586f50bca1bec3cd92530c9a193c4fe8b770232444408f828b201240d418084d9144a05449a3843d0a3146f634a832d0e2614ac37691050dea179416a82e316ee193c8de925313fa21a4a25907e820307543769105258218d4389852b0bca1bec16e81d324aa1eac3d3885b24a64c8432789fd16ee19d4171911102020a72a98c6ed220a3ecc1bd80292a0a1c0c37a87010df654c466a94a903aa05741a7920103160c6410e810301fa3f4c89c81c52a6b016406092c511c60a6aa54cf110c6a2edc38989b5289214841a28f87295154c6376951f86f61bd490d54fb8c9e2ddaa24d44913a953e65db95250a421d0c8a381530f4220ac3b59151019e4c92960d2c1143553d622b845d17b5419e833907ea9e3115c5ed53eb876e13849f59206993332649f84df79aa237dc0658d8aa9df07a41264b7b868a28b2522ca4516f609e45f842938526298aa75c28d10e653663ce92208cdf179437d84d509b2136c1da866f27d74fac88e501f8a420d148a8882510a641fc36c870d203d028638980a12979503e22e940ea993013c0f854c788ba115c5b454b793ae298c8f69150a923302413c8b8ca8f32e9c13c8b48a8bb4a1c128545b84f248fc5c2935317ed512609189c8a5833ed450b4793a5821e4a5bbcb7729d548a65f38bfb09c248a2a0fc32b065a2a9aa08c279039e0a4c5a38b55249e2e029e9c339065a2f329d0c8b1123a09e44b3534f8e2a54c2977cba104f22d0a845d08b14b54b861a294b6a47f18d438481cf05ba495464c9206a3e313cc0a451eba8b64fc2896d51104f22e4286ec2d9174d3f6628d8a9e97ff074c2a44b7996f211847ec4b798a56179437d951f16f22f2c8f0920b17fd2de613c8b789fb307442f286fb050a09f4a928b5b016e4d5c8f093d299ab33545164c0f8bca1bec4e48a1723c20cac9058a2496ef48fc14290dc95971c4ca92945d2a2129f6a05802c941b09e49ea832116a91e16515949114391b4ea7c88b88aaf2a9413c8a8685f73f642a34293972609e460740298dda4414014425f8e26193426f92e082ef136c26f912d17ed048e13d89c68053048c2ab80290df64b1408b81dd040e13e40a6412380521bec2ab811f292a167c04a837b0bca28342dc860f0be217d409183cb05264b148888fad03da081ca478a7d0da62b2c5bb94cf17c22d645ed8bdd214a14ac38981d106de02d43268fb9297a4a3c5e2882710462094127925310b61e1441a9049063e2f9c335825f05f60d6c158817715312dde2fa860f23d62fb499f8bf512ce0edc5bb90a50c463e3a8f5c60f0e261174909882710b62ddc91b895f214a188c7754b7785624efc77284a11c552b2e2fa8bf917ca2fc48f894d88da7073c13c837f05ba46ec8458b8116f62dcc8f683b70da64b4425f8f8894fb17d45bb91eb14fa2f845ed8bdd0e26193497794bc94fb2b2c5f6933f14fa2fd28f5cbf917ca2fc48f88a7c96ef17d40e7827916ee533c5b78b69214a115c7dc915b06422d325bbc5f515962ddca64934e9597117474d4a7d876e3d22149c0290df6155c08f8a0d0bea048c2dc837b0bca4b148888fad14a229f416e829294a328ac50f89f71442289c51180b9089e1c4ca2442938bea1beca4a85e514fa29440e98293114228c4852864d1f724fd41908a1894a3292c3268acd015e274a149c5f50df65254528844f014e02b44528293214929460e9915b0f0e0c7c19c864d0b5a294253eca39140a291452d8a4f0e365042506c37b0b3e16fc2b6951b1f6600a437d8557023e525488886f50dda02bc05380ad005a5484362828f0c070d8412745578dda155c26d8fad03ba19ec3078603298d155e3768a7d03ba155c53e8a0d00523c449d08aca94fb283401485e523d616e42fa8a7d283e0b7416c8b9917362e8459e871303a223eca6b8b9ca89f09e49d3c2d7168d29f62fa941f14fa490c2fa85e529ae261253ec37b039e09e453e93a7066e02bca9a4a7d839e09e453e953306724f54a838b42a83f17d42f294d729dd47ae78891eb27430b7416c923fa8f22e8a8f5cb711e222edca7d92990c9a13bc5fb45578c1e155a506ca0d1b4a00a4565c4f91d3d28366d28029159616e45064da59b4a4e845154da585ba47aa506c5f506f6) (q (ReplayFast.packedGroup 6 0xbe63ca85e50c9e4d6c41a82f91286130c5e34805921a2d7459e84c3898642923f1c1d10b7217d413c82dd298e17cc2f895050df60a4c3f184df122e1e123f1c71322b615241908827169e2cec261890882af19bc3698177020217d4376910506f6422c8f68a45237614ac0e887e3179a2e941b5815716822fe40888771100a445c5f2415782a6055c5528c0106b641023f1c5e50df609e4a278b55168e2834146832109b61ec43d587ad0f2a1fa48d6842d20b62e02337c17702020dec01495050dda441433793a10b721e16a5a90a48cdf1e14080866f0dda441450489f70b724dfa337c7850dda44146d2817702020dec2dc866e8f0b1bb48828da50da604042fa85e50df6422c5228a051456287450991ed01721c6c0e9828d06421e141c084db0f561eb43ca87e9235a10b482d8a4e8da71bb4a8f81768cdf54b452845578f5e53120bbc37b00521bb488286d302ee2fda149c675292d05de014837b0df62e544fe86d3020217d41bd80292a0a1bb488282930aae4e849a7949125de0db432782d90fc605dc5b0933f0bea1bb48828bed0c6a4d3c2f286fb0cde261426d84d7076a4ffc88e49858bea2fb4298934f0bca4fc442c88350d262ff42468a1482ef18d40e7817724a91f8e2ab89fd020217d437691050fc64cfc37691050aae1f8c5b081010bea2fb45fa89fd05264bbc16c94910c6a4d3c2f293eb17c11f8e376910513fa155c149949104f22df491f84e116dd155e14989fd0da604042fa86ed220a00a41bd8557130a53d44c281d10e2617d437691050bca1bec5448635153e0b6459e8b9b016a1f8c54583450a4245449ab8827104a0ed442d8853238a41fc26d94a2953f1bb488281d10bca1bec5b480b70fc6407c545864f1706136c8f084d7153e0ed428d93a896d317d437691051736193c5c184e317b52a264c285f50dda4414a3c90dd17e602842718be6930b17d413c82dd298e07442fa85e50df6261419c925527324f543d684db0fd2135c1da8b69016e10b24c2c7e315124e645ba4557852627f408085f506f600a437691050aae2614a7a81d10dda44145bc8b9d0c9e0b64a808b838e264b1a5bcc63503a21c4c2fa86ed220a179426f8a470a920b6441388230ffe1f849aa498593fa0a4c16e837b005204042ab83391309155e2fa86ed220a179491485f5281e09e416e8b8309be095418f93d4852727f408085f50dda44141bd85e50df6422c8f68293148a46ec0e8870d1bde2de41a785570a424d5c1da91a49bdf27f408085f523761bb48828293211647b42f28def0b723dbc8994def84f2513c19c8b8127aa13745b949fd86f600a437691050da627f45fbc25504a20d840ea9200857b1e9c3cd8acb057927f61bd80290df627f45cac2e3237927f64fe8b41820216e4a6b4a51a2fe521250ac5b9214927f6376910513fa04042fa85e5142a289c51184df14a128564fe837b16822de41a789d3039628525bcc02904aa0dea5a0c9fd03a628563769105020217d46d28fad142a0ce4a7649fd820217d41bd80290dda441437d89fd05aa46f46d249fd94560a4c19c908b0f621eb441594b70fc7075484146d3820217d437691050bca042c08c81170da61f8c4fe8b4105ba0b6486e92ef172a2e6c5ce87090a5607441b5869508ae137c32694d496831bb4882837b0052040408c81170da61f8c2f2810b13fa095418f8984948f1c4c26f9387264126162fa86ed220a17947d68a4724862612523c279039e54cc91f9507168127f6845829327a64cd4a08870d179a2d945fc8ba506d61a541468651106e21cc3ca879d28760b123f1c6ed220a045c3698da50fc600a41bd825506c227f4105812d1f5a3a7a4fec029024e4d2a369c1170fc604042fa837b00521bb488285e516f227f408b81192a0a0944105821d00f23f4c36993a1148e53f24fec37b005209541a7831f022e046408085f50dda44142f28da51f5a27f25bcc12b025e0b5408b8119020217d4376910500520dec2f28255063e0d3c3078fad1aae27f68378a508f2754640234743836606ec0498fd28b5b1e4c9ad410182021bb48654177a7f21eaa080c6ed220a3c44014837b020216b40bb952d06f600a437691051e2204042d681771f661bec3a182e32222047c12895050b96545ca5a95208e8716b437691051e2204041bd802902ee2edc4fe8b770e865494195871302a652d414c828d05b20744128820d16f20bf46f787a1019e20ac7c3854896f30a3478882d90c9e2edc38987030df608342e5823322760bf4044879f0f2a46b49ad8bf702161f0409e814109ae0ed45bc84371f0e355a4fec6ed220a1bec13c828505ba52cc5a98a850f62054c3d587a70f2a1e6ca54828d235a4d6c8e68bf70216519c5c241778dda44145db87130a56179437d89b513fa07540bb8743065a1a543d18b77022e480412852c1820a4232900c7030e02172c119913b011207123d1c36b0c9e0b6414686e70f321e8c607d35b1597067c18041778c6a1bd437d8279050a0b748a08b8502ee516a4fec9b5176e0d844fe82530e86507c10694f88b5b0dec01495050dda44147d98c0f15960d442d64c0f8dea1c0437d81d502ba0d3c900818b0632087408180fd22723f4ca9a9202959704041bd80290df6303c56591bda22244b6128830504a92b2e37d86ed220a3c445db89b513fa) (ReplayFast.packedGroup 6 0x1fba9e9c80b09cd4f2e03e83f2a74b3f849ca53a182e214929cac52d0a5e037423d538d87e64dfe3df8816a6f3039c01653658e5615429abc04d07754d56391838a87ef170c1fb407589ea01d29a7c7170a8d435e0e990d6a67f0dd432c8704a66b07742a945b18b6e16c42c24faf9f5e0802990cb170c6a2c5298ac65f09ad4bbe1ed93faa3b70c348ed52c79c4a49b61558e80a48f491c1355251a2c20a6255cc471232918a61db8ab88c4b18a43128704a48f02ec1185243a10e168c57c80611fd948a63f687b6a403187c30e8704a3e71a84a4c51e98d3e0c7217fd1f305fd46fe392902aa37b13ec91551bb8caa194c2c251ab85ce21f27fbd2bb1fee0fd28b7c659272544ae38b912aa2771c74362512b83a211842a450c3831a3eee04a8c8680eb195c26b407380ea00040394b23803a0f2a081c1d92256040c08c84f3247644ec2a981b702b611ac5918fbb23f9413e2ba856d0b7d3eee1cf805700f2413a7b3c5ab0e0927969ae85be8207040c27c90c28207443c96589e51ece416c89581d9242e3eec8b7815d06be064c0818077181a45c27ddc9e522563eec0ec9217259614cc8d5815d2406063408b8115024e3eb42b494aca357443c7b389e506be46ca841c5730b7d3d9e4f2908309f207640828f66a2ff517420d508393ca44ac8b7815902be13e40829083076601dc1ce950522e145be0ec8533031a400c09c86f10aa9456e16c8b76a0df49448374f67a0d606325b8cb711ecd44ee4f290e6a26715cc2b585bea25727940da90e69f7713e47dd50d3a31209bc30095129f77076490b912b03d2434c08180fd2266279496585330e5e155486186ed2276456c0a68fbb20b6053408a81e9100a46449fe515b84de049c6d481f5226944ee0f4905b216144ae4f28251225544d608180fd06ee42c489d512ba25613f489a513b838a056c89c5135a1a6040c07e92cb06f6492c1368da9216144ae869810301fa27940ec85550dda416c925912aa1a744d40ec89e5031a44cc83584fd21a609441bd50d3a26a18040ec89e5031a056c0af913320d64d2c27e819325964894a8c90d2a26b07644f2818d226606d4137934b040a0512899c9e503b246fc27c810521ce1bb49a581b522de052288ed24b005a42c402a826ea1bf079c13850dd80ee4e32869c21b23d1420e2589315095141be5f3832117ad416e1d0839d0835410608b8144a03f0e841ce84129f5b082c2d285be93cb13e44f24b1994be09fc59a49e5a5960764299872f0aaa154c86186e90de21c9c226846b081a43cc4f285a31631349658393cd18152c661cf80a501562c8c7e9937715f22c62591c579297d27964f28da9164630362bc85710b7d2c8e05280ab1fa647f258cc0a5181a051a4f2c6eb238a1bc43748707015e3f3c80f80af012a279405780a501562c640d98fad26ca2c8c7e94b19815e029460692030292080c894926c96031934270939e93cb01946928b01034a279405b8b1915fa2c8458f84e1247d27964f289ef2796279a580cb0106d241044f289ed13de27a44f389f10a62179c86986930c9a44d2692c31f15e605747d64b0195fe2c1457e8b0116122c1c297864d076e13842f390d30d26349489a5041a0820a1416e8b34a03f06ec104901ea083073c06b90df0701407e08281489f9f3f3c9ca8afa9f9f3f3c9ca89e29f9f0a149ca8b129f5b400c0c748eb91d623b40164f878aea2be27b7c5e7290d396e1e6805b0efd16b61ad86cc832f06640cb85ac95971eac3d387950f362b2c1604def86ae45326e8c5b30b72411233dc1dd09fa1c9c33d4c0d815e3fba5fbd331035a3fb25e6c59f25352f1e38b870d18192e965508c090a3e2ff25cecc6118da147c5624b9b8e264d3a5cac65b295d2de638894aa96d317bc88e4b4f8cb6491a5a3c6a1274919d632d86749683198ca0245038a5a140a213c531084d12e629684b8967746dc8d54a9fa36e3f3a54ac039259929463f5883c847f2944124823f1ba129465288dd69513015c9a34a7d8366145240cc8190f6d294612082491cd9291619d8b04942b3b0c71281711bb1003e027800e941b07a412749fd8096013472d49fb839a50c24c2c11909b1242613189fa900b3f4c0a647e5a6f221723f1c1eb14f91e966ec83d51bb51e862c5814e8f0b08e427b474198660b6c5d6433b867629c41918a948da7055428e93268cdf1934a7b42bf8c9e0afa19dc33b064a2bda260c64d098112b607884ac8be7085c0ae834f0635155e10b8351049d130e34981550a3e142217cc7a50f4105de073862e82af1f94080c85b246d00a637690cb005102862ab8862805304042f8837b0052541437686f50df605dc05082e3022e444408f86d32a2e055ca49802309761b120abc56f2a0a15b4a90825081431bb488280a1020205dc1bd80290b7254149d087848143055c33786d302ee04042fa86ed220a00a41bd87e329ea0dec014950502021b4c33781570b7205dc3f185f30be21bb488286fb01420b6417c829317390be61bd802902021f8c3769105167a17d45cd871303a2179426f88fb173102861bd80292a0a0404369866f02ae16e40bb87e30be617c437691050df60a4ca80871303a217d42f28549104e208c3ff87e1100a0dbc05a80a126aa2e72050c71303a2152441388230a5617d4050811105f21d02050c0a117d1))))) (q (q (q (ReplayFast.packedGroup 6 0x1204916546b8e5611c430942fd82a60bf2624c1d7189151a60b184890a25519e183829ea6f300f49bc481189c61c5c22d94688a17151c408850a86031b64180545d8e26539aa2dc72d07154d561ab9354865b0cb460747fd845602243fe54578b6a16ec2c242498492375286fc1e921bd503e32c82cea807196443e51a388624bc28ccc5ef28ad003e0f0800ea02f14dc29c8518982310841eb84b518213f6e30b847e9a1f058c0794c0f85b20a3432786950e1218d46078fda98a70ba480b419785b20a340cb4c0f8f221e6c6074c518a4207348e14b3b8cae1342322c6450c7a1612231c3770bfe1c120cec46309f2067228cc5a3078d118e0ce81dd089a154c0ce416782ce118a21ec03b281d0676297852b0a62067461d8c15087a13bc28c499b8022421a21ec52b033a14c44cd898d131614bc61d852d188210f424f84810766123459d865f03664782624c35522b914660ce851925e2343a60ec119135307540a34529a3321aea0cec44d1892468c60e819c878713e4a3c419d8a5614b42268c49033a516c4cd89a9135614bc62782d50dda1bac21e8119238a41c41e183c5093a12141498149029606b403c877f080e00b20cec52d0a563074612852928063074624852d033a14ac6298c5118c1314e38f872d18ca314c5fe5403887a18c437186d70cd9314ea01886298a314b4295945c983b3124296852f0e56314c6288c1d08be2922629c4f328f114a66248c53089a14a4279933498a714b4297852b189e1c9c629452998921bc437686e9087a14b4294852b0cee318a8cfc6eb20e143e622194670efd3126295919f21f214b46248c24a33f51ac22683fb0902467a8d0c3fb234151ae87c852b0a5e14b4627843d089a0fec8cf8499082543e622690f8a89f0fec209538385da0e2a919c5a324ed3126529845f1fe631824cdc58f087b1134624843d0aa211346249383087a266c37591e10356154a4cdc44d189210f4298852f133615443958c3d147a117c608499b887a489c9c145d78bae3fda231c163005910f69c18c4908c614c4297852b087a30ec4c5898d1336120432f848d8d4212346938584933731242958531087a266c29791c518751236246944e933714ac298843d0a5e30ec62485a3133648cca27c65b024148ce2958531087a26344c5852f18764e0c23186a10b0a266c693c4010a21266e2409382887b4e0c21e84811335343e6878d1707a2349a687c3d707ba343a60fc6ed0bea5074104868e933714bc2958c1f27060fec4cd852f0a561134a35499b88c611342d183cd00b648ca21ed38307f610f228cc5191a2e0f7c640451987c60f7463d443d887a4e0c231844d133614640da9233a89e1dfa4cdc44d270614bc295843d1336267423186f521ea1a8221ed38318921134a4394910df61bd421e923309a952462269383292206eca425491889a3124a43938309aa1bcca33948587f61dfaa33c1b5087e14629c1cc490a5a14bc295844d270652146278c2528ce524426a86eb14a6117c3098c60a8cf5214a3354918a5a14ac2978119189d521e26984d103761bec2245383a70652166249479889a4cd29c1cc490a6214b4297852b089a313c6209479078a52140d680bd087e521c9c18417008200ec8e953838a5614b44d4852f189e0e8c9c154878a5614b44d4852f189e0e8c9c1852d0a5614bc6278045007e474aa42c5310a5a14ac620844d28ce1dfc2978c4f28f20f0c4d483a308c60ff42c2852d0a5614bc2418c4ea8cf14b42958c250a6231042fa9466a8f314ac2968531188214bc62783a318921134a3c84490df64712a3cc52b0a5a26a42988c410a5e313c6248463089a06ec98a84d70df6196c22183fd0b0951ae22185f51496117c62b519f8a22144c37a919ea23305a488c4c4989de3122a2dc52d0a5e14ac2778c4e989314bc29584f9089a31242988c3b08c6513c3bf84430182496aa27c52f0a56266c2988c3b0a5a313c4ce86f52646121c28846a18d421a942c251378bea1dfa624c5310a5e312489b83fb0a5613e461d4c4989d6513c89b83fb0a6214ac2768c48a89f118c1d09137080214ac29883fb09e6262ca1d866719e614a431a8c4b0d3a12047f481b3036e13642d185bf26561c7c3825137a89e13cc296852b28b633cc61294670a5614b463191370c6a319289bc52b0a5a14c489b8c40a8cf3184a2ec45f14a5516e27a944f8a5e14b429584f9189d42662c69098a89350742df85a3089150ee2d0865b0b09501638f86128b0f14c429685868fdb1fb43e153cb9012213a9bfc2570b5d118e2c88462990704e465647b58f6a31da42ed3eb26fe148a3f5c43f15f1118e2318cc48b0f1f0c39a87d90f660fcc00183ac88cb14c429693ca88c733cca02846308ca161c42e8c7688cb1ee440d8465190a148c64144658b0e034c232446399e6501423147b5993604e4670446399da161c2318139074e1ee440d880b0a5e14ac27385231a85118e67685310a56326c80087b50fd6118a84cc3ad21325046296852f0c2e11e2232c5310a56119491483a6a66f14b429786170a464cdc23c45238a5a14ac2915405a80a3312a07c087005950161ef83dd07a2338463b94051995148e3598522a80b15a42779276a7ff1fc440344638c16118a9fec80b0f894fe604080870efd4fae298852d0b860fc23f7c06f0e96) (ReplayFast.packedGroup 6 0x1bcc171911089730404486836f097e25bc14387091f123cc47b48967106e1b9c21381531eca1dc4797895f10721f4c1cf851f0a1212e425e84f91f2520de296853112c6489c4ad44279ed2259c213895f023222b2213c427033225ac25f896f0e123cc4080890d06de3e2414383a30742250c88c89630a5a20dc3ff8b0112ad109e4b58f8907460e844a1911912c6147c0aa84bf12de1c241438101121a0dbc798852d10721f4c28490eb0fd21b9c7b489671eca1dc4797895f0786109a797c10b115925ae080890d1ed2259c4ad8f2f12d609f444e4f8987420e8c34a95689ed33cc425f896f0e120a1c080890d06de0e841d1852b039a14847b48545104620ac41c92532ad13cc6080890d073e0e842f285e90bde25acaad895a897f3d94ab789670e1a148479889630d2612fc7b4d57512ad12fe0aa956312be07342958101121a0dbc2a28fdf1046203c28484bf106a16f42f4896a9ecb040448680b511393cc6ab78967073e0e841d191190a2246dc37a81b50896256c4a183330a4205b4356839f07420d843b48f6508423da2797c39f074217d42378442981f446c6d448df85c226bc1828388918b234c46288de957302c411c49af83b60b8408b9521059d22f637d826a915b0e7c1d184f309a522661d083a3128a44644bd48898e46414a41ec9350f162672080c101107a26bcaa88895117a4b2445c864f135e2ae445887132aca2294298858100560e7c1d090612ad62224456851d22fa0c7c9ce834d11320a349058f2f084a3cc245ec9af0e5a42d445e92c9117226bc55c872d0b0215bc1d083a3181e44647e688d30c9218d477e4c0f863e22546078898935f26bc6d44f859112557c45649af916a559445288a108a20e7c1d083a32ac622a41db8949111226bc8ca8f8d1f0a3e2445885010a4222b495e88bc935f11cc93e872e9293075c908483d820220f483082e903ae0e242c0856f073a0e841d189af0c92252425749af83ae47ba4a4c18908352316ab389b8907b040482d8027003202c4462910f22960254464883d135e25246f7895292934544412904911b6483c9948948935f23248ce81c902a61da419589af0a3a4ca486d876720921e6c41291cd0a8e24e438985bd127926be1d083a31bde26bc88286e90a21236e18f9498907b46740e4914b012a253449a8def137220f40be87670f360a3491048c9873a0e84aab48c5804e006482d80b12296467446288c92ae64b2446d55739bde0cb446f557187420e8c8db8511036a1bd4136438f8dd20e3aab3c51d135d543674682a51d4148668318472929325240a891b691d31c8c882483da29620f2469c8d30a3e14844d548d391ae146c469483da33a20f446b88c9118a146c19688d311b646dc0d49210907b147c29089ab129a24d48db832d035248444db478989f2129a2a1c11909a50a1e1cf83a30c9e1934495878b12bd0406ab98605113a55944ad8257073a0e841d1912512ce074422b841b012a255c08088e9015e2334143897324321484412904902fa16f4a864287aaea0e841d186ad050e1474ab8428788ae074405b854310521d6c06b9567050e177c3c4883c820355cc892896707420e7444e89570836009c00c8235016255d4ab2895b08ae0e741d185bd020a25bc25484af0e2650fc2778631104e04044af5567873a0e7c7ca83d51f0148668a892192acd55d61d184e309ba25bca63895eaa1b250c88c89632a1a4702892c72b2249407e238901eaae755ccaba89732aef1c848655575aae61ab42c0856f073a0e8c27c84a72ade1922ab9d01f2aca11caab8d2bd12c555be0ee9216aadb190c4c9556b87420e8c95e55658c025592ab4c9430d2644644b1556792c6557c46646d5876e445c26e86d4aacb0e7c1d080c30895558e1d194c6aac317d4221555f82be46daaaec89d11d209d4486555b88da110aaacc0c30d9d555e2268412aaab12ec80480ed1fd146161739184aaa70754901555183b61cb41709042a8e70754a39554f88da4eea17fc69505fd5536a639009215d552eaa58e350552387aaa5c2a705663a42aa4d1b1268e09baa6fc7b10f56216ca6f84aea45348a42335547a59a333aaa2c2dd2075550e22e954189c60b749ea50b9869e42e220bc439082d54d617090a2aa570594a9550a9839a1474854553389de41c2a98c08f081154b62d5865724ed54962e7830d04652a262fa8a88a58f4b1c7635471a67a51c29f7d3ef1dc954863759042a71327b49c48b2ea52b15ac94a551f93aa09e4542551781e23ff2a7bc11d29ed31c632b8c70a9cf02f4a7355118c7619042c254fd86aa41f29e6d35923c5443623087689a4b075489a81489633349458c93cd221910fe1a28bce882f10fc20b54f98dea09aa959c723256553de32b84d4a95f15eca5754f58bee00a2a76c255010a093aa73c4070efd53568049006a98f046432b84f509a9109e1b7842716d150fe0e8943ea97f13e499a42d38cc60b4aa5bc1db208152ce10f86a7063952be10d887aa95b1c842aa54ab88624eea9e9d3d30f8935266a49028a95310c41e554a383e609ba8d5c6592355527e7ee83f6a9330ba4918417d82a60ccc0be54978bea0f1422453838e524e0a87ec013007643f2548ca97283e2a42a49c3a5083552461ab838e9e470a347915179a2f2445a8b2c53722c9521e1ab915ca8f3)) (q (ReplayFast.packedGroup 6 0xe7e1cf89c3181e12dc14381e505ba1c543ff89a70c9a13e44dc898903a64e2c213845b13810e7e25b88c103ca0e7c3ff84f9106e12fc2a089a50ca224f4431828704f222e22a0c7ff0c9a193c49889790ee2150441787af11a20a1c431c2e110c5234619c82dd0f611dc622e88a8897f1ffc25b81e509f220dc38688d311a221844158541089a12fca5e912b08ba1dc44c144bf896e12fc85684b88a831c3425b8541287e12fa469c39f0ffe12dc0f284f9106e1c344d2898711a6235c2f780b925a1235e1cf8995117209f425e89bc91a7117445c48d1896e18d433548638b0200ac4684837933a26dc25b88b1247e12e21cfc4b7118207943ff84f9106e234c25c86350e1212dc19c839f2aca245c48e91d1240d0e7e25b88d7073e26744bf898d27e2218443188030f5e2c040cc925491af0ce425b839d0742555c9ea48d3896e24944db89872aca0404a288994906f160401582d511a6249408082d7106e24f2469c2d50b0200ac16e82d902020a1c48288d1935e423c91848c18ade1604324839d074623441a283431182041425748d1897216042b7864911a200ac1ce83a107460de447d890d095e235c08288d306ce446414e8fb6921b12dc49a8273123a551449248fb8b0215bc32488d1121a24d413f88fa926b12dc2c0856f0afa15dc47b954511f92436013857d073a0e841d184af020a234c88c82312ae123ee25b88b120760b7445c48d7873a0e8c253813b095d23461ce83a30f11109e226844f084e265a462c5ef11f521a60e9878704be193c498483d889e43423ffc4ef12190e7e1cf83a30c9a193c41e4767866642aa262c7630ef912de26d890d0ece136c4b384c5096e16f44d944b78ece136c4b384c5127e26e44a287ff11ae2344297858100560e841d189430e1612dc88c8511129a0a7434890af126a1944a7544b78ece136c4b384c5127e26e438589430ffe235c1a283a3073a129c318894511a214bc46289ab02aa1a4c839886f10d21f4c25b88348ecf14eca8188d109ba1ffc4678767063e4e0c19b82868ecf234426e84db073a0e8c3b3893f094e12a431880f5131214740e6870d28a924fe26d956c8ecf24fc3b3871b113124fe26d89928ecf190c46884dd09b60e741d184a9127e1d9c2908988927f234426e897a8ecf03d431883a1074644648db851125ee054434890af264e1d9c3b5879b10de1aec4a991cb127d23463ff84db073a0e841d188d1094e12a431880f512c626740e689670c86269c290870d068a51544cc9119128e4bdc8eb90af051a24c24b3d50312c70e8c26d839d094e16042b781dd242e52b432447ff89b61ffa4afc2d724a9256e0ea818b12af06cc0a440df89d212d406f861b27fe11f24a2c36906de040448e49438bce17a44c69565123924ce142827d02020a1c9648924925f1fa4877492d8d261c3c35d492b840e46aa486c39f0746150a476c1b90e09220e1d18eed07423b6c1ce8ec11dea220c95092ed1ded22b632c82cc913b1ddc1c945ed82ba0c520f2c39d1d820e8c77683a11db63bd426082071cc622746f185ed03c9227628083a3073a12a42608137020a129c2c0802b0ade009c8f18ef725da4a84745829d053621f4a0186eb0de6486c32441e5873e3b3c2ce804f0b0200ac01b807d268207943d98e8b0eee0a6c15a81f091334b2414347ff87460e7408284a88f3b1a1498945ed8b163bda260c39d09823b022f5d56f08e5141e04d874f0e8e01aa260c5eb098204044888287114209f488d8982898317ac1bc84c1113a23b4758879d0bd9130626085eb073e35cc7678de3009a032ca3a8ef6898317ac3ff8899063e0e841d1889d11da02bc6b98edb1dda228446785070981227613f88a08fff17ac3ff88cf1dea557c4bd888387420e8c76d85011dd91ffe6b98153063e17ac45084c18bd6072c26083a104fe0a1406980cb13063b6c77b8ee508e2170c7d2897f0e1a412a3cec287299e505419c8321131245cc4a245ed914217ae1cf839d278513163939122898300cc6b9406d8b1a01b223bd021075910a637986e90d1d0e4e2ce94c8821b1bcc363406783a21c6c3ce854910521d6c413885b2aca16f403380692916265482d80b7012a035a034c06703a21c6c2a488290eb601a406b809520b501a62fb9565016602dca51892e80cf16f40e8871b0a92209c42d8067130e522c44e892c80cf16f4ab281d10e361524413885b00d2019c456956b121a227438d8393073e0e8c49e892f110624cc495810d130a24c2086c1d10a92208c3f0882710b61ffc3e783b7098a2c0491b84c1021a10a41f285eb0bda163423b94229257192c16e8786921b16f4ab2871b073e0e8ca4589950daa2694466c11909de134a456c5bd0e36270c44e948b127d22762c0802b05c620de0f991452146085c14e479d889a117422b8771884e25da25fc5210a363e1225cc56f0aee16fc88d828782023ecc14389730e3e22741ce83a12ad6416c80f841312c602544b3844d03a2255caba84b9119a055428e9431063e1b2c34f832b128512e608084b8897b11b42134287850e2334080905b097302bcaae44b7896e1422213c39f07425582143c28703922272143c427097e25bc3848f891e620404486836f050e3da44b3883710e61e74910828b0dce054c7b283a107461dc4797895f022224ac25c89630a22) (q (ReplayFast.packedGroup 6 0x108c15c881508e50ae603382bb05721d7417a8457102a22ca15cc2bb00ce0bdc0f581e703d2492c80982690df6179437686f5116602cc0da81bb111a0c74882871711360ae4140888a8573226c0e98897112614ac19182b9085a22ec1be82d721ae4f5428d84db085510b60e9836d06b6221c16b828d02a64dac86b879709b61474453842ba3c222aa15cc36d03d6079c0f48f2b1e2a0ae47834323863e1b9c3b842f780ce0bdc92586fb111a1bb4191910512510c8e033924b03ce07a480982f7057610ac4b481eb0dea09a40da831d12820c8c21682d505de25b44088954885b07a40f382690376492c37a87010dda404c28483770ae2082c978895513ca1b5403a895c88574fcc9254323a4961bb4284910512b10bde15d806705ee0a14178837903d20bd440a842b063e093c191442b816e074428481e703d2492c13486fb0bca1bd40da81bb111a24dc21582d505b6082c4dd92f100ea260436a899e88571c6c1b487b121ae4f543d684db0fd210b421583b507da135c28b899f135a1944088850285ef019c14281eb03ce07a4925901304d21bd4a71894e85eb14240f381e92026263a15dc42300ce20544d8924b115e1bb4142910512c90ae617a82f705720aec81f481583ce07a480947ffa3d20d723aec42300ce14243ff875d115d1ffe21180670a12118422c898a8f333a1c74d82a31c551dc644d8897064a221a3aec45511450cc6473897106622502191c8f912d20c8c4a745098186180486f442380ce492c0f481e704d206b437690c88603477c75a406786022384033890b04fe223a180c1e9049e0c04a82888f0a12249c38f8ff3122602dc04a842311860c7c033890b0396079c48784530ee21eb43ae80d700ca082c17790cb1246550448d47718ee20c0418f80671216108c46181cb2a4e16f4491450988461ab428446798b7a53d2284c9271186019c1b0850907422462211c30108464b2c48d44238dce108c1ad8679124d108e1c789070dce0c7c1ad8927111e1dc434a80671216073c21187a910a641fc4918fd11236435c22e890e8ed707ac0f48351214d1426033890b0396108c3d488530f5a1f4c3b587ab0f2a1dc419f81e702aa147c349868120fe05ec2848923055611d48d594c7120646b448a477180ce242c0f382dd05ae248c8d589028edb02bca8246e7815e53ba180c301123d1a0628f892c8cf3146c48c842782be43a2211c06712160ce40f581e710ce0b5416b90a312050e3e0f581e9069e17b2180c06712160a1444742ed86ae2832033c1eb03ce019ca9a890280cf4b24033890703d6248c174828d05b239f2160c3010581019e0f581e900ce0c5418b81a9071d019e033910f1235019e1a68927063e07ac0f4842711860e8448c86790c6218d449184fb05da108c0334679869a249c38681eb03d2109c46181cd07422464349851f0692238418f81550a52026444744238f321db40f581e703d21ca421488ad0d1e0c5c481864b0cae0c7c48a86d302224762033c3a112321a4c386851d039a20bc43888150a8e019c35d882d09b618c4211907f1245108e1f6844d0742246429681eb03ce07a43948429115a1a3c18e89030c961bec0da836d0dce1dfc2118912874305a41d045b18e264e422c0c4c7231115f618c83150b9e35322bbc6790d021c122b7c23b25f512f66188aad0a3e309225ccdaf097a12e41ee83d31b4d151600c86a30d4e16c2260c4c107b60f8c7c644c19b620f5c6d544bd897236841eb8da289730f6c1f183e11eed12de7018f6d02e238ea1d1c1cd0396072451343a183d607a4354831c873f072c0e4889a86fb224c44d88bb112e493c4534179803206ec05e80c1029a4de40a441018b1a0eb200cc179003100ae3f88d0280330df42c0802b0536006425b888302020bbc794439d8bde534a1bfc24b23b50df61be892b00310df600c84b709f613020f2c28d2665040600c8101113105e627d80188203040400c84b709fa0792080c39f2aca0dfc1be81010032199c1d18179249a0e844998991298e45bc1ce43a1aaca04049268019096e0e8c45288b1116a531c8b7941911520a1c44a439f803216f4490439d896e24e44d9917913410a1e8c1911682f316f400c41018032199c45089330b7a260a034c65905a1019e3868544804f00cc942402183aa062a00cc01911720e7c01082870e46076c00c911b292226f414188fe804315f42b78581003215dc01088fd073e55dc4db86ad096e22e44998279137a019c4924021803209fc45c401982f21ffc00c8027004225e43b884b711520e7c08082b50d5a0b74a0d8279050a23c448b8069134104060808287122e0b849aa827511e105e600c802700421ffc4bc87711262303c14382db10d1009eabb839e804300643ff899c80330e7c6d4871f003255dc458864d0b0215bc2be8577004223dc0bc8287039e009c18f83210d961a7c4a6417983b6521a013c4b7050e0b749fa4021873e55dc00c88b104fe12e200cc8c9003220dc25c4019873e55ac25b802b0042009c1ce8019074212f4450897b03a2218c475841b012a02bc467930f063e1b343188179148d218e43182751221218e13f8100897b228422b846112ee12f44c148378e26074c32694c28a83074c16e8a46897f1c4c99c41798e264ce44129049039a14740aa930f055a05e2213c34b0bd9) (ReplayFast.packedGroup 6 0x19c13e800e816b003c03380b504fa019c07bc277111502d60078605002e0d24211400f802e019c17588d9057a0e3c07b80f9001e252c1a4827912c9003e1f78347223607442958067016a005c18f836f110a25644a085ef07421dac4b0897102aa14748a8870d085a003c35e43ef802e019c463834904f2232a07cc0f707de019c07c827911cd0fbe07b82eb00ce0fbc13a88f487df0af403380f7071e0fbc13a88be87df019c1f7827511ca0e8447943ef83a214ac03380b5002e0c7c1b781550a3a03e447288ef11020d342f7890122a21c3435e8693001f4ea48e088230a1642a42e188350c6e003a07cc27500cd03de1c782bd05d6005c18f806706de221c451887f115e225c0e68531017217bc1d088ab02aa1474281888b06620d3445d91510e1a1af434993a92382208c28590a90bb2175441a800f8c66235c1f780f901ee16640074503874222ac28e8155002e0c7c1a4876b113622ec38d90d723820ac4854438f857a23641758067114e09e4281838f22362592281d11b11950e3e46c911b00ce229c13c838f11b22564281876912e1140e0e8806704f2005c18f82570e3e541404a89550b7a00a44b686130e26138c206850321b225748788960914f0e3c15e82eb002e0c7c033801f0af2221c45188af039a24dc44d871b0796227caa08503116e01d4453493785da1da445d438f91b20e3c445911b06610e3e033827504f2446c47342bd91b20bac00b8067126e0cc415e827912b2239c4b285310bde0d3c1ad894112e21a54386838f12520cb42de896c871f019c1b781eb03ce0b4c1c7895d12da137c3269059287d0af6198801703d6079c457889b11160d3c1ad889711761a5415e889305a60e3c45388b70c6a150215ec017063e019c16b828d057a1ec249bd11b11b3005c03388b3126e2364211827506aa23e249bc2eb136222cc00b8067084609d447c8357069226fc3b4894e85d726344598991137e108c1c8899305d60b7c4a789bb065a24da4c9c01700ce0d244c94991931a22cc0338991132709d447c4991931a263e00b83570845263639590ca931306dc0d790c2930f23fc0a3498580be4d0a4c1c92d0319260604885d1045d25fe75b82ab1cfd25ee060802c92f31204a5091e092ef111c9dd450b82aa0734285465b89a2471c32d829a877b4a5c1de49738af216942d18063005925be7608d7300663bdc9668eda92d729e45458a9b23322a724b4c6ef0dda07b43fb81c51f62045c47f93590401259e2c288750b7d258e2758555035647823e3c7c70725254e2d281e711d925362d38f66928f122c31180f2882b057c54f83fb015610524a2c2dd1932495200cc0191a49250e00c9510927f00648dc493d803252ba49cc01926f124d600c94568c8b0064322443d803210f2246c01909191a8600c86a092670064a1d41678032059a498c019223924b600c9170925700646e84927803246ea492c0192269248e00c911e900b006440247e380321f8a3a1c0190e85248600c9174923f0064991491d80323de248dc0192321246600c923c922f006489c491580324792084c0190211244e00c90389223006483c490f803240c2486c019230d242e00c905e920f0064852487b803221ea344c0190d11241600c9044920700647ea48ff80323f4a47ec0191fad00b600c802c8b0b00642c242c18f561e9c3ca879b058123eea1693b091e300641bb9359209a478a476c0190cee173c32248eb8d66177a3c2c26304a21e12470d0190bbe3df43598f7a91bf185c46ed2a31a364bf246bc1eb03ce394a469c1eb03ce428c49448cf9fd20d82464c1b711d91a0619f8680918b0d448a948c383b6237a460c69d0d8922e605f90dc916b163c5e645e5a44a17921cec4dd073922c62768c7091531c6c5ff48a58182525a450c5f7294522660769466912b1a7428b488f8b1a4d02446c72d2055220e17094b690e31c6c5e3437f810a0dfa434c5f929cd219e0ce8ca690c706746894837833a34ea416c19d19ad20560ce8d3c8f2f06746974771833a34da3aec19d1a711b9e00c825700ce42c22f6c44f25a10bee0e882fa8bcb172c808450985ba2b32281c4dd11890df612593f686470db43cb423f8642507a107c7152915005e0f4837d00ce0c8c00b820f1cd9005e00b86e7047d108e033842304f209f44b44423a756019a191c1eb03d20c8c8538067112e283413a88e486fb005c191906106fa0c841be81eb03d20c8c853806704f2225a1bec01703d607a419190a712820ca437388e6868f09e40334017941a005c11f823706f908fe445806704f2526447340178646453400b8067141a108c4734017846a07a40128017016208fc0f48e788663019c139827511350c8e19181e71cae0c8c0f48e6d04b2019a191c503064608d4a4c81eb03d20cf41a383310bda232a281c32300ce52641398970885b1a44349869529c110ae19082d71e450c8e506832300ce108e13c888a86fb019c0f381e91cda096472b432386465264033837d0b7a25a413e889a871f07ac0f382e511590df6a4c897100ce160c2b881e703d225b432486351e12096478b4323a932239c1be832284bb0974161437da932239c4b8838f068a232a191c6e711b90bde13b806685eb07ac0f3953480eb046403a42bb84d21bb40d69042857308d401281e9002e2ae2033c0670a12)))) (q (q (ReplayFast.packedGroup 6 0x4cf2312c1b10c4921d60d89200902306c47d747f983624cfa3f7c1b120051e760d8935c8ee706c4813476d836245823b0c1b124051c160d889128e0306c490246fd8362243237bc1b122c5014e0d880528ddf06c47fa468983623fba33ec1b110e916a60d885a88cef06c433e463783621a22314c1b10ced17660d890328b0706c480240e18362038229cc1b10e0907160d881c48a6f054c34a85288a6b249c347446787b2108402687ef08cd14ce0d889850795140e00580050135105619f90d68483055485441bf85d2504a0dcc3db038506c667481bf082a124c66e8533036206fc20a849f0dde1bdc36284a1202e090429b85350a7214046228c2b18aa0edc68285031a5906c60df8415093e1bbc37b86c50a6606fc20a84a1202e06c40dc8ccd19a6103c0c685830c521762299c5330d6633ba299c1bf082a127c67a450b8f7e1fc43b04415998e10540df81390a6631e42c6850b0bc30f542b8c033252514ce0df8415094633d220ac533095e4b7420a8c9c8a6714cc6638039193914ce6638533037e1a0c2c78241197a32741518cb926261ab4677858b0c6e21943db883f0bc2176c11a86050ae208ec65a4571837e1a0c2c792e7060a106c841932c8a67090465e8c9d055a3302285d0171999140e1588ca487df088c13641c3896a196c9409258837f338c80b8ccd0a66003c37787010c2609040d881bf0292410c1f786f703861b1431f84a50b66242c2c28405083602142e941c3848206c40df8149020a1bf40e186ef0bb20f4c3b6868f0a0615c4285836706c21044205952b12151db61e984a5198d1dae12a8251043e0d82299c5330a7211cc9268cd887df163c2b6859107dd18a629b85390c522af22b8c5711a190ea69748408848308141048241037e06c43b683a90ed6331a1d4c76d19c631e46588241037e06c401983e107521ecc39a9017199a051c32d849d19b91db6120849f198e32c463c9017199a0f54917476b894a051a39ec2b505351af697b818c8cb712d481745d98a6614d425e931f0a3a146c55945d587ee002c7ed450b9a461acc68f45038a0614cc29b8c3718be137463745038a6e140c27184df1845140e299853718b61384618424184821bbc37b86c505aa14dc29a8cf5196233bc64e85890bb2078435986370baa334c35e83990ee61eec80b8ccd0a06331c24d84a119ba142c67184b518a9140e1d383d30a05175667a8cef0d6617642c492e7196a175496d8ccc8bab18dc0f083970b3a08ec80d424199ea32c4677858903c21acc31b85d50cb6334c9738cb525b633341cb859d0ee6406c3dd82412002322c2078cc68cb733d42ea81e119de1af432d45d58c2e18642ea8cdc8d7b14dc29c85950b3a0f1c666465b873218dc67a85890ee61fe46818cdd25ba105231bc5c30b8a334c9738cb48c670f5c97c45d98c2a185c9678cdc8bab4b7465c459993b2274428d89d28b074c4464e457f83a6137c32689448ae31acc35b8d0a8a17334c2808cdc8a07338c39e8c9c88a34ed41f2442da1762542211c2470c19105698e8cf487df12c496784a68743190c84e439f8dd21bcc92b438f8b72241c3094359922224fa1a3c15f153e0ecc20a433186e21cb431242f58496061c7f242ed817a030448a42b981ba11f213bc65b023a134a012c58f0f39003e13b85bd05da003c03381e70572096472a400f84ee446c033800f12da09e445b400f84ee446c17b82f5002e0c7c198889b113e003c45781d309c6541a007c00f04ee00940f5801f0af211bc0ee923509e604ec0a183cd29990cc617b82f504ee0bb4007911b00ce0cc413c89548663193c94c8347016a259217bc1eb03ce0b8c85142f584ee224c88d806704f224a2176c27703d6079c16a85bd2236428c17a82ed05ba24a217ac2b505b20bb649d82d712d90bae2308a46857307a47354277981a4b242114025802e019c2c18571004a108c13b827d04ea0ae447c42778846005c03385830ae222cc13b888b05730d5c9648648804b003c00b831f0b0615c42fa82ed05d616f43248025116e113444f954105710bae2de806704f20bb40e8800f0bea005c2c1857103ce192401286c3089a0bac10582d522360bd2176c00f016a019c2c185710afe15e4457827504f223dc4b285bd05da192205ac46f01690ae644d82ed06b20ae444542f592da097c0f581e712aa25749e082d30c9e24a2175c209220a234c44d896d12aa0b6432781d127810af616c881081f30754873810512ad02d63958ff0804b160c2b894050c91003e007802501f202d422682bd08a646544ac42bd889a46544aa40b5816a115c229897c81f30d1c01240b5931611744ba4025804a02d488d88b2804b00943b6833111150096443839f113603e445d800f089a00942bf82bd0742102445586930a3e0554175809508310bae3878017063e07ac8c0852905aa543207cc00f114603e4457844f113d03e67fd800e816b003c05a88a308a2227a05ac45f08b225d2007c067001e09f405a40f79a963f742e340b5816a003c00b8067117603e444d835701ed077e24084d281f3019c13d800e816b003c05a806701f209ec033889b03be221c13b888b0a061da444b41df802e019c1aa80f6816b003c30280b501f222bc44b82f705d622ec21181df05ea224c1969211116d0bae4458605131d0af61b0801681f3) (q (ReplayFast.packedGroup 6 0x113449241f1846a08e44c59080801b07c424d84a50942081c978800d077a0fdc76a8efd1de637a47348ef91dc2102c7758eff07ae14f4067860b0cb61fb423443f7a5e207c425084a5093600341de820707ee3bd476e8ed11dde379473284b50816185c7738efb07ae033c123865b0f921f143ab873f0a0611f21fbd2f103e21284252849b001a0ef41fb8ecf1bb63b3476486690c2e102c7658ed30c16091c97e8d1b11d50fde97881f10942129424d800d077a0fdc6f08ed91dda102c7718ef107ae14f4067860b048e11a452888ea87ef4bc40f884a1094a126c00683bd040e0fdc7318edb009e16742058ee527de3bdc7e3860b0ef615bc15782a504ae39dc75889b91d150fde30b92f103e21284252849b001a0ef41038669096a0fdc272840b1bbe3ba446e92fd1cea213497287f12569139630b8e5d1bba3b7c12392fd109a215442887770fe21d5441f81ef08fa26f447543f7896a185c1eb853d09ca201c4048735109e196c97e8e66877b10442078edf1dc23b6c76b8ed91dba3b2433484b507ae14f430b89a525f900360f8849b094a128410392f1001a10441de8ed51dfa3bcc4258ef8877b10441cc83f71dce3bd47688eef1cca3bec21083d70c2e0784027859d0b8616241de43f788220fdc7678ed31d963b34334860b0b861624359861725fa346c2ed43f788220fdc7788ee31dda182c21083d70cd2305c2de8c1887ef0fdc77b8e6303c216742ea43f78c2e140433484b508f21fcc3f88739109a4bf473986331ccd00360f8849b040e4bc43ef800d1bca373c6f08ddb03c216742ea8de6801b07c43ef849b0942081c9788567001a3b3c7698ecd0cd2170c30b92fd1fc64a7a006c399001a3bc473085c3048e162435981e10b3a21dc80d883b0c2a18643bb8e890726039439e400d8c2e0fdc77b8e630b86162400643f78c2e140403e8669096a26ec23c82a50ff61fd43f887450fb221342e383f70c7239e47338e8f0d6e0e4c75a82b5137d159e1cc8ef51da23bbc7328efb096a185c0f0859d0b86091c2c487751062159c4ae874d0ef21cfc0f789bd08f926fe18291c88fbf126c25284a1040e4bc476a8efd1de637a47348ef90a0212d44dd87de90973bac21089248fbf37a403e8eff1f8a0fdc4db87de83e3081c978884b0822102c7188e271c3638a46df8e33072e013c2ce82470b8607c471a849f093238bc71684b50a024a7c4db89bb0fbf1f7c3ed874d10761d1439f901903de11ec4dec27d0a0507c62e181e10d6621dc2ea8589203620ec71686150c321ddc70f81f101e21cf2425c84b092638b497882071096127c2498e2b137a38c47138e1b1c6a38a40f0859d0baa38ca4dec40f1c4e0e5c7188e1b1c6a38b47198dbf03c2013c2ce86170c16162435980cf048e23ac80d856f1076210c70e87f10eaa024428185650b8211fc27f84089097212c71549bb8a0215742af929f1fc211e24dbc7bf0fe20fdc005847a936728c413c8bdc9097081c42589b71c62386c7178e2d12fb0f5c29e84b527a6196a492cc1107ae14f44928c14909726dc2c892f11c82390c722853d1362081c104897d1366212c2a8c3910aa615440d686ed0e5609bc5b8484b92fa003c103924d0b6653d4425899117c20b6c5d549b389c252fc2a1924892fb31344d994f50c261cac4be49b7a5e2389c4db8e2e93730c1494349b7893226e420789b6936731348f689b2936f38ac71a8e2907ae26c433489b6937312647158e351b7e0f5c4d88669019e28e24dbc421183126ce4c68c2e936316f44d6c67b249926ae47e84d2934f122491649a5a79613924d0c4050059267e37f86f10d1d048632b8120933b191429a49998c9215d4011800f01d6049414d899d038a40b40b28998933b06d4044831d133309441af91f4932f003c1038209007e13e486581dd0dda242c011893e932b52fc92647ef811e022c3f74993a982369416b8bb293234b14375865d0b0a263e2f88612931748b497249858eda0a6a287c50f12ff1734204497da81a296a4bacee91dce1ae47564971874218da4b6ca0b08ae2ea24b3d4f1143d25964b288911896114c52e489188ba22424b2ca3b1836115c61849618d42145a4aec5c30732162430b901d203115161b985450a7125660f085d49067402487090568bab16242e183990a02185c41985670fb21cfc2ea49558a721b141b9836081d712ac0a480eb092206cc47f84030a2d254e6ea8ea102e238824a7cb27162a2c3426f8b10929b148428d8aaa929705944a0c161005924ee3478653053524de24584aa925300bc93149258aa615440d592389227116c454490d835a449a480c375022e071247cd361062d0b96172914491ef02f423948f585de13f40ee8117199246aa479c97f1c4523c62e881e90dd61bec2d08927195d23be499948291db120469348e7860a4022472c1dd023247c246cc4ef2315235e373827091a7017402c81c48573185c15c48cb8b1a42fa463c181038922fe04681c491771a541998c50916f0bbc0a543318c2214e20d8c1b1066122ce0d88984915f06c44a948ab83622532453c1b112cd228e0d888ec8aef06c42bb489f8362494244dc1b111e1225e0d89470912706c4aa94019836200622f1c1b10bc5222e0d892b88ffb06c43fe44638362118a443c1b1267522160d889e4910306c4492487f8362) (ReplayFast.packedGroup 6 0x81c2c88744870f23fc80a4273809e027c2089223010a0ef416a8207001a03d42c8803f0c7200fc7f281e904e601dc0ea892d031d09ce042926f03d20b5401f881327d2014c016890b11fe124c2f284e5070e0c142bd8298809f03ac88d800d01ea081c1de809f01d6003c2d982d525e2164401f827306ee404c2fb8fed127e06d40d681bb0112242c24980f3009e0e742bd829504610e762c290970b9e0cc420c404f8926127c0078627213a161484b822506be4db4027427381d615e430786110816081c1de809f001e16cc16a8591007e01dc139837521464b143b686f30b0a174c1cd951504550e6e1478229005909ce075857908e2113400683bd013e4bc41cd94dd077a0e7416d827304fe27ca1cec7770739187616c8ba0873b289c51089f7143e28241ce84e30c3a288a3bbc27516c22cf45ad8b590daa138c5ae861d89de3f1a1cdc065074a11a41cd861d16062bec58381d10e2644fa30ec2790eee2b821cdc4db129e150c33a8499090a0a6c1cd4579840e0ef404f80eb001e16cc2c889910af20dec3094579a97e1c1c2bc841907da11a430e8ae104f22c1a30ec61d0eef0b6c13c8ad08c3b2c0c57d8afd15aa138c2f787e688d327844ee82db13dd0fde23483f68af308e44c0841881d71ddc07585910b7e16842bc85752a32027c1de82d5040e4bc401f807710fa1dec20584730c3a48ec86581dd2aee265c48586e90de226623bdc419282624fc1359081134e4b923bbc0eb0b2216fc2bc85732a32027c1de82d5040e003407a80770ebe0e1e01f8fe51a9a4cb40ea890f125a006449f818f09260c1427240eba9320dc42c885bf0eee1e741c388e9077a0b542bc85750ae6546404f8207001a03d401f877b06fa4fa41358053112e046409680ea8ef70ef416a83710b2216fc3bb879d070e23a42d085790ae60034978803f00ee1dec3e291c50af215d407a80eb8c9203aa3e2c61d025a022c04781c48ef7242c249861d08121de60b385148eef1ba48824775a38a253a3afc26b28251d5e05384190122094204fc00f013e175422694bf077a081c2c889b10b661d1688d89910e7b264c6d2845d23da25b416d89668e6f087c2e947338d4214422eac44d1329167e1588ef8813f0ef416a8207001a4bc404f8411081e167c29e84990baa1ccc1258fc08e673b9c7658ed71dc639d47728e870a024c6c7f085c68bab104401f859105aa029c31c853d0932003c31185d50496226443d829904ee48741a486490b7a3b2c7718ee5096a29322eac411007e164416a80a70c7214f41278623093218c400780f50b2201941d28299053609dc1b98217043e0c4407485850f3a16cc383867f18a6175231cc00f12060b4430c86338dd61bec309459f813e10441de800d093e14f2272c11301e5027e1de82d5040e003407a8591007e094412a9505013e102c97288f10122248c2cf84e5093e124c91692870c6624fc37a862f122118ce0b18d0f207a06ec48c459f860a4752272c251013e4b94a828207001a03d42c8803f09ca12642a8922d0b3e4a1c137893f0376343a272c09f04a24b9401f80912a0a003407a84ab091201dc016409f84aa094411a83bd040e0034978809f0932239c1cdc2b105463a4204fc09f093e013e1588ee11dfa3bcc76a8e691bd20e6403e817101ba013c0f09442813f03d425582a307363bbc6f08ecd1cc23b647448171006a0e5c02781e100fa0c14311809f053a1d3406c8732873703741cd8de31bba37946e78ddb1ba612d428083050c4611ec14c87fb056a1d141c9439b81ba00d41cd8edd1cba3b247428171060a188c07d82990ebe0ad444e439b806a03741cd807d09ca3b447328e8d009e078418286230e6e0a643bc82b50725187627c84730831186608b80688bab159c5268b711e224ecc91b456f835a242a2b3cf11149a13845b8453d85623baa034c06905a216842df43bd84120ef2281c25106160952234c50308d22c2a281d4db08a62c6a1fbd45f13d50ef600680f507ee0ef4207840b1b963a6c2818ea11baa254c751809d0c161d5c42288ea8a073a6c0678dd488d3115c58843bd87ee003407a83bd1d323a8474d84111b9637544a98ea3006a01f42e19266877b0fdc10392f11d2e3a6472a842103c21674750846909b60ef2234cea31d423a7c2ea84931d390fde10392f10b220fdc207840b1d4a127c24c81f10a0611a42a882510a7a26c42df936526ce16144c7871f0c9114f631e861d0b7e13449b2853c8aa307a497285d1212e48b4322903d250e16fc0da8fec8a07103c24c81f1093e102c97885b50b42134428192e504a252fc29ec94f1d3d140e01f84990b6a15e42ba859100ee059c7f4864887ef003497883f71d4a127c24c8e9b08223a6407a8e971d42254c6ea8ea31d3e3a746e58501006a01f425a89b7293913960b8850b29390fde97883f71eaa3d1c7818f53093e12647a8897d1e9d0fde9788e971d420fdc24f8ea487ef108474f83bd889a0fda006c209001a0ef471084a51d490ef6006820704124bc41de84691d32395474b8e211d423a8c0f0859d0936175474e446988163a6a1dec00d040e082497883bd1d423884250849b1caa3a6474b8e9f1d3a103c1eb81f11d46196c30587c3107e23aa1dec00d04124bc474b8e210942126c74f8ea1077a3a721fbc3d70a7a154460a43bd8842))) (q (ReplayFast.packedGroup 6 0x459484b47618e221c4c6164283975a0a0c505470594120a0c5d146778506289a278ca39050630ca210c30b06b90e266d2827f067b2e6416c8be4865f02c400d8ff307950c0649586ca848b360c79c83d51e75090e551832f179508ee0948135038908de137893f0376022487f823083df380c06780cb1b3101be38e86c680ab005c11a823726da08ec042805503de091403783011acd01be11a823726da0cf402a806f03de09142088ea723620f841ea88f11d52490c2d183c708e62be4278824283df08dc02a823526da08ec042801703de35dc180c389060250e20f7c235046e4db411d8085067a104402a806f1d8a46c41f083d511e23b4c92185a3210e11cc57c84cd00224e3c2a68761016101be11b8055236208d49b6833d047610440428257109a3fb41c4924300de091472b8ea71ace3aa42c581ef25161df2037c235067a08dc02a91b1109a3fb40d6915d26da08ec042838904160b5492185bd0822113412b8e671d8a35dc019804b1da650940f7877d0e9201bc13f80d117ca097c2388be0871306d433b91e280ab08d49b6833d04761044042823706ee005c13082630e0a226c1c484211d6a3a9c01c80551ace0f841ea88f11d521604a5593bb1d5e3aac20f88650f661efc9758eb28713108411a8017046e4db411d808504c2098c02a8d6707120cf475a84111d4e162c1bb8705113600e423683ad27761ef4754874b260910861228235046e4db411d826106ee1c1444d8205055a3a8a1c4c23510610cf69b6823b010a08dc11a884b067a0e248d891e3020649347f681b50ced0e2e00e89308713081c19ec84b26da08ec0428237046a0e248d887df0bee47fc309888d0716490c38f85b90b660cf444e8d670842034c51747df846e46c411a87ed0416213c1228d6707be0f641f18ea71d5223c42c887de909f35dc1ef83d907c6431476987df11e1212e75682451dd10e2611d823704c60e2430991bf111a1c7c1c5833d1ace3ab40698a39143e07cc1028a0b05b63a4a19ec2451aee3ba4069833c87174db411b884b048a359c75683df07b23a9c1c58ea8909735dc77483df07b23b14769838b881e213a1c4d36d046e212c2d28235046e4db411d80851f9e07cc1028389071641f40d486e90e5202c42df80150ad615b49eb932c909725b41228d671d5a0f7c1ec8ea710963aa24b6c5a51aee3ba41ef83d907c643147698ef70b7e13b48c44925a982113c5104919836a06b40c748f19dee0914758489d8ba2102444c850d0ba2420444c948f0631226e71982451c451c160428705232501ce82a80728a7b14f47154899810a1744840922d081121de0068855840e46c2428ca3b050630d219eca3b067a287a427c4472485213690c8fce9097103c4bb4055807601548f181d511351c160428689030a01743824831a9323f3a3f6cfcf20c649323f2c1d50f811f1606987e48bdb0ddc13185a50bd90a5614a85848cef00ec0d686e701fa063a2f6c5bf0afb249c31b43018076478c47f889284870dec1374237846a090c33b823706e24574396915f03524db411d948d1a9a02141158fe50bb215f400a82c7130908ee3e28300846f08ec122824326da08d411b8e791a9a52341048d77010a08ac4c08677290217b4762804308223f94739898f1df6450c0ae80d307c61c7c77b84a1093e063c77f81ad0d6e20c22f6c57307aa0f7c1f08ed31dd217b477b423b84864db411a8eb5047639b46a6948d0412359c042822b130219dca4087ed1d4e010c2088fe5131e3acc8a18ead02ba1c7c06983e31d62128424f818f1d6e06b435988318efe224452e47ed8ae60f541ef83e11d523ab475885ed8c2217b42ec4677848608d49b687ed046e091473c8ceb0ced1fb69b68243046a32fc75a823b1cda19dea468d4d0ae615ac2e786770b7d1f7e2d18cf088cf00c423347c5846e091473c44219d561084754413d827a04ac0e245ed899611b41e342438f8a08d43ef820b0b4a4db46a6856b106208d43e282430fbe082c9b68085045635346b39413290217b475684110c223a9c2ec83e107aa3ac43f68ea88bdb0f7c1ec8ea70bda3aa2418d45b07161ca42df47ed899646222f6c04300c217b23efc2350f8a4db4042822b23c605743ef813903aa063a3efc2350f8a4db404291e3002e075448547c985623ada2f6cd4d010a15cc2f6822a8f8b0c04121c237048a090c73c477b8b5208023a2c13f025a07122f6c017005a08040b0828f0af9090e11a8243010a08ac1228ceb0bda478c01d815d0afa075411a822b02ba005c029802d01ca063a2f6c235048602141158d4d0ae6091467585ed002e082c3a28777016223fc0ae908d11a6245a3bbc011008241041004745846a090c042824519d606ac0d68689055a38ca2f6ce93048a3a8a2f2c92d03891756072802c8af31c4c271864d0bd914a601689170156063225dc1550d2614a21dec051285d085610a928c80d312ec14c811b00d10e7638e8273920a1b1204fc6a112fd013e22689b0801b003c02785bd013e0ef416a8207001a00fc96484fb0baa09cc2f5839d121606b49ec84f704de504a1cec4190122022c134941284e713ec96482d501ea03ac9d1941281d7003c1c380b0809f027c1de820701d6013c139911b0b221044577800f0b662642139c04f082252fc00780eb009e104413985b3077a) (q (ReplayFast.packedGroup 6 0x2204210823a86630bd42de8dcb07120bd411a85bd06f63f9c84a832f001e015419885290c22127c87383630c7114a66e593d901a63692198c247046a16f41bd890d04de3f9c1bb85b3001e01549f28bb307be13348c493d9211a0cc43088362865f091c007832f0a5208147f680bb017e2452294c2f5046a0154123832f0472003c10581f5020a1fb448a42f5848e0ddc11a85bd06f616e42d9805526b24c0419782f5040a0b8c809837f0a5210442ac452980aa404c1bf91b1046a0dec00786130dd61c7c1b3835f044a0c142c28b4725ca104c24f84930c5d0bd6123823500aa16f41bd935926020cbc2d9800f0416243484a81f3219e14a420880430c260bd44b4452980aa08d41bd93592602003c607805506fe08d41bd935926020ddc29485598c2214e4227c4ef0cca0b0e43a82c2865f052c1028fed035a06ec95842758c220cba123c2350b7a0dec88d946b046a113c2ac82391302082410385bd048e00342368418848f08d454d8fc70472372c09f812d00aa091c3fe8305214609d22acc77302061dcc0ea8055046a113c11c89d11fce446ca4085bd06f616cc54d8fc70ab204bc3c3849f21ce40940ae835e8f0f015411a823913a21e9412387fd066205744d24247990e091c6754559889e1dcc08285588ee708d42de837b28d616f488d94dd290208d41bd8055137e214416a836706ba1c7c3b986130c96113494c878728c62722428c44f0b7a446c54d8fc700aa08d411c89d12902082c27791891766127c31cd02506cd0cc69f287a507be132c19893d88ab342548734275a9ba369413f827529e5075e0eb93308a5308d44dc444f846a16f41bd85b90b66015404a844f040e082401d911b27d253742ac818700ee214431c800d0822103c29484ef088607044d24639846a015409694dd0ab2061ca40803b27d2019404a8c87141a1d1443f8639228602cc4df93e1082626046d28a1090a301540c4803b0412003c05283868ab3520411a805500764fa404a91e31fca0204294855909c626fc427c72b03ba532a294c7450de2321c7f9800c889f446c22744918ba61612197cff313360cba227c44f08e2124422784110b7a5374a408095046a0dec02a89bf09c6156464385288ef704ec105452989c6184422685b90b66003c18f8529030e06240c18c4d121a0b5417193d50ef61bcc4958ba68ef71c4c27185390c964a649e086731412066442c879126b60a2c146831d142d14a630885b90b66003c20683630ba6161443a876d204a23e429443638b7216cc379892b15560d8a248c44f08e2113c30882350b7a0dec937805506fe14e43259261060a0c2c042930113021134a6e9481063e26fc2718491030e0d4c8798bcd11e2313448682d525324f5442844918b7a53744df87132902138c2278611046a0dec937805506fe14e43259261061635342bd8085260210442268fe51fe6004400a9177220e421c9e1888b189a082c0e3877b0a92198c413849110b653fc2574529a04a0d8a227c5bd29ba520411a837b0b66015418f91ff0c261bc4395871f137e138c29492230ab2113c60883670312060c626890d05aa0b8c1af88f9004a06547c8884f095e103c221889126a2491428d9436909f13bc4d245298b7a16cc2dc823506f6184c395871f29ba52044df84e30de201540428d4d24c2213c980857b060a30441b3864911e23134a6681bb00aa08d4980800f134a016c26380f30a513136480888b18472a941054c1183aa0d9a607c90f2119303624284d297ff01040a54bfb846a44cca264bf38e261c2463647a18b1a1e8477f4bd18b1e1b044424bcd8b1e21d43244bc7810e112a5d9c7a51fcd2eae9fd92c707aa4afa552c5a510212a2e55282d915152e9e555835e85f32ff45f68bf51792434417c910092130dfc04289090bc52c361bb90cd0c020dfc2f14b0b9a9a488a580c26304152b3689d83669583319c290851b15812af637d86ed0d1d1a8e35186a712692ae6a8b9006955b168c98a4aab86e614e44bec5d912f92a7e2e9893293730dec02a89b90c2528ae3798a2a8f4b4f941ea93df0f492a7676083d11d9d03ae98080ea941b00ec096813f08da283254dd48129ba138c4df4a518a423f624e8c5cf13a128ae2e98660943b1aa48284a11a1ee3a8a115cfe5010a0d2c1154a0da7d2225a4f2d00723112746186822c9387050409d818c93830ffc3bf49bfa8f609fca2349bd97ce26ee31a8be489e32f442788baa93731c7c1b349a7a856269a4d8d4d51ff9269e50882751689269645983cc933349ec0d694590ae620424cbc6610a7126563798309059d0e2e00d838a85573a9473e82ab1c41264e48a8146931f08d41ae498b8e3a1fe24bfc49301e624fa13bc19504ed25f63518584871700441c5465fa2ca197c2c2461d8c3a301a4bbc1d112db193c16c8b829263296c52a8a2b143a440480688a891e338bca448ef8913b15ec118489b97ce30245d38bf309de1b545fd4851945a289c5158a250a365182278c32d185d0b0e31284ae850713c414188510c9e0b647f582c2911b1c74460470585b20b74382484f8616060c1b146618cc219742c2484d84ae019c1bb8223061623fc0e2484b88e649349ec451782ce145a418c0c304c211cc92692228b9b173429c46778f824622140d381050219da3f6c22306b91f7e1d9802c8efb) (ReplayFast.packedGroup 6 0x3e5c1ea8dba8c4b189426a431d843a0c724b4c35104650c6e1108250852b005c14a831a929b03b40e249318c9a1422450c8a11561247614b8b4f053124265c68b4317160cb45a846778e1218d433644f189e230c214ac21f052a0c6221fc7030ced08fe11f843e91f715ec2e7837d0a7123e647e84d48923241c24848a195262acc1968a8c913330dc558876917a9224647e84c700c521de57d82dd1629214649585388fff4eec2d18b41078d1e1e57d87ff0f0d197e32f8538909718d427194b911a11ff63fe9417161120f6a05829690630c2414c47ff866e29aa3fec339066e29d21ecc6f3153d0f5e3fe83d707c60f647b147fd9b323dac1ed8f608fdb136c823894e8fc724049cb90a28eeb136c3ba47cb8ffe0d9a3d2c3d91d7116a63fb85a88f0f2bec9ea8b108bb315cc2bd86650bb11dee45589a4897b12f44a68ab30a3a30aa3bbc1670a251dce0d98093120508f67588de3047a39da3acc70d20f51c1614d93628e0300e46df46cf823a303233bc7e3005a1c0448e4639924e15122acc37303890f3e02f8119079d15065ff880487d30fa47658ee507b635ba1d5d22907550f5e6cb83d71b3514a647e890306f9133e6b083d91ce1108647f802d01c205221f4d53d07c60f5c6b5438b953a0f5c1ee8eb887134f7475e437f89de474a1bec5a10cc90dee00d908686c70f7ca3a4331866a0d041a18aa685f323c496383e1257d0bd626784a8850719848884281820a0d9a0d8c371036221d4257419982721dea085c1bb040a09ba084c5a109de1992075c08d275d015611a81090332042c9648fcf01d6015427a84fd1096030c8d890d3040e47e4367840b176501560758239046a042c96482ef03320ddc02a82810c0246c410388af20ca10a48738acc850303ac08592c90212015411a884b03ba52b4081836681d7042c177819906ee042402a823501d62c3427e8473249a488c1bf89090bc6082c9cd82650e8903ae11a80550332042c177810925923f3c075820703ea22dc9808189010a4d6414090cd268e4f0a075c20b274600ec0754281846a042c0cc84110086103c7f28447009e488a085c10b09f208d408581dd06f606640078281040a09bc0dd80bb017e245495842818502042411a810b221e2c640ee81991f8e372c3348fc50b1e0dec00785bf0b4a09bc05d890a8503042c0ee823506f60664007805526b24c0427c92b1037623fc1378079045708140a5410b8332042408582052362212c0cc823506f6042c102826f017606ec0d6826b00aa4e6c007930105c64ac411b822b008625fa115c23503320dec085820504de02fc8d8908702120ba4104822a846f0c1414c857b265908ae11a8473249a4efc7e7410b8332042408582370456076c08582390332082c13085a50212015411a9133109616fc2c88281109a041c023428184c20ddc84082310d9e023433b410b845608d41bd8199021201540858207007609ac899837c8217082c2d2823500aa0dec0cc935926024254115910503b62434007896900860514085826d0296136c0f68723233a04242df8281099a163c1828bab05050a0611a837b033204248998831265a09b2115c199021208ac1408237840e08da140c22b1b96042411a8b190332082c0f98704846f46c4425422b82120a0411a8b1906f60664007809504560194103803b04de46c41358fcf226602cc239924d27c208dc6d28e9a8457015411a837b03324d64980890d04da042410585a502963f3c89985bf265a163c2c88305175616042574199821208d4a09910f046a0424a0992c9033208d4084941306e201541bd822b047226040ed913317f6212ca2c830b08961f04919422b821223ec11a81990412081ca098055007608ac50891050dd621f416c89a6833308d4084941305d2066411a810928260dc402a81db041608e4112824702521ff4461830b1549091e84a9041154908960ed8371206e41945524199821208d4a0982e9021208d4a09800f00aa076c882820b0b4a1ddc9f4896901024c044864109848e449412382f5046a16f42d985b9040e08245fb81991fda02ec0d6805527360dec1c5800f05f2042412382f5046a16cc2dc820704122fdc7f681bb202601549cd800f00f204e43738331044a0c142c2848b01e50cc64c7805485f3091c17a82071fda02ec0d68209001e242a0ccc055046a404c7f680bb23b646c40dd80b306f60e2c43b8377001e0c7c9e693010076006437384db0662104c879844d0c2214e40cc82f92146198c87f828b01e212bc318836304fe2f845f28bdf178a50fc806903486c728e45188a350a82287a17cc23506f6113a0ccc64b10ee08d402a837b23620e2c00793cd00320cc4209844d09b602541068065063e0d8c851866321fe03c4257863105f224c41f4867107122184a6f93f5100629045258199273d0be602a831f04fe0be40e893e101ae2fc45fc87590f9e20f21f4c93105ba0e265138a2114461c4c3e583b703320fa21b1c877046a0dec1bb844e86632264245909685eb446c17a432f8e26428490942f5848e0ddc11a85bd06f616cc02a82f5065e0cc410282391fda4e6c0d680bb017e476c171813b06c615640078055046a184c38f810906cd0d8e24f90e70c710cc619782f5048e0d8c48688a106610d8e1238377001e015411a8129026a08e410581f504c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dcc59b4bcf8f923f2c7db49cda71250d44f584591635115e02a8ae313e209f459b421388ae34f42308212868737cc0ba81731b81084e22b89cd1a7901ee03d926520ea084a194c33506520d0c5e74cbd997a148428e8c68969f0154532827d14e112de25b8b4e9be738dc79e81711be5356606980cf1ab1394e5348a71050a27123afc4f70ebd393e4f58b2f050a2c0a722c29b053203b4842426584ca5162491c1f3168107fe8f381ff0df6248a50bc27d142d1f267228e4f0f92388a727c2af055a38d2722ce931d4a0acc7104e439d363bac1578eac9c830744a3741fd83fa018a71dc29b02c20a62306c7110c1938ae19d82969c3b20cc2554e1b8efe11142fe83cc8c5b18b40788dde9c074afc97788f09bf70a14a8e4ddf92f6247c3bf4ddda72e063259ccfbf0059133e2678e74896f2ce425b4ddb85da1dfa59dd10b06c10f1659d8121078a27026e8c2ed089136660fa8d98923707d448d4dcf923608026dfc54b0e6136ee4bd84489b5f29149bb4dab86e60a5a6d4c2191b352706016897b1381115622a8a288b4f169c93b443d92f610f42224da7870a1cc266ac3830b5d26d64da8cd4870743341c14da3a1a602fc06183c8952f21ec8858d9a87072a5c9dd85690705368649991c49a4306b42aa445588aa289a59cc17302ea371a41ecb390059099e690889f04ce20f26cdc6e704d13666131891a997b32f46374d97839a15226c8ce0f019636c24c9c1dd09f2264a6c7c0330072356a2bec1e903ee098c2be40a3814602a40164d87814602a40ea8917130d36168c48ffd0b5d360e0658de8952f43349dd887b1f0e09a20bbc26b10f609a437d86f50dce03940bb4a918dce09b2510c37106e608fe5488a97047d115622a8461144112a67e18195095135be6308bfd050a294a41cc45917d917a62f488389ad71484531497b817a25ea6b1c05908912a4e1908a92939b11544e64313838a0c4c60648e3852e227c14c833b0876238a066cdd7019a3ab232fc6eb0cbd144e0af85128cbf1bcc37d865e855335e41548d629aa73ac477c82a91d1534f622b89d308b22ad269dceb31c4605c46eb4cc79d5a3bac1598e2a8bbb331c2ee4d3981963fda69bc105029534be38d82409a5b360c0658df29a4f1c4c9c38d258e2619aa691d009095d344e2778d129a3f177c80783929a3724143634d1388da14625dccbb905ae2fe2687c8b3038a14cc05e802c8c3b187416b82dd177d07be0f780cf01a6354a686c05528f9342e2e280392555341638f8300967323fc03146618cc221f245fc089117d1e9600a8b3887a30f443d28d6887a30f441ef8d6a99eb02ac05288fe99e304a443f919299df03944434ce99b1e37ea671c1cf2a0d33761ef92be8603003c1804cd989ee184a669ccd30c25335e495902498ab0074062833a8cab195462a45778d8215da35bcf5d1ebe1adc7ad4bc781022f1a669cff126912deea748b7b1391333601b92aa99931714955496792ce2f82663d00b07591dce0dd877299831a7c1ae477da5121df265ec51f18c532e60da8062996b18fc32385848c4b2ab42c289330c4932c674082a51d8d32be6bc82a51ac5304610f8584933730444cd8d84994f02b40234ca58bee24fa64ece5b0a3130de00e8c36981f303c74f4a23909a0d9234ec69d14453266252841a9917168c22548a383d2228a344c1e90082021493788ff0d1131e60d6908898e3168c4d24c67844e09c262fc5c51cd5315632b83cc989b101424848ab8a7222ac3324c37803605ac46942cd8cc20b32618c5cb0b9e18a2124cea304923a4a036c04d00d9307e28f8a5298230f841e98d86981f3ac41578ef8981b0cec14e4bff96820a6c0ca94f692831bec8ee4319923e110a18bc3170632088c4a04ab395662f9c1a28a988b9b48b42e64ab386720cdc5594bfb97ce2f8428d8bde97ef3bb430d8e8a97e73b1c1548e8091e7552c4794bf18d4214525d9c18703060712515c6fb145529162b490bc929b0a744718886867703a44a642438676090c5224baf86aa064a2accf8b0c4603b40748559053117367c883608b9317242e64ab7846a2ada256c0e509592e9e896829c932f0dd44cb4b4f9eda383c0b78e4a861f38540b78e4e853f0c3c94e829e9687433484095588e0300dc3804b0da5ca106a578c6fb0dea18bc48f4ab7930208e222bcab713aa115c5624acd923e1122564c91104dd215e7408e25054e3a9a3c1c8570f06171a560c53b1581089610382248a8b1c942a2439b83d20e6a440c04b254d0d1e236834682f306b40bc47fd83aa2202198c3310ff908de1258236933309844cc4ab18e2248da49fd24b127d24f62b5893c954f0154578487b801e21ea144c055051120c63158830954b1c445f948ed839a408a352c6a511d92a7e08d90fe9173116486a48b1822a22e208ec11d116116a60f685a8953b14bc8d34a9b8df6307a546c36d28b924860f5892089ef015427b4295810a092c947802d02c3058414a49bfa4e6087ca474491801e124229ec53d1d350e261c48ee4937326e419c89be9447230424e85109423183c30888c892070b3ca4a8902941b09448968232941326f45ef8a9923822f9a4e8d287049d26fe1a28aa093732b2419b8c089247525449149a786a24024254433d867a0b5c5d7499b87b63d0a4c7cf451e960f546c8497f9f06) (ReplayFast.packedGroup 6 0x10fa1a1c3431be637f40b78e388b57135426985ab07951ec6a9487b11859260e0ea89829e473c8c389871517c13c8e617871b17c93c765f0846117c525a612a896904a117f62fe90f4974b07545d24d8584ae361278bc46d00193c5617182988eb31a4c28d875886f706d40d6818c813f0dec04f4f098d062f326dcc6e11a4d361e47e84d8973b1bd47c8934895832b045ce4d7fa19e16cc1004c8b9f0236e41ea8f94983f3c746bf83d51e312a8e597942913d528862908c1e93932bc4225499fa83a322c2df402787c2162c013469b8bf61a6a4adca2b22211f165518dfb13911c1620685d28d6f0f7c3e244df976e293426f8f108b6f025464386b702761bc40d785550e0a16dc66f81bd0df21c0c37881b70dfe0dc424d84d50d8a14540828a2112aa2aa4683470585de1ade2db86b70942267a35bc6b7037a1bfc1bb83710942126c66f84d50acd1ade38186f1012a184c2088c868b6f02542528c868a8b1adc7a08f3d0d663cfa138c58503f707ec330412b83aa13ec08292b1020a13ec45b84fb020a361c08981bb1e1207548c2812b040e10a455e895b06960d4c2db82710e0a194c2a245b780f213ec0828f090256256c6c3834b157a06ec0ea800f11fe213411485b72825256e095800f19ea256a784c10503aa13ec3428149001e243a6c3c1d5001e0d3c85c909b015223fa539c08914e526a64d4811503aa003c6c390b88dfb003c37e88049e0f3f0c49d4265888609942224545801e13dc2a2941280db359474b806d1d493c0e4a590849db345ec4354d63aaee253a32fd18923f2358a268c65f09a13b360d681bb02913b26082890f13513a1e02a83f69cf301546868d5909c6511273bd15b1e211dce3b98a2b05a139ce2d18e718b1e4a6a736c00f1ba1346e20f92ea99e304d4678408f811e1d1234dc69b2241141600b871d0b6a16ec68d40fd81fa1412729c35b236918ee31d8934821b1bac0864159836a05644b94ddd9bba064a3bdc4cb0ef503ae99680ea9a971b1434cc69b0d3224d2075c0eb031929d623592e4903320641d7478b8ffe1e2a539d1db04ca14e2538d26522d2352a11ec23d14d51b2637886f90d9129be081847294d7064c187867294d3065491691d494cf245487d4a65a362490a4e2c5bd282525de606829d00460142339c9c512ee29a453385bd14e619cc535884f14c925de9618a6b12ee443c53749779cda25da339c9c509b613e45358a6f08ba19ca533c28514e129965378e7112ef138c339c97714e2446c53488a9104e216c38d89c504f229942de8a73223629a41078a672726192c16e867292ef181472988e91ce629cc4e281d1283220bc3d78a7512ee299c4688a69233a27143028b4e92ef29d47398a7312ee2712739d2c9138a0a145344e7194de39b6535845d1389227614b82990046227259dcb3b06cd39ae12894ed043a0d82585cb0b27b139862d194a892c712044b185550de65082228c4e10c9a0edc2284e5d8a720b1c44f4893846208bc37388929ac716bc6b182009cb72c4c4f184611621014602880c4936726cc5b54db7836a36da722c36d06d22e6271ecaaf13960a1454c4e058e263912596c4a108350c3e7028b2d061d381671e8e0502e23dc2722c717166933066f381711c652cee1258b3a95eb12c425784c710652a4e58b8ae7065a2bd207bc50101ed1e8672d8337152501be34f806e829f1e840a7481183ce0184016475383da1fdc82090951021189e3628cc10d99136649984d8871b188c722409d813a1d4c07d42e185c2428c43e86eb0c4e1f8c1c64e5baa5e2a621a0c341296229aa72ad25b097138de32186cc86830cd41a08a989c2b0b5c16e8bc29c2713bc08c81489b8f39d412c8e5e9b8321dc3c343a1874248aa5e0d28708352c362448b0c875303bc047850d07512e96082934b17492eee47f89150291233e91688ce974b05342508144951f2a3c16b8ba4951f2f04547851f17752e7e16c8b9e959f0d9c1ae869f22750a7e0e2833b053d2aee1b3912d06c129b65368ace955312f45618aa909c2316c55d8c4e91ab193c46a4db7837603cc4bd4d6b9ad6296a6d5caab19dd36763868548944b2894513851b14592946528950e93d327a44e24d918046121447c4277a38e09da6acc05528fd34f627b94a3282532f60f991b0907320e44f74bf397e63a9a5f7c4f728260ddc29c483980aa46bc59a445588aa2fbc2308838930b36ac4c249e993ba27a44f589e7151a27ba1cbc9e913d6146c4f84395872a0e5c7ba4c3b8a5614bc2988c3a98cf36d40658e1288c7250c493846282c3008c0b0823297a336dc0658e14975f032c6e34b399ab23642599cd9d0196381a31cc28f167116de2db8638848f081c123429392660a4a1e8c3d1277d2ca68fa87c895e702bc5d7429f811a0a7a564c00f15910d1e007834686530ca457949998176319a4c8c34d256524f60da89988b97003c49e42658b960992287c08f0a1d17560f585d4889f1bac22745518b1e1542357c7090d5d0a560f4829480d3188c03448fb801e2642448c011112117b60f385ec87b31bec1ec47258b9623ea31cc7250c712a763618bd0848f49ac12341b18e5a06c225dc51f0975212e1b68a9c87170b74425438987160e22197c4e3065d2b3e5998b290a3e29ba563d1b128252b0e65e8ac7159e146c5614b099612)) (q (ReplayFast.packedGroup 6 0xddc1b882ef035e128424f927f09f202a40db8f11209e16fc14c85a3038253320dbc1910316015437c87030de206dc37f83710c26409420889c312aa1b2412a8a6c835f0644177818b041201540de86f90e061bc40d786ff06e2337c8fe81470b6e126c25284d50aaa255412a894e8323062c0de86f1035e1bfc92f81908383062c226837506e20ddc5bb864f28261be437881b7219643a40548bb70bde138c5c18cdf2a4626d20c8c18b0b221fdc0f6870303821bc4105800d1c72184ca24418b856e062c0c88fbb06ee0dcc5e0419183223eec129419199660ddc3fb81ed06e2015466183730e061bc4943926f28262a9c4e2861308e239e466f81990e02250a0c5c18b05e6083415b85b700aa09342db87f706e606bc0db837706e209645698ad51a120c940c8867285e70adc106818b0b6e01541298cc30fee0dcc1bb825915a60c9c6728c8f05e63232193c37306ee1fdc12c8ad306e22b542c5803711a232fc1938a708317083415b81af036e093c6438055012a062c33988d18fee0dcc1bb837104b22b545698325197d0ade15b88d1190e02541b9837722fd250eaa38cea925b01dc03c802c91a30dc41b9898906b90ade9528cc3190e00dc2db87f7196e0adc09d8cdf041231d41f0922e856f1fdc65d82b719760154661837306ea0ddc1b88b770c0a16f45778ceb04a24b349438cce82df05bc33946c986e60dc4364823f1a0d231e057841c877f4a0c1df4175926623e20b7c16f1c7e37340ba8e509123032c0698e1082e718443078bcc82df22440b9816f1c2d224670481711ee520d6238841c8da31b4484f48338c4607ac2c786830fa7229c32447c784ee20ca00fc01b003d1e4600b8f028e6f070453947218b6e33c238dc58b20310b860ed82e08def00546c843138df20c4a2c1c5b70b051b2e1bc80a88cdb1c8446040fd822603f218ec4eb12c505960b2831c872b0e641ca462d8bf62662315c041016206142db88c68bdf074c720444f89f6113a14ac2951a9901a62c78068887b00ec21e457d86ee15f22eec58b0bb9007e00f889084cf4a44133434783d618b2189c62b06250c5e2d18c9c8603005c18b425d928644ea0cfc7ff238d02a633680a881ab0d4418040a981aa136c496907716e253d45ac8a1f001e51ac5f081d101522f9c38f94051fe611344958bdb287e208c3f08b69033e512c693419f8c96193432785390f8e1fda054c00f16e2343449694f520ee035426d8a1f28d62f840e88b591e4617bc35686cb153202a419e8b990c9e25b49f8844d04ba259c20c834710c2067c1f68bdf17f61f4c87546cb8c6a23b41a294a518a117bea358f2317c202bc54c85ef17ce26f45598521294e23b22f7c71f280a10342dc85b312561b2c812824b0c7e124206ac92d16e203544c68be081ab2dc468690770e26287c0e880d516b2003c37b833d17321c6c3278be70e3e3fcc5ed85b90b6624ac2f7825f13660a4c36586a5063e0d445ef944117891bde5b88d0d20ee1c4c50f81d101aa53d4007837505c61bdc5f3871f1ca63fcc54c87ff1256471c29c89b32a02192c12f8d27056218c4157824111822f7a37bca1f03a214ec06a90770d5a18d40548ab3153228242909151104a214c83f86d91a4e2364a8040d5a0ee2dc4a7a8a1f001e113406a80cf280a2f9c4de86f70e361c244b380a905c62acc54c84bb17be47fca4283fb02f243e238dc92d20ee2dc4a7a866d0dee34340078b99065a2f143c88111136619d438d844d12ce0e3c3748f2f07fa1cda38dc66d125a1bdc5f0907717321e4408889b3065a2f14356871b1a191e46336892d20ee2e641968bc5067a287c37b8be103a21ab44de8b7129ea2d64686825d148e26cc38dd47914120574874425d97c2193c386852b06de11344b391ff234219dc5ef88590d261e4412e88348def26345b8466d96e23ce45b8892d29ea41dc16e866d0e3628ec19c863511a215fc8a087ab0f5226cc519885b10a6120437b90d723d6113426d863320e11bde24090770a76148491689cb14324d4c19686e90dee282a38dc66d05ba074c6868b71001e5014729844d139616e42d9833704be435c4d9851d05261a94519466d85ba074c6868b71001e09e43368b75280a394c2268a7b0b7216cc19b825f21ae26cc28e82930d4a2db2336c27905ba1c6c31a88d10afe45043d587ad13662db442d882b0c6a2dc44dd84db23162cfc327866c9377526ca1f8a7b089a47fc9a9492d8b7a2dc231cc2d7141502a635689bb0c720c7c37b80a920dd18e668686390d2a2f141a780a90ded18e683b8be11e7e287c0e88b590e121ab45b891c317f60d1c5ed86f70bde1f9c37483ed21e502a67de828f052234340078f31015218e237bc6ad20ee2dc4a7a800f1e7a287c5f089bd03a224b45a3831f20de057437b838f089a291c4d986630b7216cc555492d85aa045c686800f258201dc03c892d21d12d1e50f8be103a21ab483b8b4717f650dc79fd50103aa0b8c0828e12968f287c5f081d120ee2dc40078b47071e113452388d913653cf683b95371e7a0b7431a857f228226cc46c8a329e7b09e416e86350afe45044d988d916d93cee27c890a9e732634a9b4f3183f21bac9624f2f8b7216cc2c240a981522e9a794c8bf045d38e62c88f17001a102c4cf422d845a08c408588be9be71cb466c443f80a2) (q (ReplayFast.packedGroup 6 0x223e5d98817111d2ece04787f1272a2e0e24c8770911f14b4295852490bb081c63d4523998a1294047c08f111e3254047888f192e148c4168cf310ba102c649488f8a46104441648198a5e14ac1ed93d30a6214bc9ab47b5a7d63442291c8190a4600cc67987b519cd2066416808f103233ca291c82d011e33cc29188199922347468c885d0fb71034688452399ce33cc29180390f6b1f6c67645238f6a33b4679858d105a148c40b881b0f7e1ee49f583a707a631dc66891a319951f6e2c688190a451f56298852f0a560f4c273880710161cd43dc8b8287eb1f549f5408f905a0fd4679808f006e16241d7888f0f710fd61fa87db081633423edccf3011e1f6c1fa8d11011e025467985310a5e34643598523103621049518d01176629d433683fb090230fa5d9cbb307f62f362408c3a976702442e8852d0a5e14ac8638c4f18ca42748d247db9a2a4cdc68c43f599e6023c29883f50fb6223e40d852319cd1196298852f2811040603e85310a5a4e34232408f811e34742058d3500fa023c68e8cf30a6214b41f987db0e7e206ca088d41093632b42328d46811f33cc2c68037111e35140478d35020234ac8d18bb3190a35041f09098820333cc297852b07a64b540804bb38a6214b48d185a3086232141e383e10902304a447ccf30b1a2ecc695888f1a820ea40478d348753131c21883c918760ea42a688b2911f33cca08873f0f72223a5d9ccf30a5a14ac6a3888f0f661ee439a881b16d21494642817119052e0e98483ba88cb14b429593a0811f023c2324b71805e015469c4b6da7d63f7438d4b698a6214bc02683d50775023e3df87b32681022e045808e968f2eac054429f80ba07e414f4ad79baa35940658e951d2e4e147514ad3a78a3b1a553d0fb08911b9e3a9820a843317e412841c5801e1b9c10c81c494d7003c03c80770bc9071647f81c48a53072425d4343a9ea184a19dc0571b75035619d802c805714a406a8209094a164434282052aee0d0c20c86c113121b0c30785e9093221d42488a6b00aa1814356802b223643ec7f68e7894d70c14539452981aa129434285912aee102c1a189890d8633621a1d16b00aa341453585bf0b461dd206ac343001e1c7c3028209094a3e9c11a85910d0a08143568ff304a2095436084990bd203541d9863f129a32d42a882210a520b8c1be84b30b5601245538edf1d1e379c77d937d1de12a9e2ef883b10861fc43b18aa724b22b4c7424aa79c5a37847448aa726152b4e3f89259136e1404746402b9dee177c41d8e2f1db62fdc77a802b1dd90d0e342898904a9092612483430ce52aae27b826d28252a9e77781711c592a7633981cb0392278254cc00f0f4a4b8c20889c107952a5ea4f85de845b17f493b95608317062c1164173831605ca09ec18b027920ce0c5883294fb062c78446fd83161bf23f7c18b0fdd023e0c5808e917f062c45f477b83161dea268c18b09a125de0c5897694e7062c72e49c38316308a4ddc18b1c5526ce0c58daa853f062c14f48e38316238a4d2c18b19dd18960c586248aef062c2bb499d8316343a455c18b115526660c58c70932b062c61b48a38316228a4c6c18b18610cee0c5833a9317062c5d945c983161722392c18b0e4910860c584209313062c54e497d83162692161c18b0585113e0c5844e8477062c11d474583161d123f2c18b0fc925c60c5897091a7062c4694533831614ca459c18b116522be0c588ae914f062c453489f8316227a44bc18b112d178e0c585e29117062c44548878316221a442c18b110921fe0c5887e90eb062c43a47c183161f023b6c18b0ed9014e0c580528cfb062c33e4637831618da314c18b0c5103860c580e08a73062c29c41c5831607124b3c4ef1d9125568f0848114f925360c5800f204a19f465a4925929a24944b3494d92ce1174a6042638316098c45747f9831625340118c548d7b015456b89e304fa2c4a34cc1bb2a7d17e60c588bf04650c4e9238ac884bb09749c185bd12a90b9e1cd915684bb4b2408b82e704ba04ac4ca836709ee262a12ec117235642bc007835f06ba075418981b500b21a640c5871d0cb2003c3fc85a90dde1b1412e85f9112e1af2189c18b0e3a3034189947692c70d9c095835e92ab45bca09494387f6556248dc6f312f9241600980230dfd1f4e00987d291a30d3c428c217049d09961a7824c82fb209482488230f3609940be47f78b7626722f2c18b03aa17923e9c0231b511e760c5814b00f21082381c1dd1e751bfe48d893e8df314f49348798882b148420a46f183161c7c42846c9802a0a3c4814265a166451a11ec23d093e4d9424c85bd04ca253c319953284cb099411c423d831618cc00785b30b7a16443e98265093e47fc25286230c7e08f46f9936284cb18cc24f8499001e1064132922d210109961d9841901224b944c088f91b46099206ac18b0b66003c0128623120a1c7c48380d51cb917a60c5879c8b6f10342484265a3f2260413243bf849e3a1a1bbd189023a20421bac49f02950dce00283be86e3396ca0089ec86df062c79442a185420ab470f432780ee051218ac217152d0bce2fa83172ac10ade28f86930f52214c83f425386de17a2126c217062a06d476c41c183ea366a0dec6852a3506de00681af8816112a0c8c4490019062e0c581910412164416a837306ea) (ReplayFast.packedGroup 6 0x424c177916b02b219f4899415983aa24648488a6b031e03ac0fe800f196a02ac0ad815883fb04141d68303028607540c6815b036a03ac0c986c10d860bbc171934b28e6003c31f837f093e011c4c183b9119222ac0fe844e8773127ca3643a99fe626221adce5309ed03ae2d680ea8203175448140eb81d641840809412833b04141d640eb9ca604041ad83a9033a003c081932b01d64334135826d03ea06ec3fe8473249a1be2075c00f06b6068c36681d5020a44cc075435b83aa003c0ae916d06a6088c1ad818f242a245a1d6c1d5031a4d2c0da8a6b21290ea684e939286b71a7c98141a38e3a352a0cec3a903460d6c0ce810503aa0634102939a875304040d1835b20c2504a1b8c3711cb6117422f8b2e86074d2c0ea8147031a06d453541a3a3660676177810520c20404366835b06a64cac0ce9009282612bc1d88205209e44cc189419d833a1b341ad8101020a418408180552826030c4e68473286506763668121801e33d44c54101801e335a047c49b0942419428a407b80aa19ca004c5ab079100162c788750b090006047858f0002168c0028009093e1a0c43185bf075201ea038c5a302421462002c00500e2338203dc611001e00042d1808f0b1e01ec298852d0a5610342388ff30e663102038c001011e163c2d186830b7e181403d882d19da01545b683028017279466a4009800a01ec3ae84111a2d00160808005001200e4297852b18ee0f8400584e7009201c440641018002015c005c001000a002401c882d19da39841fa8cd0800300046654009998a001403d841100f620dc298840f001220543cb93a525d5001603d80050202148c002c08f000a127464d4005993620b426d852f0a56336c0028c7700660f84273852d0a5e201c40587f10f7211e42af83ac800b0004665807b008204dc02b92f10b06003c098843908410006002800b0346000468b83f90fae1ce42328cf710322172000c07b0346103400280010f861f640ce83d31a8a4fac699419d8e6a1ecc0ce87c30fb214c429685870aba0fc20cecd350b160e9a000c07b0346103400285310a5a14bc5b48465033a0f4c1dd83b9000e00042ad83ad0f661efc1f98c7d040e33e20d1c0050016218c3ae88150b161f52002c08f092a108c0d1800b000a01ec68a83d518fe081c6a08cfb08ca1f0c3ec93eb08dd108e00283a9034601ec211846f881a34c2211c0050752002c68a8d410a6214bc2c593eb0b0e1efc1dd87b326110fe603d840d0f6a34721e0c08101061d121d4c495011d0c0e2068cd08347023c00284950ee1002e0028009811e01ec2088b82800b01ec0048005001610443ae400b976600160028cc480130014297852b00121fcc39c880908ca068c67b800b09cd068e03d841100121fd43ec807b106e14c4207881525d61e5a005c3db10b90026002807b011e14c4296852f272a11ec23c800b001215942b183c10f861f641fc81a3094a1f6c43141a380f60406650841110cd0016298852d0a5e068c1e9830308f611e40028100860714c429787f30e7e1ce43dc83b90776156c98441a383461ecc39a87f116d211949ca8302834714b429781a308f611e4002855f075d068e3f9873916d211940d18303833a119418182070272327a181cb6918e6128c04741a38fe61ce45b48c7700721fcc39c8465040e219467f419d9902081c67e41018012157c23b83ba80f701ec080819d063a01ec447847108d6040439785310a5e28f20cec88f00f611c423581010e5e14c42968beb18860a1451f410199120404296852b0346067418181710a4a205c40d87f10f724e548368be9111e34ac1d48d40860701ec4478be908de328c21884eb0a310676644810108de0c0c656906d033a1eca181cc89020200dc298852d0a5e14ac0b88525102e207c40d87350eca1ee49a0855b261a0f020d1c46f19560404644808f092a34fc9ca873f0f7241b46a3419d8e6a2da42328c73040e327a03dc52d0a560674612807b157e11bc6448be9034605c464d41a3911e14b42958531033a310421881010a5a14ac2978c4f1a520f4c2778d42833b068c302807b08de223c0808c890a6214b4297852b08da2ad45208099033a0c0c8368ccd0f6615943f88479195205c469f43038346223c2368bcc833b11bc0ce8c888347223c5f483fb08e5067665681711a8d01ee4478bf7001e11bc08083a5011e4d2c20d8431091a0ff403d895509ad01ee296888f17ee14ac1fd8a5308da3184246843508de064c18f816d1912040401b808f0c62067437286e30dba068c36b84db0fca05745ec84ed18c619ac42c885f0f362124181860d04fa108c2e2807a97ef14b42958531188211bca394be9a9260402237c46f1932023a4aac58f126511be447808f093a128c2378be912aa10c44664955911e023c24e84a308de2fa4239919f21950c7618e86eb12a92fa6246872f111e14c4297846b147b30f451e828517d11236296852f0a5630ec1fd8c4e88df223c246846f17ee0fec61d4bf788e2223a246c88f08e2003c04784a3093a223c298852d0a5611b462086a50b1e12342d184d088df14c4296852f0a56313c2378c38911f04041d2841c8203023c6628101094a32242058867106e05c44474101998a3224668808f094a326c0808ce692ab1ba44aa44cb899614e20ecc15f03b206325d9c49f011d)))) (q (q (ReplayFast.packedGroup 6 0x1840fc81f5020a081c88d808115de18746d2825504a2117418f9525014a355c30880850e4a25a49e1808f17a22b0c07ed54114a1029627184dd17720216466849b278502061028161231202040fa82250152081c9e1841107d1020600780811229020e206840f097203f2040c081010a35fc0b091890cf22f1c04280870102020c2dc800f1456433c0b09189014a16f410282070b66089448081dd12b626cc374871f0c2212441488361047e093c02a83d7077e253c6e04161808216e410285b3001e05840d581ad0302061404280871afe0f648e38ffd200e1ffc1a385f50c2226ca0c2c041001e00b407385ab11f20e4c0c1c46d226d060605280410b7208142d9800f003607e403092e3290626ac319840d07b2127412589bf1f6d05861028207208d02960c2818111a6003c052891681fb03f46b98ec11dee3b3c01985dd009a170ca3a8edb01a6103477240fd9bc635cc7608ef71d9e032c9c240ab8c6616cc341858f1066107420980ab0cfa4a52055c08723fe003c2c2862101fa060c00180ab26c633d44a3889281fb0d9c1ae871f245a334a029c1430946014c07e81610782063c8f1416181fa050c029945b0b66128c24a8207093e003c34184db0c62064c02a8835083a106c54e94f5064e11343089013000a3564a2285c90c96349a07ec05304aa00ec12785b3092a081c24f800f0b1e03f48ff84130ba215448d885f5052a058419d40fd80a63414341817280a716cc007858f04ce0b4412580530e3e18fc49585b7071d014e2c78683092a0b441e080530c9201dc01d800f005a446c59d40538076003c0c381830006014c98980fd00590b4624f841b04ce1a0c24f82510b66163c84b863f05a10c9e20d8551051f11b420e42678b1e1a0c2518267040e050c19390a301b20a3a193c58f0d06128c2d9849f001e0c9c65a863f114e17c422743278b1e1a0c2518267093e0b460b9841c851f128c88d83ad06cd099e007803b07824fa48f1881300a6000c016812d128e1922091cdfb024507f6011828f046507ae16382c90415036606c825303fa12a206cc58f03fa099c06c81eb04a654e41828a2b051e1b0c360899705920b1c105807900ee2682133c1fd09ee094c1a892f7134d094e1298015256e0bac0fe841b04ce0d3431193970d861b0408b8327035a10d48bb835305a204ec0a1804686a70b24377432784761d14023426783fa0bac20e42538c8e07ac31186c10d860bac0fe841b069a094c20e8267120e0c9a133c623272e12547f482eb03fa106c0f586c10d860d3412992e506a6107400180d9132e0b1c1d483b908e6443c2a6826706b90ee6105813f202625da1d4c2eb03fa106c361834d03d61b044cb840501b20b1c311939706a60a3c016820b027e014a1a6c1fd05d6107420d86231f8649a414d8a6906a20c141a68023086603641d4843508da2aaa1d4c41b004610cc2048573089d099e2e587f8847b2fd4a808bf883fb099c31181fd0b261b0c36081eb120e036414c82c903d6241c539838f1e2e082a0fec1fd051e099c311859303d6241c06c80f101d2007418286c30d82190c24f85e9000a0df411e849084cf164c36186c104cd0e4e499823d87fa16aa0fec3930c46164c0f5823d123e0c9c0fe423d83fa188c14d83050b2607ac11e439383fa188c14d83050b2607ac483823d81b2102c51541fd86a20bac11e82eb0c4610641c99397075207f424c8fe88753188c14d8351069a0c1406c82c90766235ca0943938d861b042f486230b260bac0f585850726101420c439383d6188c3608593060a0e4c2c284050ba6247c1934393989a16121add1fb05ba1152175c2eb060a0d6c36186c10c4607ac32389070bd216dc3094375858e4b121adc00305d60d443d2862305360d3436186c106b60b245f7435b86a20d34182875e86a71b0c36081eb0b520b242e48cb4864f55dc23942d1917a0b42175c0030c460a74175840d0f4a092c36186c1064e191c2f48490864f000c311829d05d610343d2824b0532046c00e93970d861b040f5858f0bd228ac2c280d90d36247c44b81dd08e50bae0018623053a1e94125829925ee07ac1758593081e28ac96282e3040e0dd2175c623053a104c36195550046334c36186c10c8e099e321888484a7247c1fe899683fb188c0f584332692164c48f41a795fe2c0c58389e105d62c12033c25700ce24420c7d0932122246453540018002094a0c4c00125e505b600086ae82b700043d141598002494a090c0010edd042600081a681d7000443940d98d861b0429c400386b6000c17782e303fa05640c480eb0d821b0c0ea88750a72036408492b081b30bbc171811906f9000e0fe81590306062407586c10d860d4c72981d5001e05b409085390006262c48087c101b2021404385d30b42001206cc1150d821b0c29c88750f3a15dc1be40038d821b0c29c8875001e1ab40dd8081121a05241938079093e15dc016877b01b2056c0c7826b0b4200144c490810b8212542278605056a01541c9800304ce00e47188e331c5238b42808a968727099c9558ed31c66399c07d84c50725099e72c8ec51a3e3ae20c7c5a903e6199413384c909c9056e19386c30752225a090c1fd02b2060c0c480eb03aa04840dd8149064e127c0ad8897087611020adc5f7116904860fe812102b3041448c909114d6) (q (ReplayFast.packedGroup 6 0x335c2dc85bd0b6604b43bc822113061662096c1f10036007409682510dfe022a04ec493013a127c2dc85bd0b66003c66b8de7045301540078411081e0d0c399872b0442166405783968443288452b851d14b90276250802f1de2015471980dd02e20272108c0cb1bc107be0658de481ab124c06a413fa99a02a206acff10e3e1cb405a85f523fe18cc25080530b7216f42d9800f093e03548668251047204b409f82e3083246841fe8b390b0a29b431781931e9a439a09fc20b0ea607541b3833103dd04b64f189ef13c227ac1c589f081ab03548fc84ef1b4503562dc85b323fe18cc20c808b9302425c2e8822880a716e42d9820700a6022c31991ff01aa04fc096821104a222fc1108493001a10641fe91b1212e08a6506862e8443022c20e8211827e01dc03c80530b720f041108211001e17d42fb843e8443022c3198493001a103ca99822c842303540458053041216e42d99405001e0f0488d80af00f201dc016813f0272104c2578489042103be078848f01dd084670984af20ae122c077c0ef0b0a425ca59860281ab022c3198207258a022c029820909b616f488d813901aa1f2418f80550686084439589ef13c211a44ee89eb2a0e14fc81d4211842208846718afb08a6117457e80b51605088658a845308ba2c7c05a8b3084232b9c229845d15d202d457540d58272022c02980c5841214f2045c053040e08242d9800f1e2e1844307822100f201dc88d8139025a022c1e0846d0162335c535818f018a09ac39b92df2146113a045c13f027201dc03c822100a6081c10485b9001e084433090a3047e404c3b9808b0452035211fd0a322360e6c11f835f0f9108fe001835d1a09084602a911b044216f45778210844313bc30786111e2e0914110823e848b04e4161423fa23618442dc85bd0b66003c2c2837d0bb21c944538251015e180a110c13f040e08242dc85b3001e198496290a30cba172c3798221043e11b44bb4221801e19842e5813f04a2093c24883c104521f8a108cf1708e211342de82210836022c1148745042211b4287864b142108a621a8050844316f4a7a820700a63c5c09c807904d646c449f8b0d095d084602a800f00f201dc88d812d0bca02a46ac9445153a4f020c3c235161506162e092aa82d30d84594416182c203f410385bd0b72081430894f50b66003c20d81690b920b0c2c24169a236052c9dd94f502d2052c22781eb168d05a60f9844e82c303f410385bd040a052c26d911b121a184422694f500aa16cc0078631000a106c1d685c90ba2192c12890cf153a35643738d270a9a51120a8ced31d8a0f546bb40fd8102128c02a8081094203f420d82070b7a08140a8841d08e2183c22693bb2236136c0078cd7092e13bc082810701fe061419883670ce605a40b08aef166607e453684031229061612a82510dfe39aca9285cd25c905a6198878706ce09120a8c0fd0102128414740fd810204d488d8129094216f42dc8205040e16cc007887f030a02bc24b84a3122a13bc07f8cd703ea07e403088d3015253d40a8816b05e24ee407e846d0cbd0546350873302d217344e840fd8b7a020427c911b001e04a409a887f122a07e439e820703ea02a403084a101fa10349df40fd8b7a081c1028081094206142518129026a21fc057800f122a018488d81f903ea02a4a7a88d302a2335c27c80ff09de136c20980fd0c22261207ec09501fa092c7db40fd829e08d4127831f030e4ee456180fd0c39061e302898f1916307c30e8da50b8a4abc4fd883b12d61e0413c8210830b04a409a887f001e1c843158059122d060639584710685024e02c829e811f07cc0544081812608141038c792236041c07f8185010236640544081840e16f42dc82050102024c02a818118f2446c082818501ea16cc00789e3162a2bec1a086731aa233a46fb87151a5a1844307808f1256358cabb877d16221a741208b0e830b433c054418180aa024c04085bd0b7208142d9800f2236041419e887703f2094448a821d044239ac2c282830e3e52d44d2409380aa0212047d11b050102162dc8205040e16cc0078c79010a245404791892776535c149840708da1dfa047c093011e003c042891501fe041c0828207223602042de81810c664d9425c8775094a335c7354181840e446c2de820518f241942d9860f030a471c0c041858c1e18442de85b90b66003c0c381851cd6373c110892b132d06160c28aee830f09446bf8185929e02960ee89008127003c0428915020a081c88d85bd0b72081463c80810b660294049809104a235fc33991c702c2355c20593c282c3279c4f7893113c1024e04084190102003c04289150b7a16e4102820718f2419404985b32236023c07f81070c22183c0b085850eda0a0c0c0cdcf15dd0586082911b0442173c114835d0a7245ac1948eb0814b003c8c493bb052611b4434408f840a3a7c0078085122a03fc0838105040e446c2de85b9040a31e483280810b66023c480811703ba02945ca82930cc6401c14e867d174e0d9c17340a58b7a081410385b3001e4624593899b1cd61294495909d1299023e00782011afe089c2fb890504460a4c1ae8d63047e3a4a042c105040e446c2de820520ca0204007801b00ba018438180851d3e266c252849b19ae134c5938255119e2aa47504085801e16f4102801b0e06) (ReplayFast.packedGroup 6 0xf4435980d314750136064801f0156053c02a80530c0a344c206839511c220ec41f87811d8635a47128ec71cde3ae475d80310d66078c02680f700fe41a475f873b05e2036c8048e808193003c2de94f5003e014c2dc85b3083a0a3c20d861102c2082c16185850b920b8c22740ab8b7a53d402a801f0b66003c055841d0836184425180050ba2094494a8003142a19ca055c0d10156035424a84a3019103562de94f50b66003c38f892b06861c1400240c9803e18142de85b900a6015406880ab1c4a3afc06e8d691d8606049898e810c3603542ef883b10861fc43b1847f019203ec27f8ebb044210340698ebc81ab007c2dc85bd26263a047128ebf01ba39bc0298d691d86060406a87fb0fea1d943ec80fb0a42147c2e38ebb081a47fc1a18ebd0e5a034c2e68a5281f7007c0298d69006203ea06acebf0c36389406e8ec300aa11fc064851f0a363aec2068ebd01a627ac46389d281a316f400f85b91a0a128c9898856815716f402a801f0c0a02ac356871f05d6177c1a1883b081a1fc424a8ebf1d863a049508eba81933b0c9508ebe815716f4a7a9295013b16e41259319003e16cc0078585000a06c430880aa804b00941298d048117501c92d401f803e11b4045840f0459022e00f846d0259007e04e84a100a6032400f84110816344c2498fa71aea38c402a86051dba0e64045856103de37947778ed1257601f406e804d0ea1022e80c884303de42dc6f2401f81920274250805309b616e42de85b3001e007c24f840f19ae124c399840f0c0a35d4773818101a6022c9dd8e311dba119c768408b9aea3b9c06983430e5a082c16a896526a22494349870f06d2181402a8edd1dde399477e81e10d6a257481d859b0b2e062452d401f80a6027420c91ff0c6612842dc85bd0b6601540689087078e2be492193bb0036007c24f808b09d609441fb8ee681a347fca7a818106861cb4773805508320fdc3ab825125ca174406884930a2a0ecc0b186fe81a301541fb8a0d093e04fa064cefb013b02740b880d10822035406480d31dd10356068840f082208b2064c20f0d660344249840f082247fc288800f0c62335c06494bf097a02bc02a8b168193034420894bf041e0324359800f0c62335c4b2809d0b1203442498411074a181488d80d50b82176c41d88410fe2211c771861701ba4bf4114847c81ab16cc2dc80d109de0f1c88d820f01921acc007863119ae259404e8493082247fc319840f09420e9402984db0b7a161431782b10566035481593930e0e226c9ea8c4b18b6114463740d58b121acc31882b11dc63a6c1718ed7030e331c11b80f7099d0346249820f013a05c406888910d66106406a80c9001e18c466b80530c0a08441588df7040a07c42ef883b0fe23fe427f92e52026094458b8b2115c6114c6e3421182e2084404e40d182e202742498211013a083c0648471001e16cc2dc849308161ccc236844d0c62335c25083a500a616f406884b3078e446c11f84bd04522b0a11fc3b32696260c5d290e7040a32e2114cb9b0c9a0ac431a929908a2312a068c0c901ba083c30b817108e2003c2d985b90926102c39980310c62335c2de847d0ff61d940688ac301f618d427792d718b5034601892ac8193124c007820f0c62335c0b8809d094216e42de85b30c0a0324208840f0e66015406980d1068639247268e470e5a1cac35988eb0a02300c632883b18d20b7412f89b68193083c0b8809d094208a4205847108da16cc2dc800f0e6618c466b84a10b7a181402a80cb019237346e48dc51a261acc47585011b8620ec6348c2b188a31944db84250af108a60698bae841f05c404e849f041e10446c1420f813a05c424f93ac82e3128402985bd001e127c66b81710822103c2498d771af235c430b86b30c0a01541a188eb0e5620ec3df87f1041e340c6b6420f9abe357468d896482e3014c6bb8053093e12846bc8d5b0c0a014c6a7817100aa12847d386b30b1223ac53888430eaa207493a85271ada13fc6b0840b01aa4b920ebc50b0e9a49d204ec49f0b6616f42dc8493001e335c029809d030208fc12281d70c6a36f20ebc20f23fe08fc0298493013a003c66b85b90b7a16cc35986b91b3e08a41a181d70e5a17320ebc20f083203542de8181047e4b9402a81d70a3609444f541d78b7a1284249809d0302003c66b820f0832035411f85b30b72091438483a509b628cc9a881d707d5083e11f85b30b7a16e4249800f19ae128404e8181048a1c241d284db089a1044205873303ae0fac519851b1469075e110859909b61f44414885f03ae2894454820f141e0b8c1d641d789b631240eb82d505be4e4402a89dc847f003c66b85bd013a06041d284db14762974140844d07d61f4441488a9047d0a060078cd70b7a124c04e818114ba28ec1d284db0b7216cc114834308321cb451680d512ca44f4454426784421662122c00f1ad6296c4eb851b14aa1a847c8423fa23628b2096c0d50831027624984a10b7216f42d9800f013a127c66b812d045201541a1844d081611c439982210b32064c18f823f0d6628ec53189f114ba3124aa08a24847f015471a8de910f21d347798ee101ba142a096c00f093e335c24985b90b7a16cc114812c845b13bc179412d8c220ecc24f84930942106409680d587fe0352096c72b0e5a1bb437486eb001e))) (q (ReplayFast.packedGroup 6 0x3bdc54a8e2e809b160c48a404b80aa25ba015c5bd00960d0c38f91ff0056007c42794f5004a16e42d9800f009a0ecc02991a10806003447f840105261614243903d0ef20f1c0da950b20c9014e02993ef04ce3bd2029c1050605013620e804b805616f4a7a8055004a16cc00f800f0c0a18442058ec11dea3bdc6f1906d199a1edc2e0883f000a23ac77c402b8b7a53d402a8025003e18140158ef71bc63b6c2e18ccd1d82003478b804980a6110a015c01f004a3b6c00f8025005610646f1846d003e020401285b300fa35cc02a80cb005e24a43a7874700d601241e58f0c805701540a582051cc6378c76d8d731f4e01f4065804b0a0d009600f800f004a0754082890f2561009601580250e3e16e42d985bd001e18cc30994b5114d00ae0268025001e24ac38f80631e2e104400f814b00561b12031c4a50d89009600f85b92236013442785b3001e009403184110c22183c205846d01560f1c92186250b7a1dac73c4063804a16e403185f529ae544a031c0850b66009403183c70b72003c14985bd009a007c33a8649079600749dd83cf076623ec8ff86330536174c26a849b08322a6412588f2810b16cc0128063078e16e400782930d4a0f2c00e93bb009a0ecc00f911b109e16f420792e511ae094473c4063809a0094029801f0b7216cc05a800f0526229443483fd122a43ec89b40538b66007c0079277001a01dc03c8f171512014c4e04025809a007c0078025001a082478b85f526be15bc2244025803e0094026849b0a8602d2012c01f21f6052c10280850356018c7f6911b009a213c00780b5238a18cc20880250d9e1f7a012c5bd1cd6009205ac01f109e0322042c01f109e474c064404d803e213c0264053801e1b3c37b93770dd63fca026c04d00f201dc10380b50b7216cc00f85bd001e53d402983cb1b421b3c49f802d004a01fe053831a80a716f4a7a807900ee081c104911b0b7216cc00f800f1fe611b402989c10dd61c7c0119071127205e41c380ef226d013605a911b0b7216cc0078293010a02a4026924308da030c1fe9136809b16f4a7a801f0d9e013403f8107127d0136102804c810b007c9e18055010a081405a85bd14ca03440124085803e082c042814a81a30b8c2d985b9001e0a4c352801f0cea259c2de94f50232035406d8ff301a20be494a82f50de1036e00786eb0e3e1bdc94a829b05f103562d9800f01fe041c099899d01aa18449b440d58b7a53d42dc85b3001e0d0c7f983cb003605ac281891b043e1c12068c2771646261205ac0b5019316f488d801f001e0154a7a809f129e24146d188b114ce24541158fec816b16f488d801f001e08241038055129e027c3e9856f1fd9027e054809f09ba138c11e8a4f04f22e0201ec03d11de05d402b8938815706cc0d581bb030614ca04fc09f09c2422a04fc23d149609e45be409d8a0605aa045c98511e101fe88d90fb1fda02a2029c0b523620092026c01f040e03f40a5403180aa09540c9816e804b446c73c401f80a6007c018820b004a107414781608063015403f82050062007c02680250e0216f42d9800f0c0a125420e828f0836184430781730aa2001400182510b8219cc9558cc11df50096012804d00fe00c402985b3001e18146c78055013e16f403f85b9009a0274a7a805500a6082c0188d8f004a162c3028a7d02e64c4c94a872d0f32022c1d78cc90f7a1edc3c7883f0bbe1ae405583df01a6034204fc185196902761028053006201346c780250b1601fc2de85b3001e181402a94f519920ebc95587b70b8220fc00285df0c22027c35c80ab0d6e16cc03f800f000a18444ba809d1ce902ae03f80531ac202746b3409f9aea39944408ee6804b013403f85b90b7a00947518e3305460ab47478eb504a64c4a012c04d00fe00c40298205004a3bec24a8d771c66399c74782a71d6a027c77483df245d027e00f8ef100aa01fc02985b90b7a16cc007840d02e63b7c399800301aa1404125827502a22c3a045c0531aea00c42c585e11da2553c045407f80aa02ac2de8053003e00c404f94f5029e032477f8d771da600cc1d787b30f7a1fc43c7807f1dd20f7c06d407f8b6611b403f83c71dbe12cc2638ef10c2e140423c40db8c0a3ba41a180d30e5a03461448257015103263028053003e00c404f80ab0b7a53d40a780c900660ebc3db883f0e364abc2ef88eb1dc239ec35c8ed500fe3adc20e8eeb27a2092c1ef89e28193181402980310192027a055c60500a6007c018809f029e02ac2f080c99af223ac42187bb200201346ad40ab80a6007c01883b5029e35dc0a88570813f00c400f80531aea053c04f85e11da1027e01880531aea00cc2de94f51df61814045807f259a3b72045c03100a635d40198efb0b7a18141a18ee70e5a0f7c06983ab0152107c921407f8b7216cc007861108da0f1c04f84ca8063007c7628031009b03f40cc4031803e02ac00785bd29ea014c2dc85b3009a00c430882c30b0a173c29c8e251d8e113c0f5926c806301342dc85b3003e104c84b800f0156335c02a80530c0a3b0c6b48e251d8e3af403f803111d6034c4218749095e120c045404d803e02ac0a7805500a6181402680c9108a1e3c6b48e6f1d7a034c068828904b23962068c01f01563b1c712820505623a52064d2af0bbe3c6c3598f1880ff3b0c6b48ec71d7a) (q (ReplayFast.packedGroup 6 0xcdc19a867282871a340a1801f0316081417b8003037e152c8878626837f11cc8d881be85ef1a340a1801f03160ba46df9413061e0a4a0c5c9890061050e00f83130d1a413c86084f705ee1a348278205030e050c0df91b1047a09bc2a6854b20c602fc0c59087068e0c445f781eb24760df21a3c13b11e50c4e366868d209e08140c3858f037e13dc11e916706250bde10282e90ebd014e277805283ff00440ff41c180220702138c2f704e10d0e01186c881930b8c064431d89d60c721a0d2ff159d09c617182708593003c1ac4085810a1f220b0c9850592058219dc2a50562387a151ce351d220a8c155433184ce12f422f8ac08653003c226924d07f60ca41d8841286530feca3491f31bbe0ecc20942b99baa0ae46f4432793de0b644ee431b86aa46d218cc65712f10c5e1588e32861f040c11e43038c72287a179ce1505e50bd617a82dd274d0bd659e82d916c90bce5d182d918150bae4f288ac80830104009912d141a32f48e442e7883a398420d42d1986a28ec13e8b7483df07bc6ba42c3995e032c6c182b9854a374a159c71d0d821904231418983123a7a0c2c18528250ab602a8838853f1c9c2dd86290a6900de01b8d69005e376214ac3fd08950a4e3138366851f0cc41b38016835f003c0d7847284c7169411b826301510a0e1a483571141094e31e891f0c5108fe2fb85f5287908f61748185830a0bbc58c4185830a094c11e41a780aa08fc4ee418585020b5402a81a705060ce41478203030a19cc1b88414851f0a0402a91b1139a55047e74283850201544f081d1160a11841718ae512da138c7e7425385c60154129828105aa000c3398a9d1f9e0dc42718549104e20bc42d87af298a16c457241a78cce0a0402a8635034e15fc4f382851649069e4f081d1034d0a0602a8e4e81bb003c083891501fe037213ac93d0f95068e32181a284a71c543888b04848b291411b423f95ca0a14576423d80aa2c220bec69522061d9a0bac6350ce101ee0be88ec8063413c8604017801a005c208846d0412081c9188255158d005e00b803100f605d411e83b1007e103c48f83bd047e12ac245848312f6386a11fc40f077a1bec24d8af12a6603942d3843c847b05d430084fb005105d60188175081e09120bac03100f6005c01f840f077a376c22189c10956121411f407b806200fc00b849f094a12642c9840f077a08f42fe92772a661bec00b93f9138223e40ba811d22d64a52018c419002e00c403b81f08063015412a807b0062182c6eb801f26e9091622184ef047f17f493b407b832612dc03d423d8632111431086231b6d08de2c7813e845b388c74982a31cfd08ae23983ff089506be4bd81ae845309f45b9422185da3b32077c591008a0034077800f003e2a6c01c42118b1e3eb2107c5a3099907ee2d1813e83e31fbc48a41e3a3ee30ca069ca3918660a145f240738bde0e8c5504039825a03f201ac0350b4a081c055814a806b01cc01c8e9b0822102c01a80f1055500e600e8207003e052c0398e9b1d2a35947528e2100720aac3e480f110623a7406993b9210e335421b83050bc6413c14c40d391961ecc3de87f10e960ae481484b324b63a5a039c44d003a007c2d28201040e008c00a80730b2204fc33d837723f24932039c0731aca0f7c74a40739c4235940698ea51d2a01cc46541b18766329a0d5c5a5027d06064a1847280cf017410281ab036616940f382070232045c4e181e324b606c403382ab02523a7c0c0813f0b220624053854080cf08140d981ab040e045c4e1801f037616942c780670b7d06c600f81bb0b4a07c42c785bf259206c20f8c05d0232496c0f18205036606ac10381171386007c0dd85a503ce0aac7db84f7025209b474f93190312164402285bf020a25c451141e3840a06cc0d58207022e270c08981bb0b4a079c14d82970ada04fc27d93e307de242a0ebc473249a14f20d8c4f7115e2aaa0c4c99b15ad019e2c782630c7a019c136403980724eda0c3c5730ad604fa0c2c1d5020a0dfa0c1c11909de45520c0c4fb157a241448541738d5617a20b8c5e302df17a409f4009887200220b1c68b1b4d058629c8309110d05466d1928e829f137c187413f803e16fa096c4430efe0c5c08e897a81fb1644a8c90f50b7d03ee35185e281ef462410540ef8942003c2c8800d0fde0ff454d803d246639b206ec8bf1521036e05d89151d9900d674e8e2101ba372c7508dd512a63a6401a81d681ab0f6c32d40d1a65609cc84e86370e3e16fa064c00f0ad215cc0fd40b58d0602ac00f8989148902ae00f8e70810b0c14155408388b6506201bc0370066353a040cd65269a356a035c4a124b9018e0d4895680a7003c14985a31b4101360ed8117262d012e3c28028809338c41588efc8057073c95440259ba22a9a00fc5bd29ea00ac025840f0822007c024800c803f003c00f8ec90b6600ac025841123fe18cc4a6840f109e00942dc804d20d625847728d731dea034c133404d8056012c2088633081e0ecc00f85bd29ea446c04080ff0936329483880a9062e0fa2025c02b003e0154012911b0b7216cc2de8605009610348ff8633129a013404189a30fd602047f69345015101362d9802b009610348ff8633129a021c00f85b90b7a003c03b89151345012e0158055004a007c0078605009601dc0268ec11db6) (ReplayFast.packedGroup 6 0x34946938861089a20aca2784bf184d01b60e88631225609f423088271a4e216c327864d0ce20b54036837d231a2ea2036cb6b24122cfa023cc19186628e41be8228808302ac24a801f1ce61a0c0c3849f09b6163c318841f08e6107420983ed010e03240208047186628e411e8c2e808f107c926847300aa1d84023806d03a236e43f340478ec2003c6168a35011e54ec45c40418d06007c73980ab001e125424f841f08e6104c0c3841d010e1024064922d07da493402a85a5209e136c2c78631008e024405c804109b2361c0dd80ad22522a8a05cc0b3016e02e45648a00808318c400f800f092a127c20f847308260fb43418e730156061c20e80870192163c26d8055249a011c04880d1011e0104335886110061fa488a90ef18ad03465de8a0f176a1c440ab88b8811f193c337808f15d50246389806d065e1b843f3406d80aa0244693806d039a00ac46389d48123003c32788d513ba023e0568d8680db1c4c3358d2710c2066c4974047801e011c0368a5f13de284c38b88c7015a275c6c38d97050e293a036c23d00562f0c05686d51b0e3172023c00f18d6296c5df8b311ede02b46c38c588083007c3418aa516f226248a640338b4a04fc10286cd0b221ab411a808f040e0104023824b07064ee46b28e951d4600cc62f8fa4808f01040fa8207011e164402382e71aca3754065806d1d29011e02082070b2207d404782e72771010602080470ada0a8c04882988083081c00f808f00ce1b341ab80470b2215b42b585a503ce4bd4068824b00164cac84e82cf0402006c02c870301520104121847281a325a412881ef01120234803823b23120622047c6cd06ae034402085bb011e0cf2068c0470b22034412880f303e62f02079c0d1040e1b342c88e53003e16ec07941efa4f225a2079c35704a203cc336839281e73694179861d08e6106c14283fb151603cc28e81ee81e72e7c60040d181a202462c8856d0122427488840d1803e1b34125820706ae079c99585bb015a029c73b826d05ee03fc4864091808e40241cb404786a21b32020c5a503ce01042c880d080830e540208383008e092c3664047808207cc00f8557072a0e0c10d85ed0ada0a649dd8447012218048c48205040e079c1cd804705ee23f40a590950b0203ca1cdc39500824eec2238601070602440f3810701fe0bda020c395231208142d7804106a226c427a8351200e402400f904f072f4bd42574041840a46242d7900700c24eec2828255049e061c947892100821f221cac20707a10e4e53a841a871f4274347438b917e09421c3c64f0ced0516174892d02890dfe060837b017a245a1bec1f723610dde5d0865117e90da62c881fa86bf0b540408ad30562389c1ea8e2486bb0d444354359823247f21aac1dd09e6474a002c0050cfe08da1a9c0890122112a1a6d1fd020a42421a3d27720ca25f219dc7290a69078e0f18a388043015412a80210ce503de91980f6863346c4135826908e61bb469042cb87b6352432d429184a21d7a13cc221159909767ff851684b7103c208844284871124206844a837f06fc44f40db89f6090c88480bf01b5090e2fd8abd0bfe191211fc6530c5d048e09187c4847b179c38b87e68247048ca8f42239f6a2d4c13c8a1a837f0a5c11f89ba830315ec148823281d71a5443e90a30c960a2ca6c80ea82bf09f4a12415980aa00aa04bc269128209aa015c15905c6025c59783912826057c59a815912462c9401584e1162500ae0ac81f309ee09bc0dd82cb012e2cbc1c88b0513da073c8c686f30c9645148cd815f166a0b744a28b37020606fc96c94bb0055057e04b8b2f11ea056604b8b2f2aee057c0ac8097165e0bbc59b8b0506720b545768b350c9e18d4196810303ba2bdc4f68a9d0ce60d9c015925509b61ea42aa88531f561a04595415f812e443c597415995da025c5978391160a0b5c04b8b2f0722504c0ac8673012e2cbc1c88b0509ee003c38195770026008c59b8a9126f6083411187a718522bda0acc09702062cba04bc181012e19cc0018b370e1a14ec11e810503aa27b458983711c2607449098b2510461e6c0af8b05129248c48828b35063e0d2c375896d0c9a2bdc5768159135e4e4c1458adf04b6514a0afc15f05ba0b5c59a825d15d9060616a815f26e1025e4f6853b047a025c5828181166a09741b8936b15d906060c08b04812f08f496482e92462441459a8e05063e1ba43918b3711da209c42d8b13012e13bc5928635246d025e29d8371162623b4411880f104e1f3c0ed82e9039a003c74f890b048601948d48b2b261e1d648768097259a0faa121d03705b22bb211ec23d25920d1a11ecb05068e057c12e82d715d9060616e815f8a760de419d815f0ce614742908b2b166e0d4c11e834d16260604a3c831904864e6459a435386f2504a0afc003166e146c59594130a7608f40af8181869a2c4c5928da3030243947a483b716390d3622690e513990d1ea688b34867714ec1b890d7037e0ce40018b3685574fb474d42a385560cec151431989da0c6219ac481298d02968328c7901490c4e26e83e483071934015415d820605740578055160505760018103033a060c081819d18120c4c0ae8bc88627040c19682ef180d05760ae90e683070b8c5d0415f82be060a188c43108350c3e73b8e9e85ef00b40fa893e837f))))) (q (q (q (ReplayFast.packedGroup 6 0x6f6026801f000638f47e780a90aae078c0e482d505de034c3d082852a4e2eb43d587a7051a1e543cd9035057e0bf461381ed041a09ac37681bd1181078e5e2828517a5075e0eb871d001e16ec2da863b04e5075e1048003009a007c7e780a903ae155c3d081e3131201a411641e38aae003469182a283af013400f80a9001e07dc65a957703ad07365cc832d17c901ee17d81a12649013688d81e7220a1c8c88782e903b652649648055009a1af41b88b1113c62c5c58a80c3197a43340e88a9315ce21344b680790fd901360f391050e461c1ca4c831f221e0ba40ed92c9001e53f41a481e9009a32f47e490cd050608340be807b186a2ec45eb8461042a079203dc17d039a003c03d8bd317aa2e5c230821512d901ee290800f042a01ea0beca0b147228641968a3a809b4b241688229047a1da40e6852103c605f431a832d01ea22ec29b84db019e013450541e9985a28d4278827d197a2dba0f3d1050e46443c1749499259249340f394fd069207a41688229047a1da46168a3504fa2dba11ec9cb155e09f453d422997a6286413e8b4c83d3493417494fd0e460d240f4870703b6003c12b919d1f920a0c27881cd042a152441388230f2a1f841148a3b186a2ec460d8bd7265e0b649208951284908a60e6896d175a2e5c8868a0a842b136c48541e7a21e493423991050e461bac17481db2592015435e8b1113c62c5c58a9321233a074457382d912da3d643f68daf0ee9070e22689ac83732654100406f86a201ba0afc5b512e104b60fe8ba68143028475e84a102be04b425280ef0415057e252812d09361b3409b801f1dca08a44ba8e5f1d963b8c1f484b51476057c61a412d840a129472140a19d7a02842508ee5025a06ae2c881aa825b129426d80ef0cf6041409684a509b6079c02282ef20ca2af42c885a5093603cc11e8bf123121304133801f25922b041b0836704fa0a1406d8a5116c104b6102812c82ef241417b412d820a12940f385910b4a037c1ce92c906c20d9c06d80a881bf164409f40a181423af206ac0570ba902862508591008a126c0bb8105001e4cd425280ff01de419405080d506d2168c038866723562af47838bf1025a0a5c7e587290e3a103c17883050c2a0d9c11a80df049206e47d18c6704cd06e60dc8fa11c1e3c842e2802f167208520dcc267019638446f586b30b1249c497e40df9f3e3e6c7ce8e0d11ba3c7a06ac0450942126c0bb8105094a03bc0508c7901fe4cd400f800f0b2220f406a8f9b01be3f2c534857b209e03cc19d836704ce029c6ab40df8b2246ac064813e81ab05dc25084a501de31e400780ff008a20f424d8543266a007c2c880d50cc246ac170862d09bd03560bb84a1094a03bc63c800f01fe011441e849b020a028400f8591052e3f2c18286150af6035482780f306760d9c053824881ab3b8c76583db1cbe12d42ce837305950286143823f01aa362c05081c281ab03546bd8f131e023c2c787866907b6037a06ac0d51f320a9479940d5837219a41528d811e5a0f6c27493fd01a906e66da8e9103723e3a11fc00f06d201c41cf8abd025a0ff411f8934850f3a7c7cf82a51e69070e7828e9f1eae3c9c0e18f4884e33f2c15542499b1636cc6da8db11b5a35546be866911bd08f608e83c482ef05dc2508ee482ef0094007801f008a126c250859104520bbc09381330a860ba411e8177116222fc48a423da66a137a114c2ef06d106060c08c110539088e08385d48427215497841ef81ce531a0f4c899185d01ee0e6807a8337088c5a58a1704462f2a0c5c0af0339055e1f08e9e829f085c50e40f38e3a0e3a068c329066102e674582a51df102d615d826a806300c44c48255004a00c42c780b500821034abb8ecd133e11ca05ac01f016a163ca0e904f030e041c020802500624d5413880ff0dfe0c3a05ac0b5010e094205ac01f081a003c012858f093a03fc05a8fad0b0624b205ac00f004a01042c785eb298e18f4110891f01ee112a055c193049102861f183db1e91021e2da867f004a01040f4898d0fed00962c78685003e081400780410c62061c09f818b00620ba4827941d00a6168c1049577069a028409380ff020e0b2404382ed004a08ac4b940a180821a1400f8209031600c41a695770b1e04fc2d1818700a6507482782e9040a18c483590fb1592021c121814f0041021e2b38087176e3c4417185ef29f6349a048c515041241aa047cbb71e22291c526408786b647ec22a82130ce22de4050406d803e0612023cbe308b2287a020c4f90d06007c023804100da3c42023c0ab092a007c34185a50b1e50740c3849f06fa09bc23981b51002104c2048fe90061010624a801f1ce601b402088cd1499010603680870e26136c341801f1ce6127c055858f283a16842d284a30082011c82786310c9a48dc19788611056430400181230bde14240418a28810f010400f80ab011e29041be8086811f010402a80ab0b4a007c2c78683209e127c047837d10f611cc6238b1b083a0a14125949917d9023e00f8087976e01b605a9498808f011c0368c2d182a28d413e837d16dd01b602a863100da278c51791b101522bcc4e581cd010e34946938861089a20aca2784bf1465021e327864d14164824518406d80aa18c40e8806d182e00ac1be80a915e62abc043864f0c9a2eb49048c20810f) (ReplayFast.packedGroup 6 0x52c766803f0122021c3a1406b80d6011401f84fb029501aeab7800f0b2213ec05480750df61bb437a8abd00d6094c00688b680eb01d4709806302963b344cc81908153003c011801d17750136177804d01ca0114ab784fb094a126c55e94c700ea06bc04bc5a3068d01d62528045074a003c05080ef249a053408a89c0809b013427d918500ea065425540918292052c55e8119246606da03ad1850ab1013627d82ef1d99011ea668018804f041c0804019803e013402380d3012e03ac5cc8a1f1f9e02a419e807517c23c740e8801909b625b4a1f8be7104e07943ca8bc512a213bc5ee4019812e013450f80751e3a2f8402380eb067a009c0698b9901523a7ca80867500322f1414c81cd051a2f9c793800308e638f43d0815301c1006604b804d008e034c03a8be1004e03ac19e8e9f2a02046450f8f1d1f9e02a4007821703ca0e0c45881df0032282203ac04d004e3f3c054800f0e063f248654027821e013402380d30e22025c0758b99143e3f3c054802717ce26f41968bc5042e23441288e3d156602542948bdf029e0654916404785de011c026818b1f9d011e02685bb008e025c06d8bc51c7a054c50f81c903da03ac5cc8e451f9e02a414680750436098c2be816880eb0e0c866807517b62f7405b86510222024416240db809a02a40238fcf001e081406d4047809a02a47e785cb001e16ec04b91b117b6011c0758b99021e048407a8107062a2f148e4828d020a38f43d0956f17c211cc38b876904823cac5f38bdf05662232090c2ef009a02a47e785cb001e24d43e9809702422f1410b910b04d224b44864121809a048471e80a91f9e172c00789350ca6025c8d88bdb01d62e6450f810f02b646f45f3415b82a607242f380b70e161a54886884b17c223945ee4121809a02a47e7809723622f6c02380eb02ee040c23986f881d70134054916f009a025c07581210a760572075c10f009a034c38880971c7a056c5e2836b021e025c02680a9197a2f6c2f381f31f9e0b8c0de80eb17cd056e0268fcf02b602a2090c04d01523f3c090804d1f9e0b8c0c54177842e53e42f941218242056e10b918e8243013471e809717c2043c50f80a91f9e2f1488681bd17cd043e04b804d17c503a600e80770dfe2c040e0409786f23f3c365800f012e0694074815b146e025c1bc86cb14320c84087838305ca282c18195290f561e544a880751461043e0748a1906f208340878a0b060604840adc1d3039628d408189ca82430de4146832101d228dc090952914761e9c001879b05fa38f2087c6cb22de025a074c09706f21b2c0e78285021e078c074820d22de0c841bc8bad05ae0a340908c35000638f417e879b0f4e55dc3d84121851a0b5c19082ff24a903a61bc810f03c60a140e780970d960e0c86682e5182e2eb405b82d701d22abc0018c35249e056a074cbad051a054c0bb409782fa043c365837901d207cc0be8285039e034c16e81e30642549c3d3879b03ae30d4090809705a6083461091470afe2abc0818c2c82430de406982dd02fa073c14281d7186a078c19095270f4e1e6c7e786cb01d207cc3e98cbd05164024090903528a62abc613820d0a262e7413541d786f21b2c07481bd1f9d03a60be8285039e0de406982dd0d96095c5d681d703c60c84146832d2a4e30d43d587a70006009c3ca879b1c7a49044a882fd01d2509410683831e49075e087817d86f2034c16e95091f9e1b2c0eb817d03ca28ec19c81e704ca053c71e8a33056e53120f3c37901a61b2c7e781d702fa079451d86350672085ca84819511a244b41278e3d012a0c240e584bb0b9a28ca0f2d30706a21a7c0d481b5049a45242ac86c682fb0de406981d714160b74a8486cb143205f4190828d0006009c71e94c502a60b0407081112aee28c4239924d123a3c9a0ebc37905ba3f3c36581f305c6451410b90a3037a01a451d86351d4903a614582850e822eb4a84837901a61b2c0078195066e531408787ab03c60a6414b879502a625442ba857b0ada007407480e118420f2c26c41bd83e632f4171939321461f4c2e581eb03fe088c0eb412185160c940a98379050a487c3cd87a726f6048416e80d282431b2c16b916f1759043e1bc81211c7a043c7e786cb001e069617780da82ef0c8c0adc07518410486365837911a23f3a087d50906f2034c3658fcf042e0e0c14281cf05ba53143d587a90f2a214c0879145175a048461a88c50d3e0d44376835d071a1b1a090c64f05ba18d44a2868109b6309c0a7828b04ee46b4610410faa120de406982dd298a1eac42d8fcf050a1b2c2ab8c3505c60e1c5d640278006013400f8fcf0152155c3d082d51c7a095c02a82ef01a6009c5058a1f27922864327828d03960e040a980e10f561eb43d38acb058228bc3ca87e90f361b6c34b81a502220afc17e94250f0610ba013c01f009a000c71e82d51f9e02a42ab82ef01a639143d081c903c6054c0de8b99051a03845ed8027016e4d6c048c7950241009e00f804d000638f416a8fcf0152155c17780d303c606f45f187110f422e640a9828d01c22f6c2f3815b0d22193ca208bdf0222043c5ee802709de120404840e1a36243340f6820d241a0afa013c01f009a3f3c0548557001e041c09b813b239204cc01380c30c0203840bb402797b652b402384731e6e028479a80271b01)) (q (ReplayFast.packedGroup 6 0x48c403e80ef023e032408b92c5059e02ac10380e50942041c08280270ce64f9c2908019029e25fa077c391284e0c7c02a80e30ce23d7ca4d88610c1619cc4159461069644ac6ce86b113ba065c4ef40e380aa0c9c16c827d15a102c60718085246202c418280410545038e04280b1118648c418581db027208ec0cc8261138502c60428889246202c40828364816302140558041016102ae88286eb1106081c9624085803e13dca0980ab155634f4137814903ea010404680850163227415140858156007c5558149282613dc13781f5011a010469e805501f62bbc042408d820e041411d808d01c603bc0c9816a8157007ca0981b5037602fc05d80ab18f224349608041020e17541058fb703e609d2055c01f2826030c05f81bb035a015401584f700324f1c05580dd1d9a49f400740ab80aa007ca0980c3005600649e384f7040e09ac05d81c700f2061c1188a9f02be3b34007804108e602c40ce854b15de0a4c055415f803e504c27b80bf037606b406e4149803e2aaca0984f704de081c0a5868903ea07dc08e82e709ee007ca098aab04de081c0a5810702c207dc4518429029216ec08e801903ea12e403f822b1686057c2ea89630601058600f941309ee09bc0fb8207029604745558055020a19cc34481f51a7a0584577818882c3007c0d38b190c9e006402a925b22620a041b88aef28c505260ee81bd044e03aa08ec00101bd01ce1d185ef039a01ca079c9b50c6a3c4205cc0b91d3d031e2cf8e2e818b0fec0b040bd811a1d12059cec70562389203fd24d08e602841d281ca802f005c753407589c60062029c63510c221bc368907e809b539400c403f8c3e1a9c063402d88165564239400f818a163c01280410f32188c103800f24662ffc0fd400f818a010400683890031003601f8209040e1644006801f0c3246c403b802d030e0da4827951900a6096c00781a507f60ffc2058ab7032a06740a481c10166124c0b48a0d0099003e0168369001a007ca8c825b0b22061c0298207236200fc104861901fa267c23581af016602f4007811d036e51a42498169141a08bc11c804d805627a433982ad04fa509c56c8ad1151a2b6a016c077003e00fc1048591001a13ec2da92c9009a00040db83a103aa03cc0f0857b03be01d4016807f051d0786029810124664f8c22540f38b6a13ec1fe83ff020203cc49b81c683bf031c070829483af0094102932b04d507360e789d28117066c4da8f11065a2dda014c269003e00a439884df004a022a0e5c4b90031003e007837e812f003c04b415f801e057a0c0c00f030105160078144838f003c4964005801e00120e1c00f04b9070600782788347003c0d141bd801e0a7a0dbc00f0441069600781f081f7003c07d403d801e00f2051c00f0145065600787028327003c4a54191801e260a0bec00f1b0d05ee00786a282f3003c2684177801e2eea0b4c00f1b6d059e00782cc82c3003c3bb415b801e36ea0aac00f1325054e0078cb4829f003c4ce4149801e2b32090c00f0841047600782ec8223003c4c3410f801e05e2084c00f12710406007893481e7003c32240ef801e059a075c00f10090386007891e81b7003c48a40d3801e18da066c00f11fd00b6007802c818f003c2c240b1a82602c48d88a6e80fb0ab431a845680e3003c493952d052900be73b85671d3d0086833914e802f3ad40178eb1002e359c010801907c60f6c03e8ead1d52375c1b4840b00e23aac20f8b708043008424d8e22804300bc00b80f5018e34ec8358020818f006403ec02f1d62005c6b383e308223ab2017c4a11c4600bc6eb840f1d563acc75a849f1d6e16442498eaf018e04fc0d5859512b2395a017c0411d6e128404a80171ace3ad4017840b019a3acc0c98d3b0d9a1acc4ec402f80823adc75a85890942388c2c880171ace00bc7558493073201f42e18eaf018e04fc0d583690b2a395c4fe81e125a5031e0208eb70d1a0ac474940b781ca204204cc45d0031025e03c81dd00ee1082048c0250295021e072816080eb007408e83cc8073003c22683b300724932035c22d054238841538e7c800301ac0ea81db0352071cab783a501ea011409981350262129455e8429093603fc07994c70a2a01d42268473081606bc1da91892356021c0488097137202dc00087cd209205ec0aa8d6e8003107c0008a2714ba28d45078a5907ce0b5c0178f5b0bae3d4a000c09901a62f846028ba117ea30245fe8b0306ee0f9c1b681110e16055434986ff018e04240008b6081a70264142802b0dfe2eda05bc9d315422b1413f827b0ce61bfc541409790e2151c41388250f9e412405b809713960c4c4e740b7812e2dec3698a330626292204bc01901960f9a048c26701962b040488d8d1b2a364c6c482850d661404601408780d604cc09a84a5008a126c03a956f0822102c239841f298e2af407f81af2312021c21481a90a2a03cc0ea81db0cce379404b8df91c0237fc6fa861725d63f8c97e4097a35602465608a8f050a2942043c4290352145407981d503b655bc1338b7b1bfa381c70c8e0b054a0d841a08df105e208d4182886d1bd901d60358133026a129424d94c7001e2af41d280a10386374409980f680d70bbc026c04d2ade01ac239840b00ea1284252800f0b22126c17694c7012e272203ac06b0816104400784fb0292) (q (ReplayFast.packedGroup 6 0x4cd4208825506c200e40db8ef8805f03642c884a1001a000406f81c5030e064401780c91f9500be24d817902ce0114017801f803e03fc068402f8e5e00bc07f86fe81b3168c08e40d5803e03460d7815a8197169408e4017802e0abc76383e11af1005e6b383e1002d030e06083390309024e20b8af880db02ac0368105027604d409c92312592125c1c8904306921bac37480c32632024c0e281cd0332103404e92f50ad2144486691110371030e03692c9000e0662036c1390332024c03680e9219a13e404e406d8272024c22680410332041409d80f5024601b4128809509f600cc0df817f09f20692036c041033204e409a8129117e02f4061811500da3eda061c30b26320c144e1940f000d02f611991591efe178c0c340ad89c6349a028d577004a040c887836106ce0c1c18280a7015a0774028813b0446154c4598411081a1f1c253405180a211aca5f405183ba13e42a9811100a2080c0f140b183d61072051ccb11d290286188809c813702740c7853c8113022405e407f80fe04f422e8160811f044c751408d8c02030c121406788c2470202ecf8b1275016619b841523820ac4697401185c607742798ffd2262067c4d88011021e01e40c98900809713ec05782ef01f101261a494988087428c43e80d9213900e61a8834901e5003e007800d1d79003e1d2800f0072006401d80570b06049409c92330212531c5568236807701041c44039801e00e477181391dca02841d28eeb007604dc09881251d3621fc021838900ae088c9e740439dd63a6c334858d074e1ee440584e905560354765403981ce04c4092887f038d00de20880370082128429e80ab015e029c24980190082164425080370822010c16a868d040a07141b4818702fa331c125887b05d2048c0cb81a70c9a00e4a319577034900e609180f3297e0e8c0474037881e104405580af093e13e40c6803901fa4cac34680d1009100a601480a2806b00a469b40078032081c2d282370356061c0e28205000e07cc0558033006a401c8c489af01e62b4a01ac12d04a1001e0e28007053244b40554007840a07142d28237179e081c02580190356061c15182b9020e001c10085af003a017402c93db017202ac09a823b04a20c2c06e40078032169411b8207035600dc0e281f304ae08140758d6500ce032c7518bcf000e0a24305809b006a3a5415183e101724ee4a5593bb087202c4046403585363f2c01a409b84e214f2003cd650196006402a878d0eaa026c95d80071d2a3a649dc836329563a6a075c2070b4a08dc0e282050f0a01540f981f501d63694193914b120a0a6406d82a281d7032c1618fcb01010046008801b00ee03aa0f5c41b02bf0fec04e412f82be117422f812e83d3010434682a283bf08140ef415f82be116c52e407f88be116c52d401f803e01fa079c01f01e502d600f80b4823b007c08e402d803e00b20f3c01f042101f600f807c805f007c0174001803e000201cc01f0071034600f80d08063007c018419b803e066a047c01f011d079600f85ea83c7007c18c41e1803e0a420acc01f02b106be00f81ae810b007c0424163803e058a0efc01f0ebd03f600f80fc839b007c7d64123803e048a0e5c01f133d071600f904e8383007c5a741bf803e26d20dec01f1b7d06ee00f898880b7007c02d41b7803e159a0dac01f0c3106b600f8b76834f007c52641a5803e2eda0cec01f2a35065e00f8f108323007ca0e418f803e290a0c6c01f2499062600f8730830b007c5b1416b803e2dfa0b4c01f171d058600f8a5e82bf007c530415d803e280a0aac01f16a5053600f8b888293007c5424143803e2d1209ec01f18d504be00f8c6c8183007c5c840b7803e2e1204ec01f08e5012625080491d410236055809d04a2023421a8b2c813b006c00e80c1165a08ec1fd809c8127128420e84a1003202ac049824b07a2041c3ab813b041602dc0054093a932007c02086cd015653b4127813b033203a44da8545022a07e40494115820e17547db40e98276041c074826101190146028813c82270c5c77f410b8552359a002c5a3030e001207dc15d14f103be1008fb9222103960538e6a81c713bc4d840dd8dfe086205fc631006502ee32b82ef237902d61da8da316ee066c526842d222502c64c5841a81530054054400983760022051c105031d024e27d8e7681170ccc29b4069837e238a02dc02500d1002602d800880db07d4049402b820a0642014c00300da007c08181d5020a0b8c1778209040a4ac483590fb183a044c08a802b005226a4051808b02161e4c0e2406d85de02c42c88369003e54640818105016a02ec057806c8177061c0ea8105031a0dec8978419289254c205ac4730822102c1bd844a81630bbc097801f020607541028187016211cc0a191b1239e02bc10c40b1883a02bc055c01f005700ac10280ab00560ba40c2941309ee09bc0dd80bf01760552055c2090055021647b822a8057015400f802b010a0e4488292c90dd602ac0588225055a509c43e801909c6038c74f40b181620214055839103b6007c27b81b30376044c08c826d04de081c0a581070dfa368c1a9807e816302ac04281db09ee314c0a6807701b902ae04284f7016202ac05a826d040e07d405d80db121902ae00f80851112115c1c880550056509c96482ad0082136c88286eb03b6) (ReplayFast.packedGroup 6 0x6144fb8b5b013a22e41f684188003004401086ad008e004c013802f069e27dc0c2846114f205fc38b831f04822d7c04a852121c602c404e80011c95008696480288027009c00980212706009c009802d002227dc0c2846103a20254356802f004204ac53c8521068a45440bf90db105203d40d0875b01ae13ec03288b6805b0044013801300424e0c12a8046802700440098067008e0954008801300ce011c04a802716ce01f4127800329da08349438a790656465c5af8895257a1b34a3481a90366125424e81c7028d004e008802d16ce0044023804500262cf2022c011004e38dc03a89f70c9e0b6494c8b588027093c10f801305c6032408b8153021a0b3c08f82230f9100b69c18029804e014c0254027805a00445b0804900cd0046014802700221c641bc80452aee013416e828501e606fc09194c50f561ea442d88530d0227fc0ba831d036d01360138379032d0116013804500972e2c03a801a808b012c00880270089012e0148b6f05ba0de40088719009653143d6882b009a0692025c379024500a601381030052000c00d8b8c8053040c013837900420692013c029004e000c02540278052017402a806f00b2009c5038521138d0166014853b00ba015403780110032116c0e98379269e20bc3d78059004e281c4e389ff082a0b544af89f30cb242bc1a1811f010a01a4000810700da070c19a815f1ca90216037808480ab004402a860880b3017403780110052006422d8285140e01644e3406f8c8601ba02ec029034600ba025c12b005d00a600882852ade2802013c2850023004406081a300220304abb814d02ba05a4014831f004d00a61bc804b00520522025c16900220304abb814d02ba0cdc013d543003100463568027003605340818149067e01740a1801b029a05a40ae8379002203cc16e816b036e060a013c05d02860b8c356815d06f2056447a804b0cb205340a4802f0686006422e8059016e1aa40138069010b03940e3406989f63ea2013c11f2352009a02ec6ad02ba073c00c805d003605a40a682db0c9e040c0a4937b0f52214c31a89450d02138405b831d02d5017600c86ad05de012c042872703ba19ec02e807d056a0de41b080690855017627e81dd0e4e0bbc15a815902f60654054805d02c90216356804b029205740a6845d05ae1052025c12b02060534017c067005e2d9c0608285140d00be03e804b005e05740a480990ed100be033807d005e0a148868a78805f01f401789c680970214025801a810b006c4e28067a59223a400d80850155006e033801a810b01f488286eb221e0c6c4748b8d029a2e2c54189090c6a26bc1459009244254cc3cf8b7d10b62ac45b7407d833601f45aa808500ce443c5a8408580fa2d54abb8b5100a6066a03ed2c90335006e0108b928027004c00d821d0f2101d64748b6502d20116142804480cf014c022802116ce0a14060405380ea0084474805300922d5c02282e924620c7c88286e90dd6076c060912b10461e6c0338b49022e26bc08f828b201240d45c391a901b61454076814480cf0af400c405391d2008402a8ae2808b0084503804500aa37bc4ed4045940a057438889f705ba01144e394c50f5a20ac4fc804d89c6244a022c0210006281a010c021008a01544ed40458042281402289f70c6a0b748a089ff084e271ca7289f8808b057418d89c7009227d4017c02f0ed10086010804500a60c6c0264053808a05a41428b64809b0154570404780aa2b52022c021008a056418d80450d5a061404c80c32a820062022c047104e216c022404780ea44aa022c07500421c34356804501e6011433586710c9e193416a81ad034e2d040ea8105048d011631a867105aa53f4055402183a21c340108a870292118402281c114f6138c909882710b618d455880ad0ce229fc32586d90c9e0b5453b8047023e146c540947923161204352806d0f16031487e81b0808f2094429870d11b61aea022cdfb0291008629081d10e1a0084022815902d218d4a4c834902aa1da4067808a808b008429081d108c24174886882510a61ab4022807d0c6a011a022c3450a421c3435d86d900aa0114570804780922d52022c0ad003100861a2852103a21ab429d819701e601140c2803708c2417435f8021104e208c41586070db21b7c42d816d00a6027c46c82f4808b065c16e804c806f06140338b5e805f116c4fc402d80aa2b7200fcc0f00da1f22006c0ab005a007c0068091001a007c01688b7005d00d60638e9e805f0da4016801f001a00bc01a9009095500be1b4802d003e003401780359c060062017c02d003e09dc896840f1c3900b6006802d005e082a016c0ab006e010400f8591001a1a34128825506d207140c88047006a05bc1868085005a0112042c00d003e010401b868d015609541b481c5008e00d406f82510b2205bc186817303b20ba41b0402d805a02148ac40478b221a340c881c506d202ac01b825504a2010400f800d2aee0d44022802d010a02f2022cf15008d00d61c28163037a153c0238ddd157500be102801f001a052c27d81aa803f032c0178591008a128400680010322007c3978187041603fc093813303be24fc1b7401f800216440c880d9008a1284006801e805f00042508591093603640c38179032200bc022800d01fe24fc06a800d05d2128401a84a52aee)))) (q (q (ReplayFast.packedGroup 5 0x9c5d585a3041e024c17181411116140c05a83550116019404e402b801e001c1054015801e00540098254802b0054104800f030e07141518251225a2e9c14c811b012a024495840299d3e0f4c74b40158412003c10381c500821f241518251225a2e9c04480b70532005400e804b008600ac55d400f80320bbc0078029020e01b401f820b017e01fc07b81ef00f500fe0068099040e0e2403281e4805316ec006800f00ce00a445b8ecd0132081c1c4808500ca025c04e402989fa00a434381e9008220c404d804702e1003e2da85bb001e00a4a76824f013e081c02781b500d61f243118e3b007e016a007c5bb0b6a0034964800f041602fc07b937f00c24eec32a82eb09ea0d64a6380bb2a9a02c455d8309060a4d14a4780e10e09003e96484fb009e3b3400780972aee040c072404f89f601e403b8131024a00b60088176801f13ec03c85bb2592018c0168351025605ec07281c7019a01c4314894701c20404027809d001e1daa038c00d095a0a8a016c4fb0b76081c0da85b5259200b4321818b06c100b6766809b157a0a8c03880d30059027e2dd85b5041602fc07b937f05d62ae404f40bf801a4f0c036804106be4ee205ecd6502ae3a52000c851000102de12b80bc8073095c01c408d811a0002058c25701dd02b612b80f28153075c000409f84ae060204cc2130001025612b81fc81232084000408b84ae17e2042c7d30001020e12b812280ff0e0c000407d84ae06fa03dcd99000101d612b8a0c80df095c0db4069aa920002033d16f000101968d8800080bb095c0d6405984ae069a02ac2570349014e12b928e809b095c0cb404ba33a0002024c2610001011e3008000808b1e2499a841b08d61434a984037803201fc31a812e805f2fcc08583e11aa500b61b081d5137500a626d8041003d008634681c50042009e34681c5040a078418283750531008616f8299069202aa00dc0770445004e0dd82448023160c1c540018002443c000801b002255dc5b389f70a7655bc07d8b650392004c9708b5e803703d40088001003655bc5b2401b802200045ac866709f2077402394bf003613845ae81192561006e00680310961004e008818516b200044fb90cb063a1ba45ae84e1244e46a45ad81951ede0b8c59e4001804e0084008800116ca004c023801b06a201f44fb81850e2e07445ac84e301060af44138b3d10b60b8c02180e316ba02fc91b40018022008400081a316cd00060138011004227dc0c284610e2e011c009831f0d5a00bc1a78a790a42454441188250fc2203c824800101ea13ec45b806500f6025401490e316be00dc261863108ea12aa014c0210022) (q (ReplayFast.packedGroup 4 0xfc000804120c6264401b40418d9a02b201fc5a3001e061c0e29009053a0a640298151003a0b1c032869900d100e600c800d0056008400783d10b4604fc125807f1b8e1f7401c8d228043008412a402ba58e3374a1940158012003429e8019002a02041ef802781663a5200ac0090a7a023c30587c9001e003411a841d049600541ab8391006e009a00ac00d001214f410387c9083a092c01f808f0c1600541a8802a807f006403283c3013500ae0078235015a009e71a8ec71a1639ea00ac015054500260078009004e008c01280410b1e029c206800f1d9a025c0e5809c804f0034258802b05d2003c01386cd007e0004056807d1dfe3bf435c8eb6807f003c01388f30056071478a402780560ba40068009004e00ac102800f0032011c12580af05aa113401f8351037a010a023c24b00ca01fc04e80511755010e026808300fa432ca728054807f006416a800f001a0d84abb80a900e60154026825f095e016480484c7175500ae013800d04160a8c00c80bf29562bd2013c009014e0824151800d038e03c42574015801a348a004c00f002a0024011c02503cd0026007801504a209540c381c5001a00ac102802700320be49e18ba711ce008c00e800900ea01a2013c01500560ba400a802b040a006426d82d5001e094412a8187001a) (ReplayFast.packedGroup 3 0x175405c80a300170f4c0148ed5054a3a0a003c01500320004036800f003a00340038205268a4c649de800b19aa021c052903703110076030806d020e04dc092813100221754084812100163614024401580120064000806d020e003c0098137001a061c9a28015263201fc00e82e90159007673482591cf500562d1800d05ce028400e805f03ba01140a74013800201b4083820b024a015c098802c8013003c0094001801e00340048001033a001401d8018800300240068001002a006429e803507ba009a00ac009001a08249a2801880030024006800f002a0824102801907a2168c09f802b004200e41278cc70fba))) (q (ReplayFast.packedGroup 2 0x19422682d500060d5c171804d01060154a32805c8017001c36680070002003c0e2835125ea00cc006806d0172028c009800a800f001c000806d001e006400681c5048a004400a936f005d005600f801701790046a768001026e006c7db4007800e00040368107001a002400c93c3026e049403b81310022) (q (ReplayFast.packedGroup 1 0x949aa80090b1e061c006957700da00ec011825529da00c404e803d00de0232001c019000e1b340078007006655dc0068001001601b409b9345013a) (ReplayFast.packedGroup 0 0x2ac00c8003001e067400280070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35724 : (runProg 6 (evenMask 217) (s35724,get4 s35724 0) p35724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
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
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 43] [30] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h18 h24 h26 h72 h76 h82 h84 h88 h90 h100 h102 h106 h110 h116 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35724 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3721,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z969,(R Z4809 u72 72),Z969,Z969⟩,⟨(R u102 Z1905 102),Z5745,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2852 127),Z6981,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3911,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1197 24),Z5097,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u106 Z2110 106),Z6011,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3109,(R (R Z7217 u18 18) u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u106 Z492 106),Z4310,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1470,Z5368,Z1470,Z1470⟩,⟨Z2300,Z6311,Z2300,Z2300⟩,⟨(R u127 Z3260 127),Z7325,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z702,(R Z4578 u100 100),Z702,Z702⟩,⟨Z1629,Z5497,Z1629,Z1629⟩,⟨(R u113 Z2537 113),Z6811,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3517,(R (R Z7764 u110 110) u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1059,(R Z4851 u72 72),Z1059,Z1059⟩,⟨Z1978,(R Z5776 u100 100),Z1978,Z1978⟩,⟨(R u113 Z2946 113),(R (R Z7041 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4012 u72 72) u100 100),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u26 Z1289 26),Z5144,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u106 Z2177 106),Z6131,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u127 Z3162 127),(R (R (R Z7234 u18 18) u82 82) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4360,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1501 26),Z5396,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2364,Z6566,Z2364,Z2364⟩,⟨(R u127 Z3293 127),(R Z7470 u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4684,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5604,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6839,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3595,(R (R Z7828 u110 110) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3814,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1086,(R Z4879 u72 72),Z1086,Z1086⟩,⟨Z2019,Z5828,Z2019,Z2019⟩,⟨Z3002,Z7138,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z344 79),Z4128,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1364,Z5184,Z1364,Z1364⟩,⟨Z2210,(R (R Z6192 u18 18) u82 82),Z2210,Z2210⟩,⟨Z3210,(R (R Z7252 u18 18) u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u76 Z610 76),Z4470,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u26 Z1517 26),Z5437,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2475,(R Z6667 u118 118),Z2475,Z2475⟩,⟨Z3325,Z7642,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z754 79),Z4728,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1791,Z5649,Z1791,Z1791⟩,⟨Z2700,Z6889,Z2700,Z2700⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,(R Z4902 u72 72),Z1167,Z1167⟩,⟨Z2050,Z5863,Z2050,Z2050⟩,⟨(R u127 Z3062 127),(R (R Z7182 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4254,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1426 76),Z5325,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2250,(R (R Z6215 u18 18) u82 82),Z2250,Z2250⟩,⟨(R u63 Z3241 63),(R (R Z7271 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4534,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1549 u90 90),Z5460,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2513 49),(R (R Z6749 u18 18) u82 82),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3417,Z7698,Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4788 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1833,(R Z5713 u100 100),Z1833,Z1833⟩,⟨(R Z2778 u38 38),(R (R Z6911 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3726,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4827 u72 72),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1923,Z5749,Z1923,Z1923⟩,⟨(R u24 Z2874 24),(R Z6990 u118 118),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3980 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R Z1205 u20 20) 24),Z5101,(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨(R u106 Z2116 106),(R (R Z6035 u18 18) u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u116 Z3115 116),(R (R Z7221 u18 18) u82 82),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u106 Z503 106),Z4324,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1480,Z5372,Z1480,Z1480⟩,⟨Z2318,(R Z6526 u118 118),Z2318,Z2318⟩,⟨(R u63 Z3265 63),Z7352,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z714,(R Z4588 u100 100),Z714,Z714⟩,⟨(R Z1653 u88 88),Z5503,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2546 49),Z6821,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3546,Z7776,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1069,(R Z4856 u72 72),Z1069,Z1069⟩,⟨Z1999,(R Z5781 u100 100),Z1999,Z1999⟩,⟨(R u113 Z2955 113),(R (R Z7045 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z290,(R Z4028 u72 72),Z290,Z290⟩,⟨(R u26 Z1295 26),(R Z5151 u100 100),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R (R u106 Z2184 106) u110 110),Z6147,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u127 Z3166 127),(R (R Z7239 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4426,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u26 Z1505 26),Z5408,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2401,(R Z6587 u110 110),Z2401,Z2401⟩,⟨(R u127 Z3297 127),Z7573,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4694,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5609 u100 100),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2633 113),Z6851,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3615⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨Z1096,(R Z4889 u72 72),Z1096,Z1096⟩,⟨Z2028,Z5833,Z2028,Z2028⟩,⟨(R Z3013 u90 90),Z7152,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u24 Z359 24),Z4144,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1382,Z5189,Z1382,Z1382⟩,⟨Z2218,(R (R Z6198 u18 18) u82 82),Z2218,Z2218⟩,⟨(R Z3226 u110 110),(R (R Z7257 u18 18) u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u76 Z614 76),Z4496,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1528,Z5442,Z1528,Z1528⟩,⟨Z2479,(R Z6700 u110 110),Z2479,Z2479⟩,⟨Z3357,Z7653,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z760 15),(R Z4757 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1813 u100 100),Z5659,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2738 113),Z6895,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3651⟩⟩,⟨⟨⟨Z154,Z3873,Z154,Z154⟩,⟨(R Z1176 u88 88),Z5077,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2056 u38 38),Z5868,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z3087,(R (R Z7187 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z446 65),Z4272,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5344,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R (R Z6220 u18 18) u82 82) u110 110),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u127 Z3248 127),(R (R (R Z7276 u18 18) u82 82) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4542,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5465 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,(R Z7708 u110 110),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4794 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1843 u52 52),Z5726,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u63 Z2815 63),(R (R Z6916 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1045,(R Z4835 u72 72),Z1045,Z1045⟩,⟨(R u102 Z1963 102),(R Z5762 u100 100),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u116 Z2902 116),(R Z7020 u118 118),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3992 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1274,Z5127,Z1274,Z1274⟩,⟨Z2135,Z6063,Z2135,Z2135⟩,⟨Z3124,(R (R Z7226 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),(R Z4332 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1491,(R Z5378 u100 100),Z1491,Z1491⟩,⟨(R Z2342 u110 110),Z6539,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3269 63),Z7378,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z721 u110 110),Z4640,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z1657 u88 88),Z5507,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6825 u110 110),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3572,Z7782,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1074,(R (R Z4862 u72 72) u100 100),Z1074,Z1074⟩,⟨Z2004,(R Z5785 u100 100),Z2004,Z2004⟩,⟨Z2965,(R (R (R Z7049 u18 18) u82 82) u110 110),Z2965,Z2965⟩⟩,⟨⟨(R Z294 u72 72),(R Z4036 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u26 Z1304 26),(R Z5155 u100 100),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R Z6172 u18 18) u82 82),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z3185,(R (R Z7243 u18 18) u82 82),Z3185,Z3185⟩⟩,⟨⟨(R u76 Z602 76),Z4448,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1509,Z5413,Z1509,Z1509⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6607,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3316,(R Z7608 u110 110),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z746 79),Z4710,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5616 u100 100),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u116 Z2678 116),(R Z6865 u110 110),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3845,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z4893 u72 72),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2036,Z5854,Z2036,Z2036⟩,⟨(R u63 Z3037 63),(R (R Z7168 u110 110) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u24 Z370 24),Z4168,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1392,Z5314,Z1392,Z1392⟩,⟨Z2236,(R (R Z6203 u18 18) u82 82),Z2236,Z2236⟩,⟨(R u63 Z3232 63),(R (R (R Z7261 u18 18) u82 82) u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z618,Z4510,Z618,Z618⟩,⟨Z1535,Z5450,Z1535,Z1535⟩,⟨(R Z2501 u110 110),Z6719,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3375,Z7662,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z767 15),(R Z4763 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1819,(R Z5668 u100 100),Z1819,Z1819⟩,⟨(R u113 Z2745 113),(R (R Z6902 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3656⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3879,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1181,Z5085,Z1181,Z1181⟩,⟨(R u102 Z2070 102),Z5872,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z3095 u52 52),(R (R Z7193 u18 18) u82 82),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u65 Z452 65),Z4292,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1447,Z5351,Z1447,Z1447⟩,⟨Z2274,(R (R Z6230 u18 18) u82 82),Z2274,Z2274⟩,⟨(R u127 Z3252 127),(R (R (R Z7281 u18 18) u82 82) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z689,Z4550,Z689,Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5470 u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2529 113),(R (R Z6758 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3463,(R Z7723 u110 110),Z3463,Z3463⟩⟩,⟨⟨(R Z941 u20 20),(R Z4798 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1892 u38 38),Z5730,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2834 127),(R Z6967 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3745,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1052,(R (R Z4839 u72 72) u100 100),Z1052,Z1052⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R Z5766 u100 100),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u49 Z2921 49),(R Z7033 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z261,(R Z4004 u72 72),Z261,Z261⟩,⟨(R Z1283 u90 90),(R Z5138 u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2170 106),(R (R Z6102 u18 18) u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3151 127),(R (R Z7230 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4350,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1496,Z5391,Z1496,Z1496⟩,⟨Z2347,(R Z6555 u110 110),Z2347,Z2347⟩,⟨(R u63 Z3273 63),(R Z7449 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4676,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5598 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2608 49),Z6832,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3579,Z7822,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1079 24),(R (R Z4866 u72 72) u100 100),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2010,Z5823,Z2010,Z2010⟩,⟨(R Z2986 u42 42),(R Z7114 u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4044 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1355,Z5171,Z1355,Z1355⟩,⟨Z2193,(R (R Z6184 u18 18) u82 82),Z2193,Z2193⟩,⟨Z3197,(R (R Z7248 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u76 Z606 76),Z4460,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u26 Z1513 26),Z5417,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6635,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,Z7633,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z750 79),Z4720,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1786,Z5641,Z1786,Z1786⟩,⟨(R u116 (R u84 Z2686 84) 116),(R (R Z6879 u110 110) u118 118),(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1130 24),(R Z4898 u72 72),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2040,Z5858,Z2040,Z2040⟩,⟨(R u127 Z3051 127),(R (R Z7178 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z406,Z4178,Z406,Z406⟩,⟨(R u26 Z1398 26),Z5321,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2241,(R (R Z6208 u18 18) u82 82),Z2241,Z2241⟩,⟨(R u63 Z3237 63),(R (R Z7266 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4522,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1542,(R Z5454 u100 100),Z1542,Z1542⟩,⟨Z2505,(R Z6727 u110 110),Z2505,Z2505⟩,⟨Z3394,Z7672,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z788 79),(R Z4767 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1825,Z5698,Z1825,Z1825⟩,⟨Z2771,(R (R Z6907 u18 18) u82 82),Z2771,Z2771⟩,Z3665⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3883,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u24 Z1190 24),Z5091,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2104 u42 42),(R (R Z5964 u18 18) u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3100,(R (R (R Z7200 u18 18) u82 82) u118 118),Z3100,Z3100⟩⟩,⟨⟨(R u26 Z476 26),Z4302,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1466,Z5362,Z1466,Z1466⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6263,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨(R u127 Z3256 127),(R (R Z7286 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z693,(R Z4568 u100 100),Z693,Z693⟩,⟨Z1606,Z5485,Z1606,Z1606⟩,⟨(R u113 Z2533 113),(R (R Z6763 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3500,Z7736,Z3500,Z3500⟩⟩,⟨⟨(R u84 Z951 84),(R (R Z4803 u72 72) u100 100),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1897,Z5741,Z1897,Z1897⟩,⟨(R u127 Z2846 127),Z6976,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1004 84),(R Z4810 u72 72),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1906 102),Z5746,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2855,Z6985,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z225 65),Z3922,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1198 24),Z5098,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u106 Z2112 106),(R Z6015 u110 110),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u116 Z3111 116),(R (R Z7218 u18 18) u82 82),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u76 Z496 76),Z4318,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1471,Z5369,Z1471,Z1471⟩,⟨Z2303,Z6410,Z2303,Z2303⟩,⟨(R u127 Z3261 127),Z7335,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z705,(R Z4580 u100 100),Z705,Z705⟩,⟨Z1644,Z5498,Z1644,Z1644⟩,⟨(R u113 Z2538 113),Z6818,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3524,(R Z7765 u110 110),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1063,(R Z4853 u72 72),Z1063,Z1063⟩,⟨Z1980,(R Z5778 u100 100),Z1980,Z1980⟩,⟨(R u113 Z2947 113),(R (R Z7042 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z281,(R Z4018 u72 72),Z281,Z281⟩,⟨(R u26 Z1291 26),Z5145,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u106 Z2178 106),Z6135,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u127 Z3163 127),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4362,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1502,Z5404,Z1502,Z1502⟩,⟨(R (R Z2369 u38 38) u42 42),Z6568,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3294 127),Z7567,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4686,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5605,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6841,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3596,(R Z7829 u110 110),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1090 24),(R Z4880 u72 72),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2024,Z5829,Z2024,Z2024⟩,⟨(R u106 Z3003 106),Z7140,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z346 79),Z4130,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1366,Z5185,Z1366,Z1366⟩,⟨Z2212,(R (R Z6194 u18 18) u82 82),Z2212,Z2212⟩,⟨Z3216,(R (R (R Z7253 u18 18) u82 82) u110 110),Z3216,Z3216⟩⟩,⟨⟨(R u76 Z611 76),Z4472,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u26 Z1518 26),Z5439,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2476,(R Z6675 u110 110),Z2476,Z2476⟩,⟨Z3326,Z7643,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z755 79),Z4732,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1808,Z5650,Z1808,Z1808⟩,⟨(R u49 Z2706 49),Z6892,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3645⟩⟩,⟨⟨⟨Z139,Z3864,Z139,Z139⟩,⟨Z1168,(R Z4903 u72 72),Z1168,Z1168⟩,⟨(R Z2051 u38 38),Z5864,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u127 Z3063 127),(R (R Z7183 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4256,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5326,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2259,(R (R Z6216 u18 18) u82 82),Z2259,Z2259⟩,⟨(R u63 Z3242 63),(R (R Z7272 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4536,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1550,Z5461,Z1550,Z1550⟩,⟨(R u49 Z2515 49),(R (R Z6751 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3418,Z7700,Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4789 u72 72) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1836,(R Z5714 u100 100),Z1836,Z1836⟩,⟨(R Z2779 u38 38),(R (R Z6912 u18 18) u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R Z4828 u72 72) u100 100),(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,⟨(R u102 Z1951 102),Z5750,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u24 Z2875 24),(R Z7012 u110 110),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3986 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1235,Z5116,Z1235,Z1235⟩,⟨(R u106 Z2119 106),(R (R Z6036 u18 18) u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3116,(R (R Z7222 u18 18) u82 82),Z3116,Z3116⟩⟩,⟨⟨Z512,Z4326,Z512,Z512⟩,⟨Z1481,(R Z5374 u100 100),Z1481,Z1481⟩,⟨Z2319,(R Z6528 u118 118),Z2319,Z2319⟩,⟨(R u63 Z3266 63),Z7363,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z718,Z4634,Z718,Z718⟩,⟨(R Z1654 u88 88),Z5504,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2547 49),Z6822,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3547,Z7777,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,(R Z4857 u72 72),Z1070,Z1070⟩,⟨Z2001,(R Z5782 u100 100),Z2001,Z2001⟩,⟨(R u113 Z2956 113),(R (R Z7046 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4030 u72 72),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u26 Z1298 26),(R Z5152 u100 100),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6155 u110 110),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z3175,(R (R Z7240 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z599 76),Z4428,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u26 Z1506 26),Z5409,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6595 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3298 127),Z7581,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4696,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1735 u38 38),(R Z5613 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2634 113),(R Z6852 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1110,(R Z4890 u72 72),Z1110,Z1110⟩,⟨Z2029,Z5834,Z2029,Z2029⟩,⟨Z3018,(R Z7154 u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u24 Z365 24),Z4146,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1388,Z5190,Z1388,Z1388⟩,⟨Z2223,(R (R Z6199 u18 18) u82 82),Z2223,Z2223⟩,⟨(R (R Z3227 u110 110) u118 118),(R (R Z7258 u18 18) u82 82),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u76 Z615 76),Z4498,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1529,Z5443,Z1529,Z1529⟩,⟨Z2497,(R Z6710 u118 118),Z2497,Z2497⟩,⟨Z3359,(R Z7656 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4758 u72 72) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1814 u100 100),Z5660,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2739 113),Z6896,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3652⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3874,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1177 u88 88),(R Z5078 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u102 Z2058 102),Z5869,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z3092 u52 52),(R (R Z7190 u18 18) u82 82),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4274 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1438 84),Z5348,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u106 Z2269 106),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u127 Z3249 127),(R (R Z7277 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z669,Z4544,Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5467 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3456,Z7713,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4795 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1844 u52 52),Z5727,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u63 Z2820 63),Z6939,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1046,(R Z4836 u72 72),Z1046,Z1046⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R Z5763 u100 100),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7021,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z244,(R Z3998 u72 72),Z244,Z244⟩,⟨Z1277,(R Z5128 u100 100),Z1277,Z1277⟩,⟨(R u106 Z2164 106),Z6071,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u63 Z3127 63),(R (R Z7227 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4338,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1492,(R Z5379 u100 100),Z1492,Z1492⟩,⟨(R Z2343 u110 110),Z6543,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3270 63),Z7382,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z722 u110 110),Z4642,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1659,Z5508,Z1659,Z1659⟩,⟨(R u113 Z2575 113),(R Z6827 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3574,(R Z7787 u110 110),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1075,(R (R Z4863 u72 72) u100 100),Z1075,Z1075⟩,⟨Z2006,(R Z5786 u100 100),Z2006,Z2006⟩,⟨(R u26 Z2972 26),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z300,(R Z4038 u72 72),Z300,Z300⟩,⟨(R u26 Z1307 26),(R Z5156 u100 100),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2189,(R (R Z6174 u18 18) u82 82),Z2189,Z2189⟩,⟨Z3194,(R (R (R Z7244 u18 18) u82 82) u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u76 Z603 76),Z4452,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1510,Z5414,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6611,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3317,Z7612,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z747 79),Z4712,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5628,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u116 (R u84 Z2680 84) 116),(R Z6867 u118 118),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z4894 u72 72),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2037,Z5855,Z2037,Z2037⟩,⟨(R u127 Z3045 127),(R (R Z7175 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u24 Z372 24),Z4172,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1393,Z5315,Z1393,Z1393⟩,⟨Z2237,(R (R Z6204 u18 18) u82 82),Z2237,Z2237⟩,⟨(R u63 Z3233 63),(R (R (R Z7263 u18 18) u82 82) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4512,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1536,Z5451,Z1536,Z1536⟩,⟨(R Z2502 u110 110),Z6720,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3376,(R Z7663 u110 110),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z768 15),(R Z4764 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1820,(R Z5669 u100 100),Z1820,Z1820⟩,⟨(R Z2750 u118 118),(R (R Z6904 u18 18) u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3658⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3880,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u24 Z1184 24),Z5086,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R (R Z2081 u72 72) u100 100),Z5959,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R Z3096 u52 52),(R (R Z7194 u18 18) u82 82),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z455,Z4294,Z455,Z455⟩,⟨Z1452,Z5352,Z1452,Z1452⟩,⟨(R u76 Z2275 76),(R (R Z6231 u18 18) u82 82),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3253 127),(R (R Z7282 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z690,Z4552,Z690,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5471 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),(R (R Z6759 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,(R (R Z7728 u110 110) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u84 Z948 84),(R Z4800 u72 72),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1893 u38 38),Z5731,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2837 127),Z6971,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3746,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1053,(R Z4846 u72 72),Z1053,Z1053⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5767 u100 100),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u49 Z2932 49),(R (R Z7037 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4006 u72 72),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1285 u90 90),Z5140,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2171 106),(R (R Z6103 u18 18) u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3152 127),(R (R Z7231 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4354,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1497,Z5393,Z1497,Z1497⟩,⟨Z2351,(R Z6562 u118 118),Z2351,Z2351⟩,⟨(R u63 Z3274 63),Z7452,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4678,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5600,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2609 49),Z6834,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3589,(R Z7823 u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1080 24),(R (R Z4867 u72 72) u100 100),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2013,Z5824,Z2013,Z2013⟩,⟨Z2992,Z7121,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z340 79),(R Z4046 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1356,Z5179,Z1356,Z1356⟩,⟨Z2203,(R (R Z6186 u18 18) u82 82),Z2203,Z2203⟩,⟨Z3200,(R (R Z7249 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u76 Z607 76),Z4462,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1514,Z5431,Z1514,Z1514⟩,⟨Z2454,(R Z6639 u110 110),Z2454,Z2454⟩,⟨Z3321,Z7634,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z751 79),Z4722,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1787,Z5643,Z1787,Z1787⟩,⟨(R u116 (R u84 Z2688 84) 116),(R Z6880 u110 110),(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1133 24),(R Z4899 u72 72),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2047,Z5859,Z2047,Z2047⟩,⟨(R u127 Z3056 127),(R (R Z7179 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4184,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,Z5322,Z1401,Z1401⟩,⟨Z2242,(R (R Z6211 u18 18) u82 82),Z2242,Z2242⟩,⟨(R u63 Z3238 63),(R (R Z7267 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4524,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1546,Z5456,Z1546,Z1546⟩,⟨(R u49 Z2509 49),(R (R Z6731 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,(R (R Z7683 u110 110) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4784 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1827,(R Z5709 u100 100),Z1827,Z1827⟩,⟨(R Z2774 u38 38),(R (R Z6908 u18 18) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3885,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1191 24),(R Z5092 u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2105 u42 42),Z5991,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u116 Z3105 116),(R (R Z7201 u18 18) u82 82),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4304,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1467,(R Z5363 u100 100),Z1467,Z1467⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6271,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨(R u127 Z3257 127),(R (R (R (R Z7288 u18 18) u82 82) u110 110) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z694,(R Z4572 u100 100),Z694,Z694⟩,⟨(R u24 Z1617 24),Z5486,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2534 113),Z6772,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3501,(R Z7744 u110 110),Z3501,Z3501⟩⟩,⟨⟨(R u84 Z952 84),(R Z4805 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1899 102),Z5742,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2847 127),Z6977,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3724,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4811 u72 72),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u102 Z1907 102),Z5747,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2859,Z6987,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z226 65),Z3931,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1202 24),Z5099,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u106 Z2113 106),(R Z6023 u118 118),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u116 Z3112 116),(R (R Z7219 u18 18) u82 82),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4320,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1478,Z5370,Z1478,Z1478⟩,⟨Z2304,Z6460,Z2304,Z2304⟩,⟨(R u127 Z3263 127),Z7336,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z708,(R Z4582 u100 100),Z708,Z708⟩,⟨Z1645,Z5500,Z1645,Z1645⟩,⟨(R u113 Z2540 113),Z6819,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3536,Z7769,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1064,(R Z4854 u72 72),Z1064,Z1064⟩,⟨Z1989,(R Z5779 u100 100),Z1989,Z1989⟩,⟨(R u113 Z2952 113),(R (R Z7043 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4020 u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u26 Z1292 26),Z5146,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u106 Z2182 106),Z6136,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3164 127),(R (R Z7237 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4364,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1503,Z5405,Z1503,Z1503⟩,⟨(R (R Z2370 u38 38) u42 42),Z6581,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3295 127),Z7569,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4688,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1712,Z5606,Z1712,Z1712⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6843,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1091 24),(R Z4881 u72 72),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2025,Z5831,Z2025,Z2025⟩,⟨(R u106 Z3005 106),(R Z7141 u110 110),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z349 u72 72),Z4140,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1367,Z5187,Z1367,Z1367⟩,⟨Z2214,(R (R Z6195 u18 18) u82 82),Z2214,Z2214⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R (R Z7255 u18 18) u82 82) u118 118),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4476 u100 100),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u26 Z1519 26),Z5440,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2477,(R Z6683 u118 118),Z2477,Z2477⟩,⟨Z3328,(R Z7648 u110 110),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z757 79),(R Z4752 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1809,(R Z5653 u100 100),Z1809,Z1809⟩,⟨(R u49 Z2707 49),Z6893,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3647⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨Z1171,Z5073,Z1171,Z1171⟩,⟨(R Z2052 u38 38),Z5865,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3068,(R (R (R Z7184 u18 18) u82 82) u110 110),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z440 65),Z4266,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1429 84),Z5341,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2263 u42 42),(R (R (R Z6218 u18 18) u82 82) u110 110),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3244 63),(R (R Z7273 u18 18) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4538,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1551 u90 90),Z5462,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2518 49),(R (R Z6752 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3420,(R Z7701 u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4791 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1839 u52 52),(R Z5715 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2806,(R (R (R Z6913 u18 18) u82 82) u110 110),Z2806,Z2806⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3732,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R Z4832 u72 72),Z1023,Z1023⟩,⟨(R u102 Z1954 102),Z5751,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2880 u52 52),Z7017,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3988 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1236 26),(R Z5117 u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2121,Z6050,Z2121,Z2121⟩,⟨(R u116 Z3117 116),(R (R (R Z7223 u18 18) u82 82) u110 110),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u15 Z525 15),Z4328,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1482,(R Z5376 u100 100),Z1482,Z1482⟩,⟨Z2339,Z6532,Z2339,Z2339⟩,⟨(R u63 Z3267 63),Z7365,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z719 u110 110),Z4636,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1655,Z5505,Z1655,Z1655⟩,⟨(R u49 Z2549 49),Z6823,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3550,(R Z7778 u110 110),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1071,(R Z4858 u72 72),Z1071,Z1071⟩,⟨Z2002,(R Z5783 u100 100),Z2002,Z2002⟩,⟨(R u113 Z2958 113),(R (R Z7047 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4032 u72 72),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u26 Z1300 26),(R Z5153 u100 100),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u106 Z2186 106),(R Z6163 u118 118),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3177,(R (R Z7241 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z600 76),(R Z4432 u100 100),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u26 Z1507 26),Z5411,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6600,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3299 127),Z7598,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4698,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1736 u42 42),(R Z5614 u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2635 113),Z6863,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3842,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4891 u72 72),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2030,Z5835,Z2030,Z2030⟩,⟨(R u63 Z3024 63),(R Z7156 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z366,Z4148,Z366,Z366⟩,⟨Z1389,Z5191,Z1389,Z1389⟩,⟨Z2224,(R (R Z6200 u18 18) u82 82),Z2224,Z2224⟩,⟨(R (R Z3228 u110 110) u118 118),(R (R Z7259 u18 18) u82 82),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u76 Z616 76),Z4500,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1530,(R Z5444 u100 100),Z1530,Z1530⟩,⟨Z2498,(R Z6712 u118 118),Z2498,Z2498⟩,⟨Z3372,Z7659,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z762 15),(R Z4760 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1815 u100 100),Z5661,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2743 113),(R Z6899 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3653⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3875,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1179 u88 88),Z5083,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u102 Z2059 102),Z5870,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z3093 u52 52),(R (R Z7191 u18 18) u82 82),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4276 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1439 76),Z5349,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u106 Z2271 106),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u127 Z3250 127),(R (R Z7278 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z671,Z4546,Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5468 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3458,(R Z7714 u110 110),Z3458,Z3458⟩⟩,⟨⟨Z917,(R Z4796 u72 72),Z917,Z917⟩,⟨Z1871,Z5728,Z1871,Z1871⟩,⟨(R u63 Z2823 63),(R Z6942 u110 110),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1048,(R Z4837 u72 72),Z1048,Z1048⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5764 u100 100),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2912,(R Z7027 u110 110),Z2912,Z2912⟩⟩,⟨⟨Z247,(R Z4000 u72 72),Z247,Z247⟩,⟨Z1280,Z5135,Z1280,Z1280⟩,⟨(R u106 Z2165 106),(R Z6087 u110 110),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u63 Z3128 63),(R (R Z7228 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4346,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1494,(R Z5380 u100 100),Z1494,Z1494⟩,⟨(R Z2344 u110 110),Z6547,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3271 63),Z7437,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z723 u110 110),Z4644,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5587,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,Z6828,Z2594,Z2594⟩,⟨Z3575,(R (R Z7792 u110 110) u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3769,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R (R Z4864 u72 72) u100 100),Z1076,Z1076⟩,⟨Z2007,(R Z5787 u100 100),Z2007,Z2007⟩,⟨(R u26 Z2978 26),(R (R Z7052 u18 18) u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4040 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,Z5168,Z1341,Z1341⟩,⟨Z2191,(R (R Z6176 u18 18) u82 82),Z2191,Z2191⟩,⟨Z3195,(R (R (R Z7246 u18 18) u82 82) u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z604 76),Z4456,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u26 Z1511 26),Z5415,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6623 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,Z7613,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z748 79),Z4714,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,Z5639,Z1765,Z1765⟩,⟨(R u116 (R u84 Z2682 84) 116),Z6868,(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R Z4896 u72 72),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2038,Z5856,Z2038,Z2038⟩,⟨(R u127 Z3049 127),(R (R Z7176 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u24 Z373 24),Z4174,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1394,Z5316,Z1394,Z1394⟩,⟨Z2238,(R (R Z6206 u18 18) u82 82),Z2238,Z2238⟩,⟨(R u63 Z3234 63),(R (R Z7264 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4514 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1540,Z5452,Z1540,Z1540⟩,⟨(R Z2503 u110 110),Z6724,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3378,Z7666,Z3378,Z3378⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4765 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1822,(R Z5670 u100 100),Z1822,Z1822⟩,⟨Z2762,(R (R Z6905 u18 18) u82 82),Z2762,Z2762⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3881,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u24 Z1185 24),Z5087,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2083,(R (R Z5962 u18 18) u82 82),Z2083,Z2083⟩,⟨(R Z3097 u52 52),(R (R Z7195 u18 18) u82 82),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z459,Z4298,Z459,Z459⟩,⟨Z1464,(R Z5353 u100 100),Z1464,Z1464⟩,⟨(R u76 Z2278 76),(R (R Z6232 u18 18) u82 82),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3254 127),(R (R (R Z7283 u18 18) u82 82) u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z691,(R Z4558 u100 100),Z691,Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5472 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),(R (R (R Z6760 u18 18) u82 82) u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,Z7733,Z3467,Z3467⟩⟩,⟨⟨(R u84 Z949 84),(R Z4801 u72 72),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z1894 u38 38),Z5739,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2840 127),Z6974,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3747,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1057,(R Z4847 u72 72),Z1057,Z1057⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R Z5774 u100 100),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u113 Z2940 113),(R (R Z7038 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4008 u72 72),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1286 u90 90),Z5142,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u106 Z2172 106),(R (R Z6104 u18 18) u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3153 127),(R (R Z7232 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4356,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,Z5394,Z1499,Z1499⟩,⟨Z2352,(R Z6563 u118 118),Z2352,Z2352⟩,⟨(R u127 Z3291 127),(R Z7457 u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4680,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5602,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6835 u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3591,(R Z7825 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3811,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1084,(R Z4877 u72 72),Z1084,Z1084⟩,⟨Z2015,Z5825,Z2015,Z2015⟩,⟨(R u106 Z2994 106),Z7123,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4048 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1362,Z5182,Z1362,Z1362⟩,⟨Z2204,(R (R Z6188 u18 18) u82 82),Z2204,Z2204⟩,⟨Z3201,(R (R Z7250 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u76 Z608 76),Z4464,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1515,Z5432,Z1515,Z1515⟩,⟨Z2465,(R Z6647 u118 118),Z2465,Z2465⟩,⟨Z3323,(R Z7639 u110 110),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z752 79),Z4724,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1788,Z5647,Z1788,Z1788⟩,⟨(R u116 (R u84 Z2691 84) 116),(R Z6883 u118 118),(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1136 24),(R Z4900 u72 72),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2048,Z5860,Z2048,Z2048⟩,⟨(R u127 Z3057 127),(R (R Z7180 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4186,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1407 26),Z5323,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2247,(R (R Z6212 u18 18) u82 82),Z2247,Z2247⟩,⟨(R u63 Z3239 63),(R (R (R Z7268 u18 18) u82 82) u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4530,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1547 u90 90),Z5458,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2510 49),Z6740,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3397,(R Z7684 u110 110),Z3397,Z3397⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4786 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1829,(R Z5711 u100 100),Z1829,Z1829⟩,⟨(R Z2776 u38 38),(R (R Z6909 u18 18) u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3886,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1192 24),Z5094,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2107 u42 42),Z5999,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u116 Z3106 116),(R (R Z7215 u18 18) u82 82),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u76 Z486 76),Z4306,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1468,Z5365,Z1468,Z1468⟩,⟨(R u76 Z2287 76),Z6275,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3258 127),(R (R (R Z7289 u18 18) u82 82) u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z695,(R Z4574 u100 100),Z695,Z695⟩,⟨(R u24 Z1623 24),Z5495,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2535 113),Z6786,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3505,Z7747,Z3505,Z3505⟩⟩,⟨⟨(R u84 Z953 84),(R Z4807 u72 72),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u102 Z1900 102),Z5743,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2849 127),(R Z6978 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3725,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4812 u72 72),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1913,Z5748,Z1913,Z1913⟩,⟨(R u24 Z2863 24),(R Z6988 u110 110),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3978 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R Z1204 u20 20) 24),Z5100,(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨(R u106 Z2115 106),(R (R Z6034 u18 18) u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u116 Z3114 116),(R (R Z7220 u18 18) u82 82),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4322,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1479,Z5371,Z1479,Z1479⟩,⟨Z2313,(R Z6518 u110 110),Z2313,Z2313⟩,⟨Z3264,Z7346,Z3264,Z3264⟩⟩,⟨⟨Z711,(R Z4584 u100 100),Z711,Z711⟩,⟨Z1648,Z5502,Z1648,Z1648⟩,⟨Z2541,Z6820,Z2541,Z2541⟩,⟨Z3538,Z7771,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1065,(R Z4855 u72 72),Z1065,Z1065⟩,⟨Z1990,(R Z5780 u100 100),Z1990,Z1990⟩,⟨(R u113 Z2953 113),(R (R Z7044 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4026 u72 72),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u26 Z1294 26),Z5147,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R u106 Z2183 106) u110 110),Z6143,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u127 Z3165 127),(R (R Z7238 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4366,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1504,Z5406,Z1504,Z1504⟩,⟨(R (R Z2373 u38 38) u42 42),Z6583,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3296 127),Z7571,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4692,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5607,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2632 113),Z6849,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3614⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3823,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u24 Z1092 24),(R Z4882 u72 72),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2027,Z5832,Z2027,Z2027⟩,⟨(R u106 Z3008 106),Z7145,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z354,Z4142,Z354,Z354⟩,⟨Z1371,Z5188,Z1371,Z1371⟩,⟨Z2217,(R (R Z6196 u18 18) u82 82),Z2217,Z2217⟩,⟨(R Z3225 u118 118),(R (R Z7256 u18 18) u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u76 Z613 76),Z4492,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1520,Z5441,Z1520,Z1520⟩,⟨Z2478,(R (R Z6695 u110 110) u118 118),Z2478,Z2478⟩,⟨Z3352,Z7652,Z3352,Z3352⟩⟩,⟨⟨Z758,(R Z4753 u72 72),Z758,Z758⟩,⟨(R Z1812 u100 100),Z5657,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2719 49),Z6894,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3649⟩⟩,⟨⟨⟨Z148,Z3868,Z148,Z148⟩,⟨Z1174,Z5075,Z1174,Z1174⟩,⟨(R Z2053 u38 38),Z5867,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3071,(R (R (R Z7186 u18 18) u82 82) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z441 65),Z4270,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1430 76),(R Z5342 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R (R Z6219 u18 18) u82 82) u110 110),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u63 Z3247 63),(R (R (R Z7274 u18 18) u82 82) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4540,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1552 u90 90),Z5463,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2524 49),(R (R Z6753 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,Z7707,Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4793 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1841 u52 52),(R Z5716 u100 100),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u63 Z2814 63),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,(R Z4834 u72 72),Z1025,Z1025⟩,⟨(R u102 Z1957 102),Z5752,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u116 Z2891 116),(R Z7018 u110 110),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3990 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1273,Z5123,Z1273,Z1273⟩,⟨Z2125,Z6058,Z2125,Z2125⟩,⟨Z3120,(R (R (R Z7225 u18 18) u82 82) u118 118),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z529 15),(R Z4330 u100 100),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1490,(R Z5377 u100 100),Z1490,Z1490⟩,⟨Z2341,Z6535,Z2341,Z2341⟩,⟨(R u63 Z3268 63),Z7377,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z720 u110 110),Z4638,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1656 u88 88),Z5506,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6824,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3551,Z7781,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,(R (R Z4860 u72 72) u100 100),Z1072,Z1072⟩,⟨Z2003,(R Z5784 u100 100),Z2003,Z2003⟩,⟨Z2961,(R (R Z7048 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u102 Z293 102),(R Z4034 u72 72),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u26 Z1301 26),(R Z5154 u100 100),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z6170 u18 18) u82 82),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3182,(R (R Z7242 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u76 Z601 76),Z4440,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1508,Z5412,Z1508,Z1508⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6603,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3300 127),(R Z7601 u110 110),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4708,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5615 u100 100),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2636 113),Z6864,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3843,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z4892 u72 72),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2035,Z5853,Z2035,Z2035⟩,⟨(R u63 Z3025 63),(R Z7163 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4152 u100 100),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1390,Z5192,Z1390,Z1390⟩,⟨Z2229,(R (R Z6202 u18 18) u82 82),Z2229,Z2229⟩,⟨(R (R Z3229 u110 110) u118 118),(R (R Z7260 u18 18) u82 82),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u76 Z617 76),Z4502,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1534,Z5448,Z1534,Z1534⟩,⟨Z2499,(R (R Z6714 u18 18) u82 82),Z2499,Z2499⟩,⟨Z3373,Z7661,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z766 15),(R Z4762 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1817,Z5662,Z1817,Z1817⟩,⟨(R u113 Z2744 113),(R (R Z6901 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3654⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3878,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1180 u88 88),Z5084,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2064,Z5871,Z2064,Z2064⟩,⟨Z3094,(R (R Z7192 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z450 65),Z4282,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5350,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u106 (R u76 Z2272 76) 106),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨(R u127 Z3251 127),(R (R (R Z7279 u18 18) u82 82) u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z688,Z4548,Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5469 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),(R (R Z6757 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3460,Z7717,Z3460,Z3460⟩⟩,⟨⟨(R Z940 u20 20),(R Z4797 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1886,Z5729,Z1886,Z1886⟩,⟨(R u63 Z2826 63),Z6959,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3742,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1051,(R Z4838 u72 72),Z1051,Z1051⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z5765 u100 100),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u49 Z2920 49),(R (R Z7032 u110 110) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z258,(R Z4002 u72 72),Z258,Z258⟩,⟨(R Z1282 u90 90),Z5137,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2166 106),(R Z6095 u118 118),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u63 Z3140 63),(R (R Z7229 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4348,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1495,(R Z5381 u100 100),Z1495,Z1495⟩,⟨(R Z2345 u110 110),Z6551,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3272 63),Z7443,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4648,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5588 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2607 49),Z6830,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3578,(R Z7793 u110 110),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3771,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1078 24),(R (R Z4865 u72 72) u100 100),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2009,(R Z5788 u100 100),Z2009,Z2009⟩,⟨(R u26 Z2983 26),Z7107,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4042 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1343,Z5169,Z1343,Z1343⟩,⟨Z2192,(R (R Z6182 u18 18) u82 82),Z2192,Z2192⟩,⟨Z3196,(R (R Z7247 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u76 Z605 76),Z4458,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u26 Z1512 26),Z5416,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6631,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3319,(R Z7616 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z749 79),Z4716,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1770,Z5640,Z1770,Z1770⟩,⟨(R u116 Z2684 116),(R Z6874 u110 110),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1129,(R Z4897 u72 72),Z1129,Z1129⟩,⟨Z2039,Z5857,Z2039,Z2039⟩,⟨(R u127 Z3050 127),(R (R Z7177 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z375,Z4176,Z375,Z375⟩,⟨(R u26 Z1395 26),(R Z5317 u100 100),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2240,(R (R Z6207 u18 18) u82 82),Z2240,Z2240⟩,⟨(R u63 Z3235 63),(R (R Z7265 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4516 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1541,Z5453,Z1541,Z1541⟩,⟨(R Z2504 u110 110),Z6726,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3380,Z7667,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z787 79),(R Z4766 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1823,(R Z5671 u100 100),Z1823,Z1823⟩,⟨Z2768,(R (R Z6906 u18 18) u82 82),Z2768,Z2768⟩,Z3663⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3882,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u24 Z1186 24),Z5089,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2095,(R (R Z5963 u18 18) u82 82),Z2095,Z2095⟩,⟨(R u116 Z3099 116),(R (R Z7197 u18 18) u82 82),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u26 Z465 26),Z4300,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1465,Z5360,Z1465,Z1465⟩,⟨(R u106 Z2280 106),Z6255,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u127 Z3255 127),(R (R (R Z7285 u18 18) u82 82) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z692,(R Z4560 u100 100),Z692,Z692⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5484,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3498,Z7734,Z3498,Z3498⟩⟩,⟨⟨(R u84 Z950 84),(R Z4802 u72 72),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1896 u38 38),Z5740,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2841 127),Z6975,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3749,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1058,(R (R Z4849 u72 72) u100 100),Z1058,Z1058⟩,⟨Z1977,(R Z5775 u100 100),Z1977,Z1977⟩,⟨(R u113 Z2943 113),(R (R Z7040 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4010 u72 72) u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1287,Z5143,Z1287,Z1287⟩,⟨(R u106 Z2176 106),Z6107,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u127 Z3154 127),(R (R Z7233 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4358,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,Z5395,Z1500,Z1500⟩,⟨Z2358,(R Z6564 u118 118),Z2358,Z2358⟩,⟨(R u127 Z3292 127),Z7469,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4682,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5603,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6838,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3593,Z7826,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1085,(R Z4878 u72 72),Z1085,Z1085⟩,⟨Z2016,Z5827,Z2016,Z2016⟩,⟨(R u106 Z2997 106),(R Z7126 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z343 79),Z4126,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1363,Z5183,Z1363,Z1363⟩,⟨Z2205,(R (R Z6190 u18 18) u82 82),Z2205,Z2205⟩,⟨Z3203,(R (R Z7251 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u76 Z609 76),Z4468,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1516,(R Z5433 u100 100),Z1516,Z1516⟩,⟨Z2469,(R Z6659 u110 110),Z2469,Z2469⟩,⟨Z3324,(R Z7641 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z753 79),Z4726,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1789,Z5648,Z1789,Z1789⟩,⟨(R u116 (R Z2694 u100 100) 116),(R (R Z6884 u18 18) u82 82),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3862,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1155,(R Z4901 u72 72),Z1155,Z1155⟩,⟨Z2049,Z5862,Z2049,Z2049⟩,⟨(R u127 Z3061 127),(R (R Z7181 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4188,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u84 Z1425 84),Z5324,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2248,(R (R Z6214 u18 18) u82 82),Z2248,Z2248⟩,⟨(R u63 Z3240 63),(R (R (R Z7270 u18 18) u82 82) u118 118),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4532,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1548 u90 90),Z5459,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2511 49),Z6741,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3412,(R Z7687 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z794 79),(R Z4787 u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1831,(R Z5712 u100 100),Z1831,Z1831⟩,⟨(R Z2777 u38 38),(R (R Z6910 u18 18) u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3895 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1196 24),Z5096,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R Z2108 u42 42),Z6007,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u116 Z3108 116),(R (R Z7216 u18 18) u82 82),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4308,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1469,Z5367,Z1469,Z1469⟩,⟨Z2295,(R Z6287 u118 118),Z2295,Z2295⟩,⟨(R u127 Z3259 127),(R (R (R Z7292 u18 18) u82 82) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z697,(R Z4576 u100 100),Z697,Z697⟩,⟨(R u24 Z1624 24),Z5496,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2536 113),(R Z6789 u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3506,Z7749,Z3506,Z3506⟩⟩,⟨⟨Z960,(R Z4808 u72 72),Z960,Z960⟩,⟨(R u102 Z1901 102),Z5744,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2850 127),(R Z6980 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35724 ok35724)
