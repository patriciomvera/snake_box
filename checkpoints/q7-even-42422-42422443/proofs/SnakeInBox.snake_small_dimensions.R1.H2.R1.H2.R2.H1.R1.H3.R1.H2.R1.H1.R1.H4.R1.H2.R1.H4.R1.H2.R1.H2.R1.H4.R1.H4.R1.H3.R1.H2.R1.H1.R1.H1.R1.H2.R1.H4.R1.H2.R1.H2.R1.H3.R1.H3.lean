import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s37150 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293523) (lf 91266444820518) (lf 57349)) (node (lf 56628540137479) (lf 1080956277062172696) (lf 56628540137479) (lf 56628540137479)) (node (lf 131405666967695) (lf 9150666024534118629430) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443662547) (lf 122610311331932) (lf 16443662547) (lf 16443662547))) (node (node (lf 756683911430455428) (lf 878307490117713936) (lf 134148204101674) (lf 756683911430455428)) (node (lf 11216124826914795094032) (lf 756690502795198492) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 64327672045589) (lf 1004384089891045384) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615723) (lf 7674647250169005228040) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013723795) (lf 927847081589604387) (lf 7453376416366379712562) (lf 12013723795)) (node (lf 94300641405253634983526424) (lf 9150368779262130241576) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6241869853) (lf 122605479460884) (lf 6241869853) (lf 6241869853)) (node (lf 17249018097) (lf 107756703318028) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143888187405) (lf 819734300642934800) (lf 9002920942854914785348) (lf 18143888187405)) (node (lf 12027736546106338197510) (lf 9298023799943902789678) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781959) (lf 1004423675128807474) (lf 16577781959) (lf 16577781959)) (node (lf 3309867) (lf 801722100888240148) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3539297) (lf 882796793409601574) (lf 1204363)) (node (lf 1384489) (lf 105557411659800) (lf 1384489) (lf 1384489)) (node (lf 663569) (lf 7822347334334842257472) (lf 663569) (lf 663569)) (node (lf 112434528969722038816768052) (lf 936823494652559368) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1140973575) (lf 113262784528408) (lf 101162049536048) (lf 1140973575)) (node (lf 31339638579221) (lf 9297942725255005323292) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002017000365523092) (lf 990896930509520904) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852675792889672658419804) (lf 8117450172732132589576) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 83418980732527781374738436) (lf 1135024766928781398) (lf 8117513246216660074546) (lf 83418980732527781374738436)) (node (lf 11585104751532957909018) (lf 7822257249148155150376) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 121510666338460) (lf 1004413778718703654) (lf 121510666338460) (lf 121510666338460)) (node (lf 3178761) (lf 909828284765110284) (lf 3178761) (lf 3178761))) (node (node (lf 270363) (lf 7896044212248988041232) (lf 8117504250012521594950) (lf 270363)) (node (lf 13960265864) (lf 837769590141796404) (lf 13960265864) (lf 13960265864)) (node (lf 16846250187) (lf 105015709368376) (lf 16846250187) (lf 16846250187)) (node (lf 3359031) (lf 801722104512135188) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 91266713714726) (lf 1006706695)) (node (lf 12416524425) (lf 954865381221548056) (lf 12416524425) (lf 12416524425)) (node (lf 118211795902611) (lf 9298140903429819285568) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 747672308155727880) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 1116999920441557020) (lf 1098987168514752560) (lf 1187857)) (node (lf 135802102669491) (lf 9150422815860589019164) (lf 135802102669491) (lf 135802102669491)) (node (lf 712729) (lf 14965669900) (lf 712729) (lf 712729)) (node (lf 1007727) (lf 74774039298056) (lf 1007727) (lf 1007727))) (node (node (lf 5838675991) (lf 6198808649475800924176) (lf 7674737348549831868472) (lf 5838675991)) (node (lf 532543) (lf 8855401018067335692328) (lf 532543) (lf 532543)) (node (lf 942187) (lf 122607894986794) (lf 942187) (lf 942187)) (node (lf 3522833) (lf 108858631045132) (lf 3522833) (lf 3522833))) (node (node (lf 1826971) (lf 9150539902853831098384) (lf 1098989367538319434) (lf 1826971)) (node (lf 5436432397) (lf 963875879145439284) (lf 5436432397) (lf 5436432397)) (node (lf 16175194343) (lf 1004413780866187334) (lf 16175194343) (lf 16175194343)) (node (lf 3375425) (lf 7453376399873705295892) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 101162049536042) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 1135020364117164056) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433491) (lf 9150666041026793046100) (lf 7852433491) (lf 7852433491)) (node (lf 2039929) (lf 74774038790152) (lf 2039929) (lf 2039929))) (node (node (lf 936836693155233928) (lf 116561319460916) (lf 1098999263142838320) (lf 936836693155233928)) (node (lf 35737953558569) (lf 9298113862040845713436) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139083) (lf 134155384815628) (lf 138003542139083) (lf 138003542139083)) (node (lf 1958079) (lf 882796790993436684) (lf 1958079) (lf 1958079))) (node (node (lf 3825410057) (lf 7084306408210998558736) (lf 945857084065988664) (lf 3825410057)) (node (lf 565315) (lf 7822239238048180518958) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 115461539381296) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 120953259130892) (lf 3359007) (lf 3359007))) (node (node (lf 270353) (lf 927827290380009496) (lf 1098999263142969436) (lf 270353)) (node (lf 7315628045) (lf 1117012562409111604) (lf 7315628045) (lf 7315628045)) (node (lf 111225344864161882050265136) (lf 1099000918181838922) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3342663) (lf 990873289130475540) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155655) (lf 3293529) (lf 7231925408891845099558) (lf 155655)) (node (lf 100617059377319) (lf 819750793317302296) (lf 100617059377319) (lf 100617059377319)) (node (lf 8191291231262545068174) (lf 7896071256936496496698) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315731) (lf 134153237332072) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033271307) (lf 107212852920344) (lf 909824986230177840) (lf 5033271307)) (node (lf 30240126951443) (lf 7822176177757792567324) (lf 30240126951443) (lf 30240126951443)) (node (lf 121510330785941) (lf 122604673695752) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599027) (lf 9002812823478508863496) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161436819) (lf 963877535526600768) (lf 891810589734125618) (lf 14161436819)) (node (lf 136901614297257) (lf 864783491727261736) (lf 136901614297257) (lf 136901614297257)) (node (lf 6241820701) (lf 105014500868134) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 115454224236556) (lf 3162371) (lf 3162371))) (node (node (lf 10478164982626875818004) (lf 1080943082922737680) (lf 8117513256112264724548) (lf 10478164982626875818004)) (node (lf 13893165191) (lf 8043735274921919152174) (lf 13893165191) (lf 13893165191)) (node (lf 66527500754985) (lf 1099000916571226162) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506479) (lf 909808493555744788) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 891803992664358950) (lf 1409359877)) (node (lf 31338833174537) (lf 131948911951896) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027448465) (lf 9298086860234290741312) (lf 14027448465) (lf 14027448465)) (node (lf 136905641320661) (lf 74774038544392) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5301723143) (lf 117653515821080) (lf 936856480001851440) (lf 5301723143)) (node (lf 1387139475112869908) (lf 963856087936040988) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 5839151127) (lf 74774038962184) (lf 5839151127) (lf 5839151127)) (node (lf 139105067245789) (lf 891787499989942280) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 117108525670547) (lf 783705503086870544) (lf 990889781804892210) (lf 117108525670547)) (node (lf 1126004372998078618) (lf 7822284270745919422504) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827035) (lf 990896932522786854) (lf 1827035) (lf 1827035)) (node (lf 3293449) (lf 101162049536012) (lf 3293449) (lf 3293449))) (node (node (lf 221199) (lf 7822284257551779889168) (lf 990900776652734534) (lf 221199)) (node (lf 58829979639883) (lf 963870381587218484) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930661) (lf 891820491177246788) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522871) (lf 7674674278363839266836) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617368583) (lf 3506545) (lf 101158828245034) (lf 2617368583)) (node (lf 10994520702000933650442) (lf 1116994970222805016) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 133605361377491) (lf 7896161339924160348238) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986798647) (lf 7748380183268449107976) (lf 7986798647) (lf 7986798647))) (node (node (lf 44531361882121) (lf 95661001654307) (lf 111057922768944) (lf 44531361882121)) (node (lf 135801968418983) (lf 8043645193033766928412) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120868889) (lf 107764957872140) (lf 8120868889) (lf 8120868889)) (node (lf 2105591) (lf 81367081844748) (lf 2105591) (lf 2105591))) (node (node (lf 12282159251) (lf 6862891436130552741904) (lf 9002902921859335503928) (lf 12282159251)) (node (lf 1581247) (lf 9150666016837537234984) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 12818645034) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 990902974870536204) (lf 3277077) (lf 3277077))) (node (node (lf 1564815) (lf 8855419019271705673744) (lf 990906274479308880) (lf 1564815)) (node (lf 7315628107) (lf 1135012667535654964) (lf 7315628107) (lf 7315628107)) (node (lf 16040943791) (lf 108864469794886) (lf 16040943791) (lf 16040943791)) (node (lf 3506497) (lf 9002902902068126203924) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9739988966106397196292) (lf 3539325) (lf 107759387836458) (lf 9739988966106397196292)) (node (lf 1071961176664227982) (lf 1117009263874179096) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995624981) (lf 9150666042126304673878) (lf 51132995624981) (lf 51132995624981)) (node (lf 8658034793) (lf 882780298319101960) (lf 8658034793) (lf 8658034793))) (node (node (lf 114359947894920) (lf 878304194132918326) (lf 7231952437086679138354) (lf 114359947894920)) (node (lf 66524279136297) (lf 9298122869240100470812) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675210) (lf 860285395295158292) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067569) (lf 91266444738572) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107144219) (lf 9150341744470226436112) (lf 9003002001051137835064) (lf 6107144219)) (node (lf 1614019) (lf 9297978763947629002798) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 12818645040) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 134148204101644) (lf 3522847) (lf 3522847))) (node (node (lf 12953329809) (lf 1080949679992307736) (lf 12953329809) (lf 12953329809)) (node (lf 12249124504285802430476) (lf 7822257256844736544822) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 140753663541456) (lf 114362027933776) (lf 140753663541456) (lf 140753663541456)) (node (lf 3440973) (lf 1098959680724369428) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 7231952430489609371686) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 954858784151683096) (lf 127005875314855) (lf 127005875314855)) (node (lf 1712209) (lf 9150512904345811009594) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 666607512983797768) (lf 2007157) (lf 2007157))) (node (node (lf 111061010333835) (lf 13086654488) (lf 97863514603568) (lf 111061010333835)) (node (lf 133603213631667) (lf 9297915703657241051164) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206597) (lf 1004403881100640264) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846315707) (lf 7748461248061741924360) (lf 16846315707) (lf 16846315707))) (node (node (lf 29139004465171) (lf 1135014321366990912) (lf 7748542335944778924082) (lf 29139004465171)) (node (lf 136352328261814) (lf 1116985074618105896) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241820701) (lf 860285396503117862) (lf 6241820701) (lf 6241820701)) (node (lf 3260675) (lf 134148203610124) (lf 3260675) (lf 3260675))) (node (node (lf 10537361557) (lf 7822239221555506102288) (lf 990899677141106756) (lf 10537361557)) (node (lf 127008023109831) (lf 8855401021365870575662) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960349040680) (lf 909832140437930040) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326257) (lf 81370840170516) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630683653) (lf 3228009) (lf 8117504232420335550502) (lf 4630683653)) (node (lf 57728186064937) (lf 864791188308672536) (lf 57728186064937) (lf 57728186064937)) (node (lf 1728595) (lf 9150539929242110165056) (lf 1728595) (lf 1728595)) (node (lf 136905641205973) (lf 7231790284410349322248) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11745239183) (lf 136352529055768) (lf 107759387836464) (lf 11745239183)) (node (lf 1499191) (lf 1134992876326256668) (lf 1499191) (lf 1499191)) (node (lf 999917328870719638) (lf 1099000913752653832) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249050869) (lf 8117504215927661133832) (lf 17249050869) (lf 17249050869))) (node (node (lf 116558702747794) (lf 864770297587499024) (lf 7305793459875714990136) (lf 116558702747794)) (node (lf 2072763) (lf 9298023796645367906344) (lf 2072763) (lf 2072763)) (node (lf 1056861) (lf 91266713378854) (lf 1056861) (lf 1056861)) (node (lf 3244301) (lf 909834881834975244) (lf 3244301) (lf 3244301))) (node (node (lf 1319067) (lf 9150449830861283524624) (lf 8117504252211544850506) (lf 1319067)) (node (lf 129207314768011) (lf 864793387331960884) (lf 129207314768011) (lf 129207314768011)) (node (lf 13429788193594314408036) (lf 1004418178778546244) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326265) (lf 828743702544842772) (lf 3326265) (lf 3326265)))) (node (node (node (lf 10134560903) (lf 3277173) (lf 7248150570) (lf 10134560903)) (node (lf 1433647) (lf 981890277923356696) (lf 1433647) (lf 1433647)) (node (lf 8929206034056162730178) (lf 9150548944137946316878) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130775) (lf 74770012258312) (lf 16712130775) (lf 16712130775))) (node (node (lf 82209907356971112272592904) (lf 100059182432291) (lf 114356457701424) (lf 82209907356971112272592904)) (node (lf 9076653869361651925142) (lf 7822347314543632957468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 122609103093772) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 936830091722391564) (lf 2056439) (lf 2056439))) (node (node (lf 14429905047) (lf 7895909104260166680592) (lf 909828287046959160) (lf 14429905047)) (node (lf 1581121) (lf 837765192095268910) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 122607492284464) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 945870276460675084) (lf 3424537) (lf 3424537))) (node (node (lf 2214830105) (lf 9298239956233342550032) (lf 1098992666073202768) (lf 2214830105)) (node (lf 7315529797) (lf 981901273039798324) (lf 7315529797) (lf 7315529797)) (node (lf 8855513644349823500462) (lf 1099000917913403462) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3195205) (lf 9002920916466635718676) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740061028098951421956) (lf 3539327) (lf 990906273405468714) (lf 9740061028098951421956)) (node (lf 35737416622097) (lf 1117010363385823256) (lf 35737416622097) (lf 35737416622097)) (node (lf 6241820741) (lf 9298239996915272777818) (lf 6241820741) (lf 6241820741)) (node (lf 141303956283577) (lf 945830694041813000) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3422724115) (lf 963877534855512118) (lf 828760195219259442) (lf 3422724115)) (node (lf 66524816023605) (lf 9298239962830412316700) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956382669815962) (lf 1004411578487455764) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056889) (lf 107756703268876) (lf 1056889) (lf 1056889))) (node (node (lf 14698127515) (lf 6862972500923845558288) (lf 7453376426261984362564) (lf 14698127515)) (node (lf 1613893) (lf 8855274920576303972398) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 134153237332016) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 747678908983590932) (lf 3309863) (lf 3309863))) (node (node (lf 417827) (lf 92362466721816) (lf 417827) (lf 417827)) (node (lf 12322785372643846045710) (lf 7822284278442500816950) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 140753663541456) (lf 1004423677276291154) (lf 140753663541456) (lf 140753663541456)) (node (lf 3408207) (lf 801731996492890150) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 828753598149492774) (lf 1597573)) (node (lf 1035927981531660455) (lf 1116988373152940056) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7583965263) (lf 9150548933142830039098) (lf 7583965263) (lf 7583965263)) (node (lf 66528305913909) (lf 828737101985054728) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1140957189) (lf 102259078152216) (lf 909828284765110320) (lf 1140957189)) (node (lf 133053390700723) (lf 7084333436405832597532) (lf 133053390700723) (lf 133053390700723)) (node (lf 1098999269653364932) (lf 1004411577682149384) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298289549712696230074) (lf 9002839845076273135624) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 46732801155093) (lf 1135023667417153620) (lf 7748569357542543196210) (lf 46732801155093)) (node (lf 1531963) (lf 8855256902879259574312) (lf 1531963) (lf 1531963)) (node (lf 121510733455517) (lf 882810541465698342) (lf 121510733455517) (lf 121510733455517)) (node (lf 3326211) (lf 97863783038988) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682645) (lf 9150404794865009737744) (lf 1098986069003403332) (lf 121506840682645)) (node (lf 14027382921) (lf 9298140893534214635566) (lf 14027382921) (lf 14027382921)) (node (lf 1925227) (lf 1004418177973239864) (lf 1925227) (lf 1925227)) (node (lf 3375413) (lf 7305712375291212873748) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1220741) (lf 3178861) (lf 945847188192903206) (lf 1220741)) (node (lf 10920940896786378440712) (lf 1116992771199516696) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 102158438002440724053245970) (lf 9150548936441364922432) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863572) (lf 8117233999950018412552) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 11745222791) (lf 878307490923020316) (lf 945864778902454320) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 9150404801462079504412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 712789) (lf 122606686879756) (lf 712789) (lf 712789)) (node (lf 1056891) (lf 945830695518486536) (lf 1056891) (lf 1056891))) (node (node (lf 1237015) (lf 981863889643962384) (lf 8117450199120411656248) (lf 1237015)) (node (lf 16980123805) (lf 7896161319033439420456) (lf 16980123805) (lf 16980123805)) (node (lf 876647) (lf 1099000915765919782) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 107759119400972) (lf 3375377) (lf 3375377))) (node (node (lf 1826977) (lf 9150512881256066826256) (lf 945866979670638666) (lf 1826977)) (node (lf 1053962173196812426) (lf 1116994970222805044) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584210991) (lf 107764958199876) (lf 7584210991) (lf 7584210991)) (node (lf 3473723) (lf 8117450179329202356244) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 891810587452260394) (lf 13355835527)) (node (lf 25841409253391) (lf 954876376337989656) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056095482002) (lf 8855401042256591503444) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 936823494652805128) (lf 16577781975) (lf 16577781975))) (node (node (lf 82209907429036952849055752) (lf 105557613084724) (lf 115455969345584) (lf 82209907429036952849055752)) (node (lf 35737953558581) (lf 7896161312436369653788) (lf 35737953558581) (lf 35737953558581)) (node (lf 12765696388745191309338) (lf 14966128652) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2023663) (lf 1098959680723648524) (lf 2023663) (lf 2023663))) (node (node (lf 1677910025) (lf 9297861653864642740240) (lf 936849884542795832) (lf 1677910025)) (node (lf 96718788228421268019740704) (lf 1080959575597154350) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990851) (lf 108864469516336) (lf 1990851) (lf 1990851)) (node (lf 3440925) (lf 1098992666072973324) (lf 3440925) (lf 3440925))) (node (node (lf 2214797329) (lf 85765396856856) (lf 115455969525842) (lf 2214797329)) (node (lf 7315529741) (lf 1080981565829988404) (lf 7315529741) (lf 7315529741)) (node (lf 62129722695729) (lf 1004418179181199434) (lf 62129722695729) (lf 62129722695729)) (node (lf 3162439) (lf 8117513229723985657876) (lf 3162439) (lf 3162439)))) (node (node (node (lf 92918464454789) (lf 783705504496336912) (lf 115455969345578) (lf 92918464454789)) (node (lf 62126769446953) (lf 1117024657037197336) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704818709) (lf 122608834625599) (lf 5704818709) (lf 5704818709)) (node (lf 136905708437688) (lf 1098953083654111240) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10134659219) (lf 954870335869190202) (lf 7748515314347014651954) (lf 10134659219)) (node (lf 35737953443865) (lf 7084333443002902364200) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369947) (lf 1004418175557320724) (lf 8389369947) (lf 8389369947)) (node (lf 1056833) (lf 6979665932) (lf 1056833) (lf 1056833))) (node (node (lf 14698111115) (lf 8043564121643404345360) (lf 7748542345840383574084) (lf 14698111115)) (node (lf 1026937276495052932) (lf 7896071250339426730030) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 882803388063408178) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 936830091722571796) (lf 3162411) (lf 3162411))) (node (node (lf 1876101) (lf 927833887449874456) (lf 1876101) (lf 1876101)) (node (lf 131405666967755) (lf 7896161326730020814902) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679219) (lf 1098993770618060882) (lf 7852679219) (lf 7852679219)) (node (lf 3539279) (lf 909818389160394790) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 155653) (lf 3342675) (lf 91266713255974) (lf 155653)) (node (lf 88859811120685952419553314) (lf 1116985074618007576) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 131405532717255) (lf 9298239977124063477814) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 1099000919389798492) (lf 16443662515) (lf 16443662515))) (node (node (lf 1138699) (lf 927848735286345744) (lf 828760191729549360) (lf 1138699)) (node (lf 11216124835161333628944) (lf 6715371533333206204444) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 64327135043605) (lf 860278797419986952) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615707) (lf 7748434226463977652232) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161207443) (lf 927848738507571264) (lf 7674737345251296985138) (lf 14161207443)) (node (lf 94300641436780481776779288) (lf 9297942731852075089960) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 68725718605853) (lf 122605479493652) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018049) (lf 108856349163532) (lf 17249018049) (lf 17249018049))) (node (node (lf 51129237020685) (lf 837748699420852240) (lf 8117504248913009967172) (lf 51129237020685)) (node (lf 12027736550504384708614) (lf 7822347324439237607470) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 105015306682418) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 828743699055116308) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597587) (lf 3162467) (lf 882796793678037030) (lf 1597587)) (node (lf 31339370061863) (lf 113254932578328) (lf 31339370061863) (lf 31339370061863)) (node (lf 7583965201) (lf 8043708263219759530048) (lf 7583965201) (lf 7583965201)) (node (lf 112434676543674628493180980) (lf 945830694041518088) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3154255887) (lf 116553869975576) (lf 101162317971504) (lf 3154255887)) (node (lf 64325255864371) (lf 819740897712701468) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653250196) (lf 1004423672310235144) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 14020102025499227619420) (lf 882780300735184904) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 83418980840614172431630340) (lf 1135043458626453624) (lf 945853785262669874) (lf 83418980840614172431630340)) (node (lf 11585104751532957843482) (lf 8855274917277769089064) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1135028616763703452) (lf 936853736994242598) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3211529) (lf 936849882931986444) (lf 3211529) (lf 3211529))) (node (node (lf 270359) (lf 8855274904083629555728) (lf 936857581124190278) (lf 270359)) (node (lf 13960249480) (lf 864791188308672564) (lf 13960249480) (lf 13960249480)) (node (lf 137454927306954) (lf 122607895412792) (lf 137454927306954) (lf 137454927306954)) (node (lf 3408183) (lf 9002812830075578630164) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1543577607) (lf 3375473) (lf 1098969576328986662) (lf 1543577607)) (node (lf 101166412513416) (lf 963872580610506776) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605361361107) (lf 9150666030031676768320) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147479) (lf 6789149491433807593480) (lf 8121147479) (lf 8121147479))) (node (node (lf 26939175854093) (lf 1135014318951071772) (lf 936859778536783920) (lf 26939175854093)) (node (lf 101717107859607) (lf 7600923335263932383260) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120885273) (lf 122607492284428) (lf 8120885273) (lf 8120885273)) (node (lf 974959) (lf 1098953083654602760) (lf 974959) (lf 974959))) (node (node (lf 3691175955) (lf 6420169578360718196752) (lf 8117459206319666413624) (lf 3691175955)) (node (lf 516155) (lf 9150548923247225389096) (lf 516155) (lf 516155)) (node (lf 942115) (lf 107764957872170) (lf 942115) (lf 942115)) (node (lf 3178773) (lf 108858899480588) (lf 3178773) (lf 3178773))) (node (node (lf 1237135) (lf 9298113855443775946768) (lf 945870277937086544) (lf 1237135)) (node (lf 6241738821) (lf 981890277923356724) (lf 6241738821) (lf 6241738821)) (node (lf 16175194319) (lf 1004418178912763974) (lf 16175194319) (lf 16175194319)) (node (lf 3408193) (lf 8117459186528457113620) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3416479) (lf 101162317971498) (lf 1122313)) (node (lf 104465350049934) (lf 963886874261880856) (lf 104465350049934) (lf 104465350049934)) (node (lf 5704933397) (lf 9298239993616737894484) (lf 5704933397) (lf 5704933397)) (node (lf 8121131113) (lf 1098953083654062088) (lf 8121131113) (lf 8121131113))) (node (node (lf 114358941237384) (lf 117660831105076) (lf 7248609328) (lf 114358941237384)) (node (lf 35737953558553) (lf 8043744272225569259548) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733373595) (lf 860278798225293332) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445859000902036996286) (lf 891803990382395404) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 84626873552489231146975240) (lf 7822176171160722800656) (lf 9002956965054864048184) (lf 84626873552489231146975240)) (node (lf 581699) (lf 8043600166933097791534) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 122609640030256) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 120953527566348) (lf 3408159) (lf 3408159))) (node (node (lf 532513) (lf 954848888546885656) (lf 134148204101736) (lf 532513)) (node (lf 12249124504285802479684) (lf 1117024657037197364) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 111225898279995991998988336) (lf 1004418179583852624) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3162443) (lf 9003001981259928535060) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286727) (lf 3359067) (lf 7305712385186817523750) (lf 286727)) (node (lf 96218610196615) (lf 837765192095219736) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092566125297806) (lf 8043645209526441345082) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 134155384815720) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033517067) (lf 107213658325016) (lf 936846584397054000) (lf 5033517067)) (node (lf 63225878470707) (lf 8043537106642709839900) (lf 63225878470707) (lf 63225878470707)) (node (lf 134704470319301) (lf 860285394489851912) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980599019) (lf 7231952413996934955016) (lf 16980599019) (lf 16980599019))) (node (node (lf 7748434236364146507923) (lf 981891934036115520) (lf 891810590002561074) (lf 7748434236364146507923)) (node (lf 136902151184553) (lf 954855485616848936) (lf 136902151184553) (lf 136902151184553)) (node (lf 1024093) (lf 122606686912550) (lf 1024093) (lf 1024093)) (node (lf 3187075) (lf 120952453464076) (lf 3187075) (lf 3187075))) (node (node (lf 10478164982626875817996) (lf 1116971880478572560) (lf 945863680867319876) (lf 10478164982626875817996)) (node (lf 15503909063) (lf 8855392014166615818286) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642281) (lf 1004410481391730744) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178801) (lf 936830091722620948) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 891803992932794406) (lf 4630585349)) (node (lf 57728185999399) (lf 136347495333912) (lf 57728185999399) (lf 57728185999399)) (node (lf 132505178595473) (lf 7896161332227578953792) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104664576213) (lf 1098953083653816328) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5301985295) (lf 117660831105048) (lf 945863679390810160) (lf 5301985295)) (node (lf 1387172460663054386) (lf 981870486713958428) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 135804116164807) (lf 105012488142856) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599029) (lf 891787500258377736) (lf 16980599029) (lf 16980599029))) (node (node (lf 117108525670533) (lf 79168327057424) (lf 9003001997752602951730) (lf 117108525670533)) (node (lf 1581243) (lf 7896071247040891846696) (lf 1581243) (lf 1581243)) (node (lf 1827031) (lf 1004423674323501094) (lf 1827031) (lf 1827031)) (node (lf 3326217) (lf 101162317971468) (lf 3326217) (lf 3326217))) (node (node (lf 516123) (lf 7896071233846752313360) (lf 108858899759174) (lf 516123)) (node (lf 99740291233317385788735498) (lf 1080963973643681844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194661) (lf 1004411581708681284) (lf 7584194661) (lf 7584194661)) (node (lf 3178809) (lf 7748461254658811691028) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2617434119) (lf 3539313) (lf 108856349163562) (lf 2617434119)) (node (lf 10994736881380318601250) (lf 927847081589604376) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 120410953375891) (lf 8855392031758801862734) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 747672311913824264) (lf 7986667575) (lf 7986667575))) (node (node (lf 44533509398541) (lf 95662008336430) (lf 945870276460675120) (lf 44533509398541)) (node (lf 135801968320663) (lf 8855301932278463594524) (lf 135801968320663) (lf 135801968320663)) (node (lf 991257) (lf 122608700391436) (lf 991257) (lf 991257)) (node (lf 2105583) (lf 828743699054886924) (lf 2105583) (lf 2105583))) (node (node (lf 14429642899) (lf 7084252365015470014480) (lf 7674755362948341383224) (lf 14429642899)) (node (lf 1564859) (lf 9298239969427482083368) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 12818677802) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 111057654333452) (lf 3293461) (lf 3293461))) (node (node (lf 1826959) (lf 9150566924451595370512) (lf 9003002014245277368400) (lf 1826959)) (node (lf 6241738765) (lf 1080977167783411764) (lf 6241738765) (lf 6241738765)) (node (lf 16040911055) (lf 122608834904134) (lf 16040911055) (lf 16040911055)) (node (lf 3522881) (lf 7748542319452104507412) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740061023700435124228) (lf 3359103) (lf 108858631045162) (lf 9740061023700435124228)) (node (lf 35737416622121) (lf 1135023662652096536) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327135158341) (lf 9298239994716249522262) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121032761) (lf 891787497708060680) (lf 8121032761) (lf 8121032761))) (node (node (lf 1204243) (lf 878307492667850806) (lf 7305739413381651562546) (lf 1204243)) (node (lf 66524279136281) (lf 9150566931048665137180) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191345281055680184474) (lf 860288693830090772) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056893) (lf 91266713174028) (lf 1056893) (lf 1056893))) (node (node (lf 6107389979) (lf 9297915697060171284496) (lf 101162318364728) (lf 6107389979)) (node (lf 1630403) (lf 7084387489496965791790) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 14966128688) (lf 16443547845) (lf 16443547845)) (node (lf 3162407) (lf 747678905225494548) (lf 3162407) (lf 3162407))) (node (node (lf 105563922071696) (lf 1116978477548142616) (lf 105563922071696) (lf 105563922071696)) (node (lf 1695823) (lf 8855274924974350483510) (lf 1695823) (lf 1695823)) (node (lf 17181843694) (lf 122609505992784) (lf 17181843694) (lf 17181843694)) (node (lf 3457357) (lf 91262686674982) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 7305739406784581795878) (lf 1106053)) (node (lf 100617059360903) (lf 963865983540641816) (lf 100617059360903) (lf 100617059360903)) (node (lf 663631) (lf 8855392020763685584954) (lf 663631) (lf 663631)) (node (lf 68727597867109) (lf 747672307484426248) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 15944059559947) (lf 100059182293016) (lf 97863783039024) (lf 15944059559947)) (node (lf 133602945163411) (lf 783712100559470620) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510330671253) (lf 882810539452432392) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846250203) (lf 8117396129536604045320) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944596496389) (lf 963886881576763476) (lf 8117477217419641045042) (lf 15944596496389)) (node (lf 136351858475176) (lf 1134999473396023336) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718556701) (lf 1004400584578973734) (lf 68725718556701) (lf 68725718556701)) (node (lf 3285391) (lf 828760191729549324) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230805) (lf 7896026197850478526480) (lf 990899677409542212) (lf 121506572230805)) (node (lf 8486466157489704943750) (lf 9150548926545760272430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196222757368004648) (lf 936853738202202168) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162419) (lf 81371108605972) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10000343173) (lf 3260777) (lf 936839988938145830) (lf 10000343173)) (node (lf 57727649128457) (lf 954863182198259736) (lf 57727649128457) (lf 57727649128457)) (node (lf 63228026216531) (lf 9298113881832055013440) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104664461525) (lf 7305577260705321746440) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13892722831) (lf 138551552344088) (lf 1098986069003108400) (lf 13892722831)) (node (lf 31339772796967) (lf 7084369465202851627036) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951382) (lf 105013292728332) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249050845) (lf 936823496263729160) (lf 17249050845) (lf 17249050845))) (node (node (lf 116558232961156) (lf 927820693310210064) (lf 7453367412465659838520) (lf 116558232961156)) (node (lf 16980074653) (lf 7822347321140702724136) (lf 16980074653) (lf 16980074653)) (node (lf 1585337443753263136) (lf 105014501408806) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3260685) (lf 936856480001851404) (lf 3260685) (lf 3260685))) (node (node (lf 1319063) (lf 9298023783451228373008) (lf 936859780147445834) (lf 1319063)) (node (lf 1053962173398212802) (lf 954865381221548084) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 1004423676336767044) (lf 1957999) (lf 1957999)) (node (lf 3359035) (lf 9002839851673342902292) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 3309941) (lf 134148203610154) (lf 11208302727)) (node (lf 26941189349415) (lf 1080969471201902616) (lf 26941189349415) (lf 26941189349415)) (node (lf 8043744303020015894674) (lf 9150666037728258162766) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130743) (lf 801715503818424328) (lf 16712130743) (lf 16712130743))) (node (node (lf 82209907429028706310520840) (lf 100060054863924) (lf 1098992666072973360) (lf 82209907429028706310520840)) (node (lf 9076653869361651826838) (lf 7896134290838605381660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696388745191374922) (lf 122609640030220) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2056431) (lf 990873288056143884) (lf 2056431) (lf 2056431))) (node (node (lf 963870385950048390) (lf 8043483056850111528976) (lf 9002920936257845018680) (lf 963870385950048390)) (node (lf 11806208975238511067168) (lf 864786790262145070) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1892547) (lf 105015708942384) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 990906273405468684) (lf 3490073) (lf 3490073))) (node (node (lf 2214830097) (lf 9298275985030361579536) (lf 990907373722501202) (lf 2214830097)) (node (lf 5436383245) (lf 1080980466318344244) (lf 5436383245) (lf 5436383245)) (node (lf 1974385) (lf 936859785985917002) (lf 1974385) (lf 1974385)) (node (lf 3260741) (lf 936830093333495828) (lf 3260741) (lf 3260741)))) (node (node (node (lf 92918464454791) (lf 107212047581200) (lf 114356189265962) (lf 92918464454791)) (node (lf 62126769446959) (lf 1135024762163740696) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852499029) (lf 9298276025712291807322) (lf 7852499029) (lf 7852499029)) (node (lf 140754200477940) (lf 990866690986606600) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5570207763) (lf 1116999922186387510) (lf 7305793456577180106802) (lf 5570207763)) (node (lf 31339638497305) (lf 9298275991627431346204) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810525) (lf 1004413777510744084) (lf 1810525) (lf 1810525)) (node (lf 8658034753) (lf 108856349114380) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550627475) (lf 7084333429808762830864) (lf 891820485607211076) (lf 12550627475)) (node (lf 11953940565910645915652) (lf 9150422825756193669166) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449944167) (lf 134155384815664) (lf 7449944167) (lf 7449944167)) (node (lf 3375401) (lf 747678909252026388) (lf 3375401) (lf 3375401))) (node (node (lf 1384581) (lf 819747494782369816) (lf 1384581) (lf 1384581)) (node (lf 12322920481182758551566) (lf 8043645207327418089526) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17181843664) (lf 115461539561554) (lf 17181843664) (lf 17181843664)) (node (lf 3440975) (lf 828753594659766310) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 9002839861568947552294) (lf 1138823)) (node (lf 1035923583082487942) (lf 1135002771930857496) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436465169) (lf 9150566947541339553850) (lf 5436465169) (lf 5436465169)) (node (lf 68727329169461) (lf 882780298318807048) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1946296333) (lf 107214866432024) (lf 936849882931986480) (lf 1946296333)) (node (lf 133053122240658) (lf 7822203199355556839452) (lf 133053122240658) (lf 133053122240658)) (node (lf 990909030104334484) (lf 909832137216704520) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2072701) (lf 7453367386077380771848) (lf 2072701) (lf 2072701))) (node (node (lf 29139004465157) (lf 981902379597906006) (lf 8117504239017405317170) (lf 29139004465157)) (node (lf 32439015923739) (lf 9150404808059149271080) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766813) (lf 1004410480183771174) (lf 139103053766813) (lf 139103053766813)) (node (lf 3350935) (lf 1098976173398310924) (lf 3350935) (lf 3350935))) (node (node (lf 14832378013) (lf 9297978747454954586128) (lf 1098986069003436100) (lf 14832378013)) (node (lf 14027366537) (lf 9150666020136072118318) (lf 14027366537) (lf 14027366537)) (node (lf 7315742763) (lf 990896933730746424) (lf 7315742763) (lf 7315742763)) (node (lf 3391797) (lf 7674647256766074994708) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221666949) (lf 3195245) (lf 945847188461338662) (lf 13221666949)) (node (lf 12416524455) (lf 1135007169977434136) (lf 12416524455) (lf 12416524455)) (node (lf 102158438020455122562727954) (lf 9298122889031309770816) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1117027414004498644) (lf 666607518621007880) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 13892706439) (lf 954870333855924252) (lf 990900775847247920) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 7084387479601361141788) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120885333) (lf 12818137100) (lf 8120885333) (lf 8120885333)) (node (lf 1056887) (lf 9002956938666584981512) (lf 1056887) (lf 1056887))) (node (node (lf 1677910035) (lf 1080943082922508304) (lf 882806689014251576) (lf 1677910035)) (node (lf 2072733) (lf 8855392010868080934952) (lf 2072733) (lf 2072733)) (node (lf 942183) (lf 14965669930) (lf 942183) (lf 942183)) (node (lf 3408145) (lf 107759387836428) (lf 3408145) (lf 3408145))) (node (node (lf 1269911) (lf 7896161305839299887120) (lf 990902975675990090) (lf 1269911)) (node (lf 8634058124478159274122) (lf 1135009369000722484) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960527) (lf 122608700719172) (lf 7449960527) (lf 7449960527)) (node (lf 3506491) (lf 882786897804951572) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 936846584397053994) (lf 11208417415)) (node (lf 91277957943850287122169870) (lf 963883575726948376) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1744981) (lf 9150548947436481200212) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 945830694041763848) (lf 16577781943) (lf 16577781943))) (node (node (lf 114908697059465) (lf 107215269134388) (lf 1098993765584617520) (lf 114908697059465)) (node (lf 31339772813353) (lf 8043735265026314502172) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510733439179) (lf 12818677772) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023647) (lf 91262686642188) (lf 2023647) (lf 2023647))) (node (node (lf 31337759285257) (lf 6420223621556246741008) (lf 936849884811231288) (lf 31337759285257)) (node (lf 12953526433) (lf 1116988373152989230) (lf 12953526433) (lf 12953526433)) (node (lf 1089999768121016514) (lf 122608834625584) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3473693) (lf 990907372917112844) (lf 3473693) (lf 3473693))) (node (node (lf 4362346521) (lf 819740897712504856) (lf 1098993765584797778) (lf 4362346521)) (node (lf 7315628101) (lf 1117010363385823284) (lf 7315628101) (lf 7315628101)) (node (lf 62129722499121) (lf 1004423676739420234) (lf 62129722499121) (lf 62129722499121)) (node (lf 3211591) (lf 945837292588253204) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9731907717) (lf 878297594512916496) (lf 120953259130922) (lf 9731907717)) (node (lf 62125695639569) (lf 1135039055815114776) (lf 62125695639569) (lf 62125695639569)) (node (lf 7852433429) (lf 105012487356424) (lf 7852433429) (lf 7852433429)) (node (lf 140754200477880) (lf 7231925392399170682888) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10403094675) (lf 963877535123947578) (lf 8117450195821876772914) (lf 10403094675)) (node (lf 66524816023593) (lf 7822203205952626606120) (lf 66524816023593) (lf 66524816023593)) (node (lf 6241869853) (lf 990896931314827284) (lf 6241869853) (lf 6241869853)) (node (lf 17249050873) (lf 7248101388) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698373275) (lf 8855220860888101011472) (lf 8117477227315245695044) (lf 14698373275)) (node (lf 1630279) (lf 8043645202929371578414) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 882810542271004722) (lf 6912794663) (lf 6912794663)) (node (lf 3195179) (lf 945837291111530516) (lf 3195179) (lf 3195179))) (node (node (lf 15302197380) (lf 954855485616750616) (lf 15302197380) (lf 15302197380)) (node (lf 114912858300559) (lf 8855392018564662329398) (lf 114912858300559) (lf 114912858300559)) (node (lf 7718199347) (lf 1099000918718709842) (lf 7718199347) (lf 7718199347)) (node (lf 3162451) (lf 936839987327270950) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 286725) (lf 3211609) (lf 1098969576328527910) (lf 286725)) (node (lf 88859811084653856798556166) (lf 1134999473395925016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813078204559) (lf 9298276005921082507318) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 12818677864) (lf 16577880275) (lf 16577880275))) (node (node (lf 1812045835) (lf 1080943082922860560) (lf 882803388063301680) (lf 1812045835)) (node (lf 1466419) (lf 6862945485923151052828) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 1004393985495842824) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615675) (lf 8117369107938839773192) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013756563) (lf 954870336271843392) (lf 7748524321546269409330) (lf 12013756563)) (node (lf 106115288719529) (lf 819747494782468136) (lf 106115288719529) (lf 106115288719529)) (node (lf 761941) (lf 1098983322371915796) (lf 761941) (lf 761941)) (node (lf 17248952513) (lf 111055640854540) (lf 17248952513) (lf 17248952513))) (node (node (lf 10477894764999764770828) (lf 864770297587728400) (lf 936856481612562500) (lf 10477894764999764770828)) (node (lf 14430101703) (lf 9150512897748741242926) (lf 14430101703) (lf 14430101703)) (node (lf 15503777959) (lf 105015306715186) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 882786895388868628) (lf 3359023) (lf 3359023)))) (node (node (node (lf 873778601320824964) (lf 3195235) (lf 9002893904764476096550) (lf 873778601320824964)) (node (lf 26940786663433) (lf 116553870114840) (lf 26940786663433) (lf 26940786663433)) (node (lf 7583965201) (lf 8855365002464456196160) (lf 7583965201) (lf 7583965201)) (node (lf 112434676557187076642734132) (lf 990866690986311688) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5301739535) (lf 116553870237720) (lf 1098979471933243440) (lf 5301739535)) (node (lf 64324987412501) (lf 864776894657495068) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 105012488110088) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227553884) (lf 882780301003620360) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 83418980840616371454885892) (lf 702640708586242064) (lf 9002956961756329164850) (lf 83418980840616371454885892)) (node (lf 12550824091) (lf 9150422822457658785832) (lf 12550824091) (lf 12550824091)) (node (lf 138553297944732) (lf 1004417077253636134) (lf 138553297944732) (lf 138553297944732)) (node (lf 3227913) (lf 945857082320945164) (lf 3227913) (lf 3227913))) (node (node (lf 270351) (lf 9150422809263519252496) (lf 945864780378947654) (lf 270351)) (node (lf 1663051) (lf 927841584031383604) (lf 1663051) (lf 1663051)) (node (lf 68727060930667) (lf 1098983324787834936) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424567) (lf 7231952420594004721684) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617319431) (lf 3457393) (lf 1098969576329019430) (lf 2617319431)) (node (lf 32438747488267) (lf 981886979388424216) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410819158163) (lf 9298239982621621616704) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147447) (lf 7231871349203642138632) (lf 8121147447) (lf 8121147447))) (node (node (lf 26939175854089) (lf 878307491728326696) (lf 945866977925742640) (lf 26939175854089)) (node (lf 135802102669479) (lf 7822284264148849655836) (lf 135802102669479) (lf 135802102669479)) (node (lf 991317) (lf 105015708942348) (lf 991317) (lf 991317)) (node (lf 14093889000144529899582) (lf 747678904554258444) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 3691175943) (lf 702640710196887568) (lf 891813888269008952) (lf 3691175943)) (node (lf 516151) (lf 9298122875837170237480) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 122608700391466) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195157) (lf 936859778536783884) (lf 3195157) (lf 3195157))) (node (node (lf 1564823) (lf 8855401004873196158992) (lf 945870278205522000) (lf 1564823)) (node (lf 7315480645) (lf 1080969471201902644) (lf 7315480645) (lf 7315480645)) (node (lf 16175194287) (lf 990900782491205702) (lf 16175194287) (lf 16175194287)) (node (lf 3440961) (lf 891794097059708948) (lf 3440961) (lf 3440961)))) (node (node (node (lf 22541129293831) (lf 3441021) (lf 936856480001851434) (lf 22541129293831)) (node (lf 130854635823270) (lf 981901273039798296) (lf 130854635823270) (lf 130854635823270)) (node (lf 51132995625029) (lf 9298276022413756923988) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306077753) (lf 801715503818473480) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 114359947894926) (lf 136352529055796) (lf 134148204068912) (lf 114359947894926)) (node (lf 66524816023607) (lf 8855401011470265925660) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407855819) (lf 1004393986301149204) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105473) (lf 936839987327189004) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 7895963147455695224848) (lf 990893080071340088) (lf 1269787)) (node (lf 614467) (lf 8855256906177794457646) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 120959097602096) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 7248609292) (lf 3440927) (lf 3440927))) (node (node (lf 10805813393) (lf 963856087935844376) (lf 10805813393) (lf 10805813393)) (node (lf 12249052440094292082700) (lf 1135039055815114804) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 111225898279995991730552880) (lf 990906280049344592) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3375437) (lf 81371109064724) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 7674647266661679644710) (lf 155659)) (node (lf 127005338443943) (lf 864786790262095896) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092566125265038) (lf 8855301948771138011194) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16309182643) (lf 134153237332076) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624270987) (lf 95660598911000) (lf 945853783786012720) (lf 13624270987)) (node (lf 92487031301390908245950482) (lf 8855193845887406506012) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 117112149942421) (lf 1004400582565707784) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599003) (lf 7305739390291907379208) (lf 16980599003) (lf 16980599003))) (node (node (lf 1220629) (lf 1080971125838446656) (lf 9002902918560800620594) (lf 1220629)) (node (lf 105565532897448) (lf 963862685005807656) (lf 105565532897448) (lf 105565532897448)) (node (lf 761885) (lf 105014500917286) (lf 761885) (lf 761885)) (node (lf 3195139) (lf 6979715084) (lf 3195139) (lf 3195139))) (node (node (lf 10478164980977407000588) (lf 1134986279256490000) (lf 945863681135755332) (lf 10478164980977407000588)) (node (lf 14430036103) (lf 9150539919346505515054) (lf 14430036103) (lf 14430036103)) (node (lf 13282196226605860044900) (lf 891817741928415288) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211569) (lf 945837291111579668) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 9002902911963730853926) (lf 1409392645)) (node (lf 57727112241161) (lf 138546787024920) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948497) (lf 8043735284817523802176) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028069) (lf 6124985639985762959368) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956875) (lf 119859854393368) (lf 990899676335603760) (lf 9731956875)) (node (lf 11363716797751741530132) (lf 1080949679992504348) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 118211661586583) (lf 122604674187272) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599005) (lf 909801898499457032) (lf 16980599005) (lf 16980599005))) (node (node (lf 85771907383428) (lf 819734300642705424) (lf 97863783481394) (lf 85771907383428)) (node (lf 16980123835) (lf 8855301938875533361192) (lf 16980123835) (lf 16980123835)) (node (lf 1827023) (lf 105014501376038) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 1098979471933243404) (lf 3178765) (lf 3178765))) (node (node (lf 188431) (lf 8043645186436697161744) (lf 1098987168515031110) (lf 188431)) (node (lf 129207314800843) (lf 1116992771199516724) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389533805) (lf 1004413780731969604) (lf 8389533805) (lf 8389533805)) (node (lf 3277113) (lf 8117396136133673811988) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4765048839) (lf 3178869) (lf 114354578391082) (lf 4765048839)) (node (lf 10994736874783047434250) (lf 954868679756480536) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605092909203) (lf 9150539936938691559502) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 747672312182259720) (lf 16712130803) (lf 16712130803))) (node (node (lf 44533509398537) (lf 878307492130979886) (lf 990906273405468720) (lf 44533509398537)) (node (lf 7010591510958326464662) (lf 9150449837458353291292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549304248285167640) (lf 108864469516300) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2105567) (lf 882786895388639244) (lf 2105567) (lf 2105567))) (node (node (lf 12282159239) (lf 7600761199080276983824) (lf 8117477220718175928376) (lf 12282159239)) (node (lf 1564855) (lf 9298275998224501112872) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 14966161450) (lf 1876163) (lf 1876163)) (node (lf 3326229) (lf 111057922768908) (lf 3326229) (lf 3326229))) (node (node (lf 8191210140627507527822) (lf 9298140877041540218896) (lf 114356457898064) (lf 8191210140627507527822)) (node (lf 7315480589) (lf 1117005965339246644) (lf 7315480589) (lf 7315480589)) (node (lf 16040911023) (lf 122608834936902) (lf 16040911023) (lf 16040911023)) (node (lf 3547567) (lf 909808495569223700) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061028098481635332) (lf 3383707) (lf 1098987168514752554) (lf 9740061028098481635332)) (node (lf 26941189333009) (lf 981902372551442456) (lf 26941189333009) (lf 26941189333009)) (node (lf 46734814781461) (lf 9298276023513268551766) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950943288) (lf 909801896485978120) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1543675923) (lf 927848737836482614) (lf 7674674294856513683506) (lf 1543675923)) (node (lf 35737953542185) (lf 9298140883638609985564) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956933029675162) (lf 1004410478975811604) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067521) (lf 97859890659340) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361555) (lf 783705503489703952) (lf 1098979471933636664) (lf 10537361555)) (node (lf 1663171) (lf 7822257252446690033710) (lf 1663171) (lf 1663171)) (node (lf 2007269) (lf 12818677808) (lf 2007269) (lf 2007269)) (node (lf 3211559) (lf 7231871355800711905300) (lf 3211559) (lf 3211559))) (node (node (lf 319523) (lf 1134992876326060056) (lf 319523) (lf 319523)) (node (lf 61028197556295) (lf 9150422830154240180278) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175186128) (lf 1099000918584492112) (lf 16175186128) (lf 16175186128)) (node (lf 3539277) (lf 891803990382428198) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 7674674288259443916838) (lf 1138821)) (node (lf 127005875364007) (lf 981880382318559256) (lf 127005875364007) (lf 127005875364007)) (node (lf 7583965263) (lf 9150539925943575281722) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 74769609359368) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1946263563) (lf 100060054863896) (lf 882806686598234160) (lf 1946263563)) (node (lf 133603213598867) (lf 6715398554930970476572) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206549) (lf 1004410478170505224) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846250171) (lf 828737105206640648) (lf 16846250171) (lf 16846250171))) (node (node (lf 29139004497941) (lf 1117009263874179107) (lf 909824988243640370) (lf 29139004497941)) (node (lf 1116998273120780456) (lf 7084369471799921393704) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8389369885) (lf 860288695038050342) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 882803388063301644) (lf 3293443) (lf 3293443))) (node (node (lf 14832345243) (lf 8043600150440423374864) (lf 9003002007648207601732) (lf 14832345243)) (node (lf 14027382981) (lf 9298122879135705120814) (lf 14027382981) (lf 14027382981)) (node (lf 13282196226605860044840) (lf 1004417078461595704) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3277107) (lf 1098959680723877908) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1122437) (lf 3309929) (lf 936839989206581286) (lf 1122437)) (node (lf 57728185999369) (lf 963870381587218456) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020456222141603906) (lf 8043744292016778559552) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9298276040563618513108) (lf 7674512142180183867400) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11745222795) (lf 107212853116956) (lf 909835981346619440) (lf 11745222795)) (node (lf 93694038668630720082395158) (lf 7822239228152575868956) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553853078) (lf 122605478772748) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549853) (lf 936823496532164616) (lf 16980549853) (lf 16980549853))) (node (node (lf 954848892909928580) (lf 954842291477086224) (lf 7674728341350577111096) (lf 954848892909928580)) (node (lf 1581213) (lf 8855364989270316662824) (lf 1581213) (lf 1581213)) (node (lf 843877) (lf 122606687453222) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 945863679390810124) (lf 3293453) (lf 3293453))) (node (node (lf 1319055) (lf 7896134284241535614992) (lf 936859780415881290) (lf 1319055)) (node (lf 981897982089117834) (lf 981886979388424244) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211047) (lf 107764958167108) (lf 7584211047) (lf 7584211047)) (node (lf 3391803) (lf 7453367392674450538516) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 828760191729549354) (lf 13355786375)) (node (lf 26941189349391) (lf 1116998268757737496) (lf 26941189349391) (lf 26941189349391)) (node (lf 8929188018558074372242) (lf 9298239990318203011150) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 891787497708011528) (lf 16577880279) (lf 16577880279))) (node (node (lf 82209907429036952849072140) (lf 107214597963828) (lf 990907372917112880) (lf 82209907429036952849072140)) (node (lf 9076653868811560468630) (lf 8855364982673246896156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765561280206010400794) (lf 122610311200780) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2056415) (lf 81370839941132) (lf 2056415) (lf 2056415))) (node (node (lf 31337759301653) (lf 8855139796094808195088) (lf 7748569360841078079544) (lf 31337759301653)) (node (lf 11806492703664705568800) (lf 954858784151732270) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990891) (lf 107764957872176) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 114356189265932) (lf 3375389) (lf 3375389))) (node (node (lf 4362346525) (lf 756690501989793816) (lf 990907373990936658) (lf 4362346525)) (node (lf 7315628113) (lf 1117009263874179124) (lf 7315628113) (lf 7315628113)) (node (lf 62129856946281) (lf 1004417079669555274) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293509) (lf 936830093601931284) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9731907719) (lf 702640711203520528) (lf 1098992666072973354) (lf 9731907719)) (node (lf 62125695688721) (lf 1117012562409111576) (lf 62125695688721) (lf 62125695688721)) (node (lf 6241820693) (lf 9298276037806919712880) (lf 6241820693) (lf 6241820693)) (node (lf 1153058410315284664) (lf 74773770403848) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570256915) (lf 1135014320695902262) (lf 7453367409167124955186) (lf 5570256915)) (node (lf 66524279119913) (lf 783718697629237288) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241869909) (lf 936853735786283028) (lf 6241869909) (lf 6241869909)) (node (lf 1056881) (lf 114354578341900) (lf 1056881) (lf 1056881))) (node (node (lf 14698111123) (lf 7822203192758487072784) (lf 9002902928456405270596) (lf 14698111123)) (node (lf 15369674949) (lf 9297996778346138517550) (lf 15369674949) (lf 15369674949)) (node (lf 7986815079) (lf 860288695843356722) (lf 7986815079) (lf 7986815079)) (node (lf 3408169) (lf 9002758786880050085908) (lf 3408169) (lf 3408169))) (node (node (lf 1876137) (lf 837761893560287256) (lf 1876137) (lf 1876137)) (node (lf 12322920481182758518798) (lf 8855301946572114755638) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1990771) (lf 122609640210514) (lf 1990771) (lf 1990771)) (node (lf 3457359) (lf 882796790993518630) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 7674728331454972461094) (lf 1204359)) (node (lf 1035927981128999046) (lf 100059182432280) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 62127843434513) (lf 9150666026733141884986) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434676557187077582389332) (lf 891787497707765768) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9887580933094851559428) (lf 105557411520536) (lf 945857082320945200) (lf 9887580933094851559428)) (node (lf 133053390676114) (lf 8855220867485170778140) (lf 133053390676114) (lf 133053390676114)) (node (lf 1098999269653364884) (lf 945860934235734024) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727732084845) (lf 7674728314962298044424) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 46732801187861) (lf 1117010363385823267) (lf 936846586007912498) (lf 46732801187861)) (node (lf 67623924949035) (lf 9297978760649094119464) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053717661) (lf 891817740720455718) (lf 139103053717661) (lf 139103053717661)) (node (lf 3482023) (lf 882806686598234124) (lf 3482023) (lf 3482023))) (node (node (lf 14832345237) (lf 7084387473004291375120) (lf 909835983359918150) (lf 14832345237)) (node (lf 13960265924) (lf 9298239972726016966702) (lf 13960265924) (lf 13960265924)) (node (lf 7181262891) (lf 105015709335608) (lf 7181262891) (lf 7181262891)) (node (lf 3424565) (lf 7748434233061047418900) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1613957) (lf 3244397) (lf 9002956955159259398182) (lf 1613957)) (node (lf 11342766217) (lf 864793387331960856) (lf 11342766217) (lf 11342766217)) (node (lf 120410953392339) (lf 8855419045659984740416) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135041812513980628) (lf 666607518889443336) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 13892968591) (lf 963877533110681628) (lf 108858631045168) (lf 13892968591)) (node (lf 101717107957927) (lf 7822257242551085383708) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839167513) (lf 14965620748) (lf 5839167513) (lf 5839167513)) (node (lf 1056879) (lf 990866691792273416) (lf 1056879) (lf 1056879))) (node (node (lf 1677910023) (lf 1116971880478343184) (lf 882806689282687032) (lf 1677910023)) (node (lf 138551351525532) (lf 9150539916047970631720) (lf 138551351525532) (lf 138551351525532)) (node (lf 843843) (lf 105015306240042) (lf 843843) (lf 843843)) (node (lf 3457297) (lf 1098986069003108364) (lf 3457297) (lf 3457297))) (node (node (lf 1269903) (lf 8043735258429244735504) (lf 990902975944425546) (lf 1269903)) (node (lf 5436432453) (lf 927847081589604404) (lf 5436432453) (lf 5436432453)) (node (lf 7449731119) (lf 1098986074036666436) (lf 7449731119) (lf 7449731119)) (node (lf 3522875) (lf 882786898073387028) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 882806686598234154) (lf 13355901063)) (node (lf 91277957943850287122137102) (lf 1080977167783411736) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241820755) (lf 9150566961834990714964) (lf 6241820755) (lf 6241820755)) (node (lf 16577650871) (lf 990866690986557448) (lf 16577650871) (lf 16577650871))) (node (node (lf 114909770817673) (lf 113262784528436) (lf 120953259130928) (lf 114909770817673)) (node (lf 31339772813337) (lf 8855392004271011168284) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003542139091) (lf 14966161420) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023615) (lf 801731996492808204) (lf 2023615) (lf 2023615))) (node (node (lf 1677893641) (lf 756683905725431824) (lf 9002947957855609290808) (lf 1677893641)) (node (lf 17248559289) (lf 1135002771930906670) (lf 17248559289) (lf 17248559289)) (node (lf 1876069) (lf 114362027737136) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 115455700910092) (lf 3490077) (lf 3490077))) (node (node (lf 270361) (lf 837755296490422296) (lf 120953527664732) (lf 270361)) (node (lf 6241689613) (lf 1135024762163740724) (lf 6241689613) (lf 6241689613)) (node (lf 70926084153393) (lf 122609103339594) (lf 70926084153393) (lf 70926084153393)) (node (lf 3260743) (lf 9002956945263654748180) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11342520453) (lf 107212047810576) (lf 120953527566378) (lf 11342520453)) (node (lf 62126769446929) (lf 1135043453861691416) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327672045637) (lf 122604673400840) (lf 64327672045637) (lf 64327672045637)) (node (lf 140754200461496) (lf 7305712368694143107080) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 12013707411) (lf 1116999922454822970) (lf 882803390479368242) (lf 12013707411)) (node (lf 66524816023577) (lf 7895990182247599030312) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398294557) (lf 1004423673115541524) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050865) (lf 97859890708492) (lf 17249050865) (lf 17249050865))) (node (node (lf 1286173) (lf 9150368766067990708240) (lf 909834883848290372) (lf 1286173)) (node (lf 12027736550504854511682) (lf 8855301942174068244526) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911047) (lf 1004410480989077554) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 81371108556820) (lf 3244331) (lf 3244331))) (node (node (lf 1368103) (lf 963862685005709336) (lf 1368103) (lf 1368103)) (node (lf 131405666967751) (lf 9150539923744552026166) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577896691) (lf 120959097700444) (lf 16577896691) (lf 16577896691)) (node (lf 3195219) (lf 945847186716229670) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 90119) (lf 3277145) (lf 6789203551122010554406) (lf 90119)) (node (lf 88859811120682653817520134) (lf 95661001654296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092566125297862) (lf 7822284280641524072506) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880243) (lf 14966161512) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885787659) (lf 1080971122617221136) (lf 891810587452260400) (lf 2885787659)) (node (lf 32439284441139) (lf 7084306414808068325404) (lf 32439284441139) (lf 32439284441139)) (node (lf 134705007206611) (lf 122604673646600) (lf 134705007206611) (lf 134705007206611)) (node (lf 8255135803) (lf 801715507442368520) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161240211) (lf 963875879145439267) (lf 8117459203021131530290) (lf 14161240211)) (node (lf 136902151184567) (lf 837761893560385576) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389369941) (lf 1099000914557960212) (lf 8389369941) (lf 8389369941)) (node (lf 1157563659344281792) (lf 114354578391052) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 85837127537679366701088780) (lf 954842291477315600) (lf 936856481880997956) (lf 85837127537679366701088780)) (node (lf 15503843527) (lf 7896161322331974303790) (lf 15503843527) (lf 15503843527)) (node (lf 1108016365720617126) (lf 122607492759602) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457327) (lf 891794094777827348) (lf 3457327) (lf 3457327)))) (node (node (node (lf 872488965) (lf 3260771) (lf 7748524314949199642662) (lf 872488965)) (node (lf 57727649128487) (lf 117653515960344) (lf 57727649128487) (lf 57727649128487)) (node (lf 16174948559) (lf 9150512907644345892928) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028083) (lf 74773770108936) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301723147) (lf 116561319460888) (lf 909834881834975280) (lf 5301723147)) (node (lf 64325255864341) (lf 954848888547082268) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839151175) (lf 122604674154504) (lf 5839151175) (lf 5839151175)) (node (lf 14020102025498824900700) (lf 9002893888271801679880) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 83418980840616371656237060) (lf 756683904919994384) (lf 990889781536456754) (lf 83418980840616371656237060)) (node (lf 16845856947) (lf 9297996775047603634216) (lf 16845856947) (lf 16845856947)) (node (lf 138553297895580) (lf 1004418176765280294) (lf 138553297895580) (lf 138553297895580)) (node (lf 3260681) (lf 990893079265738764) (lf 3260681) (lf 3260681))) (node (node (lf 221207) (lf 7600923328666862616592) (lf 945864780647383110) (lf 221207)) (node (lf 6107553867) (lf 954863182198259764) (lf 6107553867) (lf 6107553867)) (node (lf 8389501035) (lf 1099000916973879352) (lf 8389501035) (lf 8389501035)) (node (lf 3506487) (lf 7305739396888977145876) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 97859890708522) (lf 4764803079)) (node (lf 58827831894059) (lf 1080966172666970136) (lf 58827831894059) (lf 58827831894059)) (node (lf 133604958691475) (lf 9298276011418640646208) (lf 133604958691475) (lf 133604958691475)) (node (lf 7986896951) (lf 7453232278088559411208) (lf 7986896951) (lf 7986896951))) (node (node (lf 26939175837705) (lf 1116999921246863400) (lf 990902974870536240) (lf 26939175837705)) (node (lf 100617327796375) (lf 7896071240443822080028) (lf 100617327796375) (lf 100617327796375)) (node (lf 696345) (lf 122607894986764) (lf 696345) (lf 696345)) (node (lf 2105595) (lf 81366679191564) (lf 2105595) (lf 2105595))) (node (node (lf 5838921751) (lf 6715317483540607893520) (lf 891813888537444408) (lf 5838921751)) (node (lf 516143) (lf 9298140890235679752232) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 122610311200810) (lf 1892581) (lf 1892581)) (node (lf 3227925) (lf 945866977925742604) (lf 3227925) (lf 3227925))) (node (node (lf 1826967) (lf 9150548910053085855760) (lf 990906274210873424) (lf 1826967)) (node (lf 5033730061) (lf 1116998268757737524) (lf 5033730061) (lf 5033730061)) (node (lf 16040943823) (lf 1004423676470984774) (lf 16040943823) (lf 16040943823)) (node (lf 3473729) (lf 891794097328144404) (lf 3473729) (lf 3473729)))) (node (node (node (lf 22541666230281) (lf 3506557) (lf 107759119401002) (lf 22541666230281)) (node (lf 130854635823246) (lf 1080980466318344216) (lf 130854635823246) (lf 130854635823246)) (node (lf 64327672045651) (lf 9150566962934502342742) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121131065) (lf 828737101985349640) (lf 8121131065) (lf 8121131065))) (node (node (lf 936836693155233928) (lf 138551552344116) (lf 134148204101680) (lf 936836693155233928)) (node (lf 31339772715033) (lf 9150548916650155622428) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003407790235) (lf 122605478952980) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658067577) (lf 990883183660941324) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959660571) (lf 8855193839290336739344) (lf 990893080339775544) (lf 3959660571)) (node (lf 680003) (lf 9150404811357684154414) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 122610311200816) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 134148204068876) (lf 3490079) (lf 3490079))) (node (node (lf 12953329821) (lf 981870486713761816) (lf 12953329821) (lf 12953329821)) (node (lf 12249124504285802479628) (lf 1135043453861691444) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 111225898279994892218925104) (lf 1004423677142073424) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3391821) (lf 1098959680724336660) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286739) (lf 3473755) (lf 801732000116785190) (lf 286739)) (node (lf 100616656707719) (lf 927837185984806936) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092016033906830) (lf 9150449853951027707962) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 134155384815724) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624369291) (lf 4496719896) (lf 990889780730806320) (lf 13624369291)) (node (lf 102816619585683) (lf 9150341751067296202780) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470319253) (lf 860288693024784392) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315739) (lf 7674674271766769500168) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944596496403) (lf 1116999922857476160) (lf 7674755359649806499890) (lf 15944596496403)) (node (lf 1116998273120780456) (lf 1080956277062271016) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8389369885) (lf 122606686961702) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 7248150540) (lf 3219847) (lf 3219847))) (node (node (lf 10478164982626875768844) (lf 7084369458605781860368) (lf 9002956971651933814852) (lf 10478164982626875768844)) (node (lf 15503777927) (lf 9298113871936450363438) (lf 15503777927) (lf 15503777927)) (node (lf 108807751488355205487820840) (lf 1004411580903374904) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3244337) (lf 990873288056373268) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 7748569350945473429542) (lf 4630618117)) (node (lf 31339370061833) (lf 837769590141796376) (lf 31339370061833) (lf 31339370061833)) (node (lf 131955422773392) (lf 8855392024062220468288) (lf 131955422773392) (lf 131955422773392)) (node (lf 139104933028053) (lf 666607514862911496) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9731956871) (lf 136347495456792) (lf 107759119401008) (lf 9731956871)) (node (lf 1387172460663054356) (lf 1116978477548339228) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 1108007568553951430) (lf 1098983321566609416) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224719069) (lf 909801898767892488) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 954848892909928580) (lf 837748699420622864) (lf 1098976173398786098) (lf 954848892909928580)) (node (lf 1532061) (lf 9150449844055423057960) (lf 1532061) (lf 1532061)) (node (lf 761937) (lf 122606687420454) (lf 761937) (lf 761937)) (node (lf 3195149) (lf 891820483057057804) (lf 3195149) (lf 3195149))) (node (node (lf 10551816850932691550222) (lf 8855301925681393827856) (lf 1098987168515063878) (lf 10551816850932691550222)) (node (lf 129206509461643) (lf 1135007169977434164) (lf 129206509461643) (lf 129206509461643)) (node (lf 8389501029) (lf 936856487451033668) (lf 8389501029) (lf 8389501029)) (node (lf 3309881) (lf 828743702276407316) (lf 3309881) (lf 3309881)))) (node (node (node (lf 9597689991) (lf 3195253) (lf 115454224236586) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 963875879145439256) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605361344659) (lf 8855401038958056620110) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130791) (lf 9002758780282980319240) (lf 16712130791) (lf 16712130791))) (node (node (lf 82208726765350394861289480) (lf 1080971124630487086) (lf 114356189265968) (lf 82208726765350394861289480)) (node (lf 9076653869361651925158) (lf 9298023790048298139676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 122608834625548) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 909808493555515404) (lf 2105535) (lf 2105535))) (node (node (lf 14429642887) (lf 7822122127965194256400) (lf 909828286778523704) (lf 14429642887)) (node (lf 1564847) (lf 819750793317351470) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 134155384815658) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 1098989367538040844) (lf 3408153) (lf 3408153))) (node (node (lf 1318945) (lf 9150666003643397701648) (lf 1098992666073170000) (lf 1318945)) (node (lf 6241787973) (lf 963886874261880884) (lf 6241787973) (lf 6241787973)) (node (lf 16040714415) (lf 1098987173548294214) (lf 16040714415) (lf 16040714415)) (node (lf 3178821) (lf 909808495837659156) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740061028098951421958) (lf 3408255) (lf 111057922768938) (lf 9740061028098951421958)) (node (lf 62125695688745) (lf 1080981565829988376) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327135158293) (lf 9150666044325327929434) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554745) (lf 936823494652854280) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1812111379) (lf 954870335600754742) (lf 828760194950823986) (lf 1812111379)) (node (lf 35737953542169) (lf 9150666010240467468316) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956933029609626) (lf 891817739512496148) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034801) (lf 101158828195852) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361547) (lf 6715398548333900709904) (lf 1098979471933669432) (lf 10537361547)) (node (lf 1728707) (lf 7896044228741662457902) (lf 1728707) (lf 1728707)) (node (lf 1876165) (lf 14966161456) (lf 1876165) (lf 1876165)) (node (lf 3227943) (lf 7305658332095684329492) (lf 3227943) (lf 3227943))) (node (node (lf 352291) (lf 783718697226534936) (lf 352291) (lf 352291)) (node (lf 12322920481182758551622) (lf 7600923349557583544374) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 140753663541456) (lf 990907379560972370) (lf 140753663541456) (lf 140753663541456)) (node (lf 3359055) (lf 91266713206822) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 828753597881057318) (lf 1204357)) (node (lf 819750800968704134) (lf 1080959575597105176) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5436465169) (lf 9298113878533520130106) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867061) (lf 74770012012552) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15944059559941) (lf 107214597963800) (lf 891813885987192880) (lf 15944059559941)) (node (lf 102266796662930) (lf 6862972507520915324956) (lf 102266796662930) (lf 102266796662930)) (node (lf 134704470204565) (lf 891817738707189768) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846119099) (lf 828737105475076104) (lf 16846119099) (lf 16846119099))) (node (node (lf 46731190542357) (lf 1117009268907638868) (lf 9002920932959310135346) (lf 46731190542357)) (node (lf 136352328261800) (lf 7822239234749645635624) (lf 136352328261800) (lf 136352328261800)) (node (lf 139103053766869) (lf 1004403883113906214) (lf 139103053766869) (lf 139103053766869)) (node (lf 3318163) (lf 97863514603532) (lf 3318163) (lf 3318163))) (node (node (lf 10805813397) (lf 8855256889685120040976) (lf 107759388131396) (lf 10805813397)) (node (lf 13356277897) (lf 8855419035764380090414) (lf 13356277897) (lf 13356277897)) (node (lf 13282196226605860028456) (lf 945860937456959544) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3309875) (lf 7231925398996240449556) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221568645) (lf 3342697) (lf 9002947947960004640806) (lf 13221568645)) (node (lf 10920724719606218145800) (lf 1080963973643681816) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 102157552558725185994768402) (lf 8855401031261475225664) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135043461982863588) (lf 7748299118475156291592) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892706443) (lf 878301993364799516) (lf 936857579513495600) (lf 13892706443)) (node (lf 93696104730989123407855654) (lf 8855256896282189807644) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 105014500835340) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606975708) (lf 9002947931467330224136) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 116558702747780) (lf 963849490866044944) (lf 7748515317645549535288) (lf 116558702747780)) (node (lf 2072769) (lf 9150512894450206359592) (lf 2072769) (lf 2072769)) (node (lf 942181) (lf 1098983323579875366) (lf 942181) (lf 942181)) (node (lf 3326221) (lf 990899676335603724) (lf 3326221) (lf 3326221))) (node (node (lf 1564833) (lf 8855364976076177129488) (lf 945866979402203210) (lf 1564833)) (node (lf 1053955576127045770) (lf 1080966172666970164) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211023) (lf 122608700686404) (lf 7584211023) (lf 7584211023)) (node (lf 3440955) (lf 7748515297854340235284) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 882803388063301674) (lf 11208351879)) (node (lf 61026184060971) (lf 1135012667535654936) (lf 61026184060971) (lf 61026184060971)) (node (lf 8929206032956583854226) (lf 9298276019115222040654) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880247) (lf 909801896485928968) (lf 16577880247) (lf 16577880247))) (node (node (lf 82209907429036952849072136) (lf 107214866432052) (lf 115455700910128) (lf 82209907429036952849072136)) (node (lf 1515577) (lf 9150512887853136592924) (lf 1515577) (lf 1515577)) (node (lf 12765696388745191374874) (lf 12818645004) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2056383) (lf 81371108376588) (lf 2056383) (lf 2056383))) (node (node (lf 1677910037) (lf 9150287701274697891856) (lf 8117504242315940200504) (lf 1677910037)) (node (lf 11806492703664705503264) (lf 963865983540690990) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1925315) (lf 122608700391472) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 114356457701388) (lf 3391773) (lf 3391773))) (node (node (lf 270365) (lf 783712100156669976) (lf 9003002015344788996178) (lf 270365)) (node (lf 6241787917) (lf 1135023662652096564) (lf 6241787917) (lf 6241787917)) (node (lf 62129722695761) (lf 945866985240674378) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342661) (lf 9002947938064399990804) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11342520455) (lf 878287698908119056) (lf 115455700910122) (lf 11342520455)) (node (lf 35737416572945) (lf 1135026961187029016) (lf 35737416572945) (lf 35737416572945)) (node (lf 7852433477) (lf 122606687084582) (lf 7852433477) (lf 7852433477)) (node (lf 1153058410315284664) (lf 74774038839304) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570453523) (lf 878307492936286266) (lf 7674728338052042227762) (lf 5570453523)) (node (lf 66524279119897) (lf 6862972514117985091624) (lf 66524279119897) (lf 66524279119897)) (node (lf 761947) (lf 945860935041040404) (lf 761947) (lf 761947)) (node (lf 8657969217) (lf 120952453414924) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550627467) (lf 7895990169053459496976) (lf 7674755369545411149892) (lf 12550627467)) (node (lf 14295801989) (lf 7822284274044454305838) (lf 14295801989) (lf 14295801989)) (node (lf 7047274567) (lf 1004403883919212594) (lf 7047274567) (lf 7047274567)) (node (lf 3424553) (lf 81367082024980) (lf 3424553) (lf 3424553))) (node (node (lf 15369314437) (lf 864783491727163416) (lf 15369314437) (lf 15369314437)) (node (lf 114912858300615) (lf 9150449851752004452406) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852679251) (lf 122609640243282) (lf 7852679251) (lf 7852679251)) (node (lf 3490127) (lf 891803990382477350) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 7748515307749944885286) (lf 1597575)) (node (lf 1035927981531652230) (lf 102258474123288) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 925777) (lf 9298276008120105762874) (lf 925777) (lf 925777)) (node (lf 112434676557187077582258228) (lf 909801896485683208) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1171471) (lf 107215269134360) (lf 990893079265738800) (lf 1171471)) (node (lf 1089973376620322962) (lf 9150368772665060474908) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1098995421161226388) (lf 1004418174752014344) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329366109) (lf 7748515291257270468616) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 83417800140907063963435012) (lf 1117010368419266646) (lf 9002947954557074407474) (lf 83417800140907063963435012)) (node (lf 11585104751532957909034) (lf 7084387486198430908456) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 138553297944788) (lf 1004411579695415334) (lf 138553297944788) (lf 138553297944788)) (node (lf 3383707) (lf 891813885987192844) (lf 3383707) (lf 3383707))) (node (node (lf 990879889489084564) (lf 7822257235954015617040) (lf 909835983628353606) (lf 990879889489084564)) (node (lf 13289160840) (lf 9298276001523035996206) (lf 13289160840) (lf 13289160840)) (node (lf 16040943819) (lf 122607895380024) (lf 16040943819) (lf 16040943819)) (node (lf 3506485) (lf 8117369114535909539860) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1105927) (lf 3342701) (lf 990883184735125542) (lf 1105927)) (node (lf 101716168335497) (lf 927843783054671896) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605092925651) (lf 9150566950839874437184) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135043461982748884) (lf 9002677715489687502856) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 7600842263877932630150) (lf 1080971123422527516) (lf 108858899480624) (lf 7600842263877932630150)) (node (lf 101717107957911) (lf 8855274910680699322396) (lf 101717107957911) (lf 101717107957911)) (node (lf 991319) (lf 12818186252) (lf 991319) (lf 991319)) (node (lf 1007735) (lf 990866692060708872) (lf 1007735) (lf 1007735))) (node (node (lf 3691192343) (lf 1134986279256260624) (lf 9002893914660080746552) (lf 3691192343)) (node (lf 1564735) (lf 9298113868637915480104) (lf 1564735) (lf 1564735)) (node (lf 843811) (lf 105015708942378) (lf 843811) (lf 843811)) (node (lf 3490065) (lf 909835981346619404) (lf 3490065) (lf 3490065))) (node (node (lf 1564827) (lf 8855391997673941401616) (lf 111057923014730) (lf 1564827)) (node (lf 7315529803) (lf 954868679756480564) (lf 7315529803) (lf 7315529803)) (node (lf 16175194347) (lf 1099000917779185732) (lf 16175194347) (lf 16175194347)) (node (lf 3350935) (lf 9002893894868871446548) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3375485) (lf 936849882931986474) (lf 13356032135)) (node (lf 91277957943849737030778894) (lf 1117005965339246616) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5704933445) (lf 9298140914424935563348) (lf 5704933445) (lf 5704933445)) (node (lf 9150697582724241866934) (lf 74773770354696) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 87970662170760) (lf 116553870237748) (lf 120953527566384) (lf 87970662170760)) (node (lf 66524279136309) (lf 9150539909450900865052) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439131) (lf 134153237331980) (lf 121510733439131) (lf 121510733439131)) (node (lf 1958111) (lf 828753594659684364) (lf 1958111) (lf 1958111))) (node (node (lf 3825410069) (lf 6862945479326081286160) (lf 945857083797553208) (lf 3825410069)) (node (lf 1153027620231119008) (lf 7084369475098456277038) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315726437) (lf 122609505796144) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 115455969345548) (lf 3522845) (lf 3522845))) (node (node (lf 4362346513) (lf 864776894657298456) (lf 1098999263142936668) (lf 4362346513)) (node (lf 7315431437) (lf 1080983764853276724) (lf 7315431437) (lf 7315431437)) (node (lf 62129454063665) (lf 122609103372362) (lf 62129454063665) (lf 62129454063665)) (node (lf 3293511) (lf 990873288862040084) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11342585993) (lf 878304191582781456) (lf 7248609322) (lf 11342585993)) (node (lf 11216124835161333678120) (lf 6420223628153316507676) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 51132995510293) (lf 860268901815189512) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615731) (lf 7453286321284087955464) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161191059) (lf 1135014320964337722) (lf 9002893911361545863218) (lf 14161191059)) (node (lf 66524279021593) (lf 8855220874082240544808) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369947) (lf 105013293416468) (lf 8389369947) (lf 8389369947)) (node (lf 17249050817) (lf 101158828245004) (lf 17249050817) (lf 17249050817))) (node (node (lf 15944730714125) (lf 9297942718657935556624) (lf 909834884116725828) (lf 15944730714125)) (node (lf 12027664488512300269574) (lf 9150449847353957941294) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911015) (lf 1004411580500721714) (lf 16040911015) (lf 16040911015)) (node (lf 3260715) (lf 1098959680723828756) (lf 3260715) (lf 3260715))) (node (node (lf 30239724216359) (lf 981877083783626776) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912858267791) (lf 8855401025763917086774) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846332147) (lf 122610311299164) (lf 16846332147) (lf 16846332147)) (node (lf 3277139) (lf 990883183661023270) (lf 3277139) (lf 3277139)))))))
set_option maxRecDepth 524288 in
private def p37150 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ce60ea933782ce062299ac46f23114cce241846f23154cc60bc932f815a0732996c1d710420624995c7cd0ebd4ca62e085bf0ab5215e40c885910ad2316462932913ee0b944f9532985fa0bac58a48c585fe0ba417d8a3091174ca444582fd11894ca617f82fb113d4c9e01980809e9f0f141ef8f4ea64b0d84018810f06e60a3407487cea6473efc231918ea6433f8c8ca846d23ad4c7e36486d10d6d4c261b0803102464acc1b944558c1a11525fbcbf726114c761b78369093d4c6e2958659071612d298cc52b23fe4c0432c84b4a62f42cc7ca846d21b511560848454a62b2cf4534806713814c4e1cf83a307ee0e4a988c09b1279231e463890f05f222c2987c03500a60202986c59b010e1514126882b0f071efc3c14bf797ee0be41718b1a97ef2cbc1738bf6a61700f41bc53099472280c1708a54a60f03fc22b5305a5fa4c02981c01d01014c06029821ca5ff14a42958450a5fb160c2bf86e2851b07c414652fb84ea2dfa97cc36f01fe115292fc6fd24bd4bde1b78454a5eb15dc023859325e701b43f1c8350e53204c39447858fc61e12978c0a304b94bbe37386170d454bb60f280e484d30d3c13452d7810e166c04e92d725c14bae2b18592a5d307bc0438248a5cf0994972c5cd0b92156a971c4a709994b860f78087049d4b7e1d1839f07fa0e4a96cc16102ba3b2a7a4cf4925b23cdc1e28f62a5b33d2496c83c31e754b762b18372a5b708ec168821ea5b30f247a4cf4d1e920f6c79852d78ef21cb296ad2d51cce032477f52d58196033470c52d39f06057473352d1a3fa4b449698ba305fa2eb2969c2e305d62f1a968d1fd145628741728a20a59f00e409652cd8da21b1c33d52cb8466089477452c99c9a39dc1138ec0a58f1ba435152c5a58608cc1129020a5873fd411690aea5830d2c2ff860306514afe1e583c72325022e0f7808b049d4af695c86390c02126a3eac8130fa94aee2b7803d03f54ae62b68636a56f204c3a552b585fe1882959c7d70e9b1efc3a652b187b60f7471452af8a9e154434c52ad8a92152c34c51ff8b0a47fa955c11d03114aa62dc834704ea028c12d52a781620392952c6ed06a94a8e37a84250a654a862fc847b01e2048c14680e90e854a7e1b5852d0a560e4a94ec15d08f6048a074c85b0f25038e07481b501c54a6e0ae8f84a53300e40fd529784de09e44b952958212116215cc34505714a4e39187d0a4c70d04931529186d6016405e8392a51f07bc0f8905aa51b0af48ff4293804a481c14982d0a5171f04944c86d0f094a1e2998187250b205c941c8630ead4a0634586890ab549fe2cf85d0a4eb0d24381830706bd3d167a2918724ea45da7a2cf45078e0f147ab4f45a36a0f7c7a2527d8b420ecc347855aa4f70d241af527983d203a293bc16909b149d61e683c51e6549ce2dc826f0bc9102e29680bd081549c6347844309d949be937918707ba3d5a937c3db07c23cca936d03507be3b92935cf5323920f7c8c152698162038a933c1e324c6499629987c9103b207c40e526383c60d62930c68702d60c8292fc5bf0dc54976294834b0d2e1b8a92dc1fb007a00e425152598c1a042414d5257816249560f480dea4a717f42ad864f0c7549462bd804d07051c8e42e87228cfb17142f746798cfa1b2433c524f8dfa1ada41ec8551079493632e815105a1492e32e8151096549261b385f701e610ea3a4c8410e91491e0d7880d10c61d8a922c5c30bdd490e0da81b304d21b6416952418b8a09a209bc68d09d904c609b801702611c5e91f812c8bdb17b436585f28e1f158439187290e1e1c5c42788350c4214ec2c9523f81f603e40e6523d8f26216c426522d8af200142c9876ba45a1daa205c5cf081548ee1a78266a47314b42e7840ea46f20b42c952358a5a102a919c56d233148c63b887df90261f7a3f1c86d10851f6642d87e28e171c2c3ec5223a4463d52002c005000215e4102522f8fb248b642d882c8fd7211c3f5521b86d2486a3bcc85b0ef11ec63ef85930e2e20d238dc71b0f611ffe416884d24491c4e38987fea45715dc1c0522985620872913c593105f1c3c41752258b2614ec30e47958e261e52911c3951e811f6e38787daa4433c1c90fc3951e0548763318f108edb21743b6521b8ad6125c1bc4263869e098a90cc76d10ba1dea90bc85b0ed51df642a877ca42b15e42c952138ade3ce2908c1dd0842019c299920f81b2483640d873d908e1cf2905c1e5033d48260a5814f0049481e0a681490049481629480b3015e009422284ed09d616841db52038d1a05c42765201814609c406b51ff80be087238fc7b310da217a1abc34106ad1c762dc841f0dea028c0f08533102a206c38f871d10161cf442284d901aa01e61e685e280e701cc03c80248c7f1b3c36582668c7318fc2a58638a3fb47f48ff82f705be28c28ffd1fd17ee0b7452a51fd85e20b641778a38a3f7131c26284b914e147e62ef85db22d547de07e8603053544ce8fb915107be44ca8fbc3cd078e44f28fac5610cca18728f9c6cf0d9a064c0cc81cc919f1544148821e90f721ec486888104ea233243dc87b119e09c444351f181fa00942ac829ca3df09cc8f6c27d12e144b68f690930bbe44b28f6c5db0bae424243dc27304fa21ea8f5c05700b607328f4c27304fa25f28f3c45f08e23f628f2c1e306a9) (ReplayFast.packedGroup 6 0x1a2c92f48639116231a430c34725e121764628bf690b709ec94b485986824a9242ac7050bdd21460db9242908f0d8c915481f86da49f2409c64f0ce50d661a0835884b70d1c12d424b83de092a127c1ef049d09360f7824c87570d941d5481183be48021bec36306f90e0e1b1838285770d1415d420783da081a101c1ed040508160f6820484bb0d1c12e42b7868a0ada15ac34505690c7e1a1831e84bf0d1c12f424983de09223e6c34123c90d561a0835486a70d041a9443986ce10e21bfc36306fd0e061b18380886b0d9c21a443786ce10da3b2c7cd0ec91f2e3e687ca8f7b1f343de47a98f9a1ea23a0c7cd0e8106be40f81ae8ebb207c3ae47f7903e1fda3dfc81f10211cfe40f873e8ea7207c3a940118f7e00423c8c7bf0f211cde3df87368e571efc395471590261c52404c81310111cd640987349003204c4004845908e21123fac8470fe91e1e42387868f3b21643ce484190c62182406c86310191f9e43187e68f6b218c3da479b90c61e6a413c86d104d1c664368718901721b440547ef90da1fba3d9c86d0f651e8643687a09057210442848079082201a3d6c8410f591e3e42a878e8e632154398480590ba20123c6c85d0f19208e42d88228e13216c38447fb90b61fea362c8710d8920a643786c4904f21ac3624545904e1512412c8250a89208e41185448ed320ac2a24767905215120d7c767035d1d963b481ae8ec31d940d747198ec206ba008c71900211c5638a80108e231c44008470d8e1a0042384c70900211d5e0eb8533102e218c3ab81670312218434286a3102a21b43d982a506414c2e01d849306f10c861a1832086470d0c191443b86ce10ea8f3c47923cd04de2948136a60f08f498752ff86d24c2a95ec36f260d4a362c2928ca5470784951459d8df2498a045c59d01154a9e0f492a6a52b183494a526186864982928c36324a149c62949270a4830d3c92052038a36480a919c56f246509961a78264881f14b420744e98a5213a21bcc36906f10eee1b683ba876b0db41da43b386da0eca204c52d0811101e2968406881b14b420642cf869a0b3a169c34d05a50b561a682d488a30dbc228432986960ca222cc36f08b1114e1b78452896f14ac25b44b58a5612d2259c52b09650b361a682cc85a30d34168463f816a18fa1c9c36b07250ede1b683b687730db41dc445786de115a257c52b095d12c629584b089e314a427844ed8a5213b2275c52909d513be29484eea49b0dac9a0524b86de4bfa914c56d2531486e295924aa0870d349264f6d8076486a472c5f90d451dde03a934b11ca13045ed865d02a211043bb4e2da49610f425a843117c20e140b484d7179a202c20d886d1c59239603d88e5269613045ed844102a200940bb932e9c5b2054299475190b21d423bbc29d05a91d3e0e8810d09e612240c4924b0eae2f6c43181410e9e058a3afd1ff073d19f693c9257085a2d6c1378be286bf03fc09a41f983f219f41a48a2b16220d7c0da81e91316019c1338ff3261e399a133c26d04f62d6c5f185c504cd19f60fc904314562f9c5e383410dda076c1aa87c510b21ddc58885f31f06057411b45f384f209dc1358be313162d6c216867c83f3410c914845b06260d34158831706b628ac95d8b1117ce0cac19a8bb9155e07e495c856d257a17f430181fb09e6004c01a875f05aa070c06f898b00ce4d3472041f9955e116c18b831314564aec4728b11093e128c9928f6d02264d440fc81fb006a17cc5ad826d04de262c5f1842d24f117ce1a6826304ca4b9c0e186d90c1a0b520fcca2b25762c440fc8e2d01722d6c136826f13162f8c21685f2a6a340149a98ff48173098c05c80b101013db67ba8ec51eda188401793509c5b38b4089815d1c9e4d4c7224e2d9eea3db49aa8e2ca64b13cc5578313069a0ac418b8a2b25762f9c15e82c3264a07ec00980350ebf2c441cf875f0b0a086a992c4f3155e28ac95d8b1117ce4d843af930f0162099c29286df09be07323afd35917c6495c4c5806704f61d7c3b1ce65264a39a23afc1d102ce0d0c0c4875f1c5e38443ab813b0186218c3b181aea45348a45ea53618a8e4d0c10d5229898e28aa821ca2b16222f9c086803903f6151c3c9904306920cac19a835f17722abc9678131039e07a4075801d08b6262c04080670a1e390c914875ea0872f1c1a08be70dda28ac0ed83550f8a21643a88793007207ec2b6854b021a4aec5889361175a04fc0b18063073e47fc8218ff2a6c300e4515834d26c24d8c094832f053a49349a45363869a0cf496780f901fa03ec16886d106514d861a68a2b17aa04cc25e80fd249a2f6a3c9c03903f615b40868a2b25760c4c18b82b106560cd45dc8aaf259e04c40e880eb01fe116c3af84f309311d7e0b38685068606243af87550f9a21b443487b306420a343c9885b109a1884962c6eb0d45410e962823326aa410a9afc03106e51d2e409874b02454d762a88636a6b721643bb47a590b21e929aac47726a94d662e285eaa6af085c10c80130a8e07ea9aac02b26a718849a8c3730faa214a9a7c0f126114d3613d826d17c649045ad534ba4964d262608bdaa68f4adc42953458b0619d29a1c05300be0e7a130c6e304c207329a0c05f0b0a0e4a99fc0b9016a00921b9c36106e54cf6230847b08ee3eda22ac36f08a94cee23d84771ed9)) (q (ReplayFast.packedGroup 6 0x4d8a557d2890e711d8e9528b11155e1d8c1988337178e143437c8bb903aa14cc40b882125061f2c99c87cd02be28aa9bdc687074e13629bbd20705a54a965f1841f254a2f8c3b18337155e14349bb537981560fd29bbcbc70dee075405c85330e76208413987cb16b64dbc3e652a597c62abc3b18337178e262c13e8425254920fe395883ea6931a5c2784763a6922f8c9378762a6eb481c166536b89e213bc21e85268ec74d245f18aaf17ce143c37581d70172262c3b18bc70842026c299936b10422d6c3e585c510b24db69b682648ec7143c37581d706562ee43b1937382ce143c0eb88172506026c0c55349955e4d245f35371884a09f439d53498a1e1bac0eb80b9083e16b429988171036208442088450f961a9436086850bc62ee41958bc72692216413e8b5b13164dbe058826326db082496845f38b6e17ca9b5c27101464d8e1ab832d01a90a563488173052a0ca29a4c5b904e64d2442585e2a6a316b4374851502d21a0c1d386a526a21362995c6a5262f4cac4344bcd80fe038a588c4110bd902e698b8b110dfa02e2588cbcd26c62f1c0f18be7262e2c44285873b04d609dc5ad8bd513154da60b584d897b702c49764bcda61e4c5c2088413179a170c059840d070a2f6a9b3c05304354d963b98532a6c74c5c38280b8a6c305c4277535582d2140c9a9c68309b14c5e05c8be31622107c9a99317254a0cec557535397c6107c3728be70e0e16b428593530a66075c19a8aaea6a7205c42086a50d0a0cac5dc53518f7e219a93ec1d724f94d3608b81888bcf0e1420686d9096917862f386bd0bc14d2e0eb8532a69307549a04bdb97b6130451552a583ae143439d92a4a6831bdc1ab432d8e7e1f2205cc0b906760cb2998c0b124754c8e37c8356a61b00d40fd527da5464a140c5473b8df249941ab45f3814a0fca196caaf0a1a2c4405c8aaf145617cc4c5932300ce075c210809b2422036437c873b178e4a0c196818b02ce2ee22f9caaf0a1a4c345158aaf03ae02e458885f324fa433495d90ad07a63c2a2f9c0b90be62c42986ca2b155e075c05c8b1109e617cc93e930d03d22f1c18b82f92146426c95d83d9265f0f44780532583164a14299530d81722abc5158b110be6075c279927d261a0cdc1988bc7062e2ee41a990a32136059c3e483d90eba062a93ec411085a2f8c37a853310421f2c93e92a48be717cc952484b8f96212a991c27725494c5e13c92a4a61b0b5c17c927b178d4a9619b8bc68ea71d4c3e4527d85f21f3293cc5331c5b20744244bd581622eb62e2923a91cb173c91d4777a67a4c5a3bac18b01b21d6e39e875a84cf1a0c26b40b9945602e45e38bad062e02e619a80b9261a02e45578be704ce2c423b9c6a50e9f210440b4237a546483406b40b994560b5c18b831306b649f405c84c717a902e605c85f525724aec1a48aaf03ae2f9c28786eb0cfe2c441958bb902ce1dcc11b92791316019c7398c890e9e13041cf849f17b612b42558e2c846f2c44031823703fa1dda3b9c67f0ee61dd43d9884111ca0c8293ec317155e2f9c05c867f03ae143c58892a524fa262a952c6eb16224a945ad92a726b210445f18533102e16b442086a4a61b4c345e34bad97ce142c37681db16220be41aa87c9103a14cc2f990a307b23bfa05ccbad178e02e498653138faa1d9a986d30d14554c3e210898aa61b2c4417c92bb0be649ae851909507be3bfa5d6c0b917ce4bc45888aaf04cf099c93d81cf036606d40f486eb0a1e2c44515898b00ce4aec9358035260e07ec040854b0656007402a829d1772098c1ce82cd0686059c5ad8411175a028c299813f0e322052935ce671ce60b9c26384c102be2eb45ea8bdb24d638ba978c1e724f54b9e027805103994b7638a8766a41f109490792a2a5b703542f1874110954afe2e1840ca53b006c04052878ad24d4a935c4892435099e1a4927b036a07a4133898a817302e418b4793870a12d233ec68324ed07e605280d681730cd40fc81fd17ce2c4455780b90aba4aec0fd832b006a2ee433e92870aba07ec01a8b1124d64a744c54763884214ca05ccaaf03f207f41ad834917ce2c44515831325761e4c3b1803503f615b405c8b5b254a1ddc5ea81171f2a11dc7c247778eee13042958bdaa54b09b4137898b17c649be21685ec8ec74aec588867d0ec618e45ea81171f2a38bc9aa8f848ec74aec5f38b110a1e1bac22d82b103a20cac5dc868524f2262c0338c891c5e1d8c26082c1057e49ba93cc6eb24f2495c208842d08522d6c2998be3179a16f440d85ad108a178a33ec67d131609ec1368be316b62f862e282648eef07445f3877713161bac28784c117b6054432e921b1c5a10f43418be0a5431ef441052978212183414e41f985ae2f9c0fc855d257607ec19a832b006a2abc5dc8b1124d6262c94b929d80ce28aa94bd27d250f39dc2b38e68a4fb09ec1368be326b22d6a935c1d724d51dde9a58777087e4d22937ce2d17b549ae34286eb0a1e499c433881d0a66104407152678d4615943525205815a4812130c34f04c1497e1b69312a48707bc986522ba5b6086a149c34d052548962b092248e3b13dc38e5201869e4b9a8f2c1f125412fde0eb92868fff15843ff48c7a67a4c8a445c02925390d061a0926690e349bc935486f8a524cc2436c3cd257d21ae01592dc8d17) (q (ReplayFast.packedGroup 6 0x2e8c46c825502aa04945df87430e8e146438487311786051404e816b0842078438c8815283d05561a48d330dc2116ca3c8d370c724b6ca368bc4823f34a4699859b1a1a338ca2b834b069e51dc08f8125063605545a8827125ad0c6e68686e1069a0d3c1a48baf16ba0b8c1398d1517ca4b6c188415588b6076c2798d0d19c60cfc1a6834f0d0a1bb4a3c8d370d4618f443388690c061f2c688885906360b8c0aa8b4f04aa06baa3cc45b19c6120c1bc8d18a8ef021c3a187470ef21cc41268271013951d669b8d1128e7180c14c4d299a6651cc694834b288a1b5c3678349067a1adc0fa8cb707be4c2c68c4d299a66067465b83e11a5151ce6998f6d1a320f7c65b5471804204caa37c59b25c151b668685d91a5951ae1a48310a8d319cca33c663017151962bb9463808e0e0aa30c6cf0dba19eaa2fc57725d5517633380b8a8b717eca27c0f70871512e247944981fe04caa23c6cf0dba19daa22d44b069a0d3c1a49445287e344495d8d1928b6512c1a683491a6e512467194570062120ca278ba30bf20a343cb80e9256e2134091862105fa511aa27d43f054a3442a24cd3706960d341a493c9289e34441518d15061f51341875445a8922e8c5829445169d516e696856325763462a25c34d06920c34a2540378ad600dc1bc54598bf21882a2bc34b069a03ac07882971a21515630092bca897512c1a48d1528a7514c17082e71441514e4f882e3161151461a683490619513e69b834d069234b4a2680b9061e199468a544d8d9e1b74339544b8d9e0d3436e8349287e3444a248d3705463454339830ea89350fc688834d069248a467182a1288f0c3468a544584d63432a21c035288315b40fd543f86960d3414c82970a96005c0fd53db869a0d3c0298216a57f16e49ed442b88564afaa1ec3430d0a209a9b1c6f703be09f49b1543b889a12da96dc7010bd5182e30592daa8731a143525437a67e48ea38ec2750e3950d604d81d3031550ce315863325c94c3e055930e8a8b1c4c2a25431885e0e8aa17c6c90db217aaa16c4270bd950ae27c86830dd6075c9e28b5aa85305ec34b84eca84f02b40578024a84b0cb41ac542382ce1a1419054218cb60b52a0fc6eb09f214caa0ec4f7074e104c8d8541b83d2505e1859416a833143c0c5532b8a2a4caa3a7c74f0d4d505e381927aa82b132c2608c6ca827482425a541185d604fc32282baa81f503c8b5866723c5503e331866b22dd50360a884b6a37b13e44f6517b8d064d92083cf4910da45ec1ef91bc8207041c08181cca81711142925409897e2792a03c50b0a1a13dc5765405887a12baa01c50b0a1a27b2a00c50b0a1a141457053ff83b61bb41778354a7fb108420989b8a7f71b1c2f853f99362106c61353f793a6106c62b4c53a7ee273c20d8c52a7ef109420c89b8a7eb173c05e840ca76f051c9db53f3832e48fa9f8c07f01cd4c8e0f19322a6d31a1c9b453ef8826314a9f6c421083e273a9f5c16909fa4aaa5f3c1d30dd2026c5f353e98136074c2108b5b0ec3483406a464b828e192c0d787a70571055e0f080d70e72055c38c40c5887a12ca061c1670686074c06281850186031c3b0875102c503163ac87550ea21c640628162a7ab4f540ba8296a7cf011410353b98b9e4ee29ead25927aa0a629f2c56f26154f8e0c493e1834e058a9efc11503a206229eec1d7083e2d6a9edc2750bc54f6613a8a9ea7574eac0c453d78b5a4d929eac60b09d94f4e0a482cca7a30fcc9e7c7f510354f360b68129033d49861439260a7970a1c19053c981fa0a5a9e3c15109694f163a786a2a78702940518b84a6cb1bac9b253c18e9e14ca9dfd33f04d14ef61b7836d09d54eee2608c66a77302f413453b78c960ae29dac01d02594ece30d811d1fc54ec63b287f8a75f05d40e6539f860a49ec36486cb273d4eb698b818aa7571d743dd532b82ce1a14995818aa753086c16953a78af24b729d2d3170d451d5e2878756a7470d0c3d98719064204e414282d0a74320bc412539d8412099413186d927394e7e1048269273b070c169539b887a486a9ccc0bd11c94e5e38a8780a72b20bc3e8539380664b9c0125391a5ce020239dc1e30e754e3e07e8132a71b15242aa863aa717481c1894187822e061a406c80d102d1676196859ca7130d5c0c587958eba1f22388c56d0c7501ce0b6816f00e504f60f2807f01bd04ee09e813b051a1e54388432382ce0c8a9c3c16d02de00923f8c80d0fe14e167858f0107863c129c1c6fd0bd54dfe1e390b0a6df19543715339874e4c3e2de83f2a5b7181c3715273a4e60f741e590a6a4e742b41e390c697cf16b405185b925b52f8e3768356979b074c9b98b5a978f1bf49ac4b5b8a1e262e37585328ec7206c422873d102a4a2413d80a30b7249cc430822d01ad0c8e34283228173262c3b18bcd0171262e5f1842d0ec74c3c3b147c390821f0a3b1c76313164dbc99c8bc706762f9c5f1827116b61be40f080b90a1614cc41087cb26fe1f329c0d37d0d924d629bfc2d70b8a17ac36492d126fb082416981c324814dbe9be936f17cd4df619d8762a6df4ce45e381e10a161cea952c0b325d92f8e5f18763083e0cec5f38be30a164ce45e381e326e24a944c55339866a1d8a952cbc703c61bd405c873b0a6609cc4108b5b0f964dbc42c47738dea1dcc9514bb98352) (ReplayFast.packedGroup 6 0xcfc44c87b118fe32943a38caf091612446848c9d0e3a31fc07984a7194215dc65b8c8b0bf610e43fe87db06fa0fac46c8c9b09a229b42658c66996f0d2c1a694728e8f15dc2b086630b2620b441987fb105621a46458747193a129c07985f7087121a62b082a519c51ec643492ff067e088422d8047199a1ec465b8cff1a0a15dc2b086630b2620b43858383094e33dc3a3848519d233ec2fc8846996f011c110845b069a0d24014815d00da1c9c3a4880719de0c44704815d069a0d2465b8d9d25c647f46f9888b0e8e03c46c14cef844200a40ae80ef19bd1ec6666822108b6122c2488d090f6200a4023815d00da1c8438587fb19de37cc25380f3070614ec21c4cef8aee0e0c2538def097e224a3d8c04704421b7468881c5096a0d341a48cff19ee15dc25383830e1620b43d8866b062233aa666c6cf0dba1c7264bc43911531c4c3ee4899823e3444666471d847619ea36bc16b0d0e1c7219fc86925fe192c68886d70d9e06fc36e8f6d2616123433984ed11320cfc6e48dcf1b8a198c688823b1b1a0584449c4f714e9211e2b08593106620ac285861c867f1b3c0df86d709da1b743398d11038a12d44238dfd1be6129c44986cf0dba19cc1a68349067d211e02386cf0dba19cc1108d11038a12d41a683490aee211c6fc84a707061c2c416833f0f630d3c1a48595172630e413987b0908f15dc2b086630b2620b4385884707060fac25388d91bae0e9c44ec4c114e9226636781bf0dae13b436e8673038a12d444c464b847a4f6a076c11f10d24bfc68886d70dc207240df80ed26161234276864b07363462325d2ff091a06fc36b930b09da3db4367834d0dba0d3c1a486730c96085c10c801b0a9e0ee442e83151b360f2c6c8464b9eda4bfc246930b0d9e1b7433981bf0dae13b468881c5096a192c44ccc97194a32bc6508c9d0cc62256253889389ee319a325c2210c9522366c684a71b2d1ec65388c3918ce058437c84f70681192e68881c9036e037c32580c71ab235a46b08d71008e15dc25385610cc61ec41c1464b8d9e1b743398d11038a12d41a68349024e0cfe1888cb6824f271c260893c81db047c43492ff023e34440768cff19ea33bc1cd8c7f004e0604093816119d608eca28418184424aea093c0470aee01b4390870b0706129c67b848b1a0a03be2b0866325e903b608f86e10d9e1b741a7834901da4f6c1cd807f047e17c46ae8de91b2619ec0af866b14aa47a453c40ed8dba047c68881c5096a0d341a480ed192e03bc0af8c8f061a057c11d8c8e81df329401686cf0dba03bc0c18ca1092212146578673193a198c2538a7081df32940db86cf037e1b740778c9d090a122c0cf8caf0ce63472077c45b036e06fc25380f313ca04840cf874509222014657866325c503b60e2802d0dba047c68884b508b60d2c367834d0692057469182211132011c03687210e4e1c2c3a488950c9603ac07780ed0302049c14b823b0cf647f46ba41818d9e0d3436e83490302026c44688a9067e0b5c3d3c67b25a10cfe08f833f113a0ad442388930f4d22a60e481b7069a037c496489d84763672449c0ab035d22360e481b7069e037c494464b8e160d8c016833f069a0d3c1a48121024606040bf80950e1214fc44688a9112622741c080ab05b2192a44ac02d00da1c9c3a480f1112a025409048999a22072436781b70dba372411d867b1b1a037c6ac866b018e24f244ac0f103e20d2c1a6806d0e421c9c3848749112a226414381229a470d341a793569a3b198c4f54d19881a379446c83cb1ba534560ae806c99c717e43cb4c838e120574390806c90d34bfc2088d1110d2320c46c8ce31a131b5c0df848b092213b2641cd090a5e320a688c34d069e34362c2805f043d34262088869038a1b74248848509664934671c4110d9e21a436e867307424f6c03f823f27fa32de65b866b0cce382265bcd9d0cc63692641c411069a320c8ff93db0741320e20881c9036e4fc46fe86cf082221a436e8c83194208fc33d8d9b0cd64ff2641cdfd037e1b5c27786cf08221b842f88d65019a177c4db941d139123661a6834f110b0ecc1da854f0036087a434c6e103920d341a7840d070e0e2410f47978cc611ec310474786960d34084860d053d0c6e17282e3024909569a3812282ab17e40788155051a1e5c07492b7109a4ad4091415585ce0ba4092c123268e188208fc6cf069a1b741a49445023e34340928cb7004e320c1208d150cf647f2092cd2d0dc21b3c1a481251a6617ac2ec8bc4824b34b437086cf1a6617ac2ec8155069a2eac12a8d14823f34a408f831b06760492396cbc504e22d6218dc1551a2a343469986e10d9e0d341a48d2d0bd617645d58bc504ab0b8c5144155996e343469994450dc2072436781b70482320c06f8d2d0bd6031c2ec8988824b32dc6868d3319c6511437081c90d9e06dc0aa8d150482320c06f8d2d0bd6031c2ec8955022a24ea08fcd291a66338ca2b944506961b840e486cf036e0d2419e817d03e607d46848d0d196e07bc043811f024a1cb40aa8d150482320c06f8d2d0bd6031c2ec888507be0f643848d191a46011c1ca8d1c82ab0d2c1a682a1054e51d2092c087013a031c06583df1906348c1cd8d18823f32dc04381ef1a5206dc0df819f1a1a05f4671945706960cfc1a6834f0692047c5a98bb11792)))) (q (q (ReplayFast.packedGroup 6 0x124468385f70cc61d1a144c28928f92256295852d0af215dc672924d19e10a26a3f93e705120f2c44a4db78cc619ac6d34895994e37846db8663112936de36686db0ce52256a3a8dd91b6e14ac2948395112a37026dbc3d71ba936469d883f28a83150429c8d90913b14ac29685790aee0d9668d924d1b550a26a3f93e7194e1b3436d8673290e36b46df86630512523468d889d0af207b4331856106ca13446d88e0d1b6e17d42a5948aa91b36fc331856106ca14ac294852d249a36ac2bb889d09a236c41b792951c1a35f46db85f50a9607c4a45c825105e164ca44c221261922762958529113a319a144cca71b7e11cc04483650db61b34339852b0a5a325401382891a363776926839e851336fc33185610a5614a40f68579045a01142c9882d106a20cc90b87090e5220ac699806d1bba12641b792951c1a35f42fa82890c41521e1ee947ea90b14ac2968d39249a37426dbc52b0a5a0ea462884c11b6d383629585291c1951fe6ed83cd1c0151ee295852d0af215dc695924d1b8d4f9ea3e8f6d27ce51fca3d54838a5614b49268d2b07320114651548181be10baa3fc3cb27cf4f9c6ed547d99fa0f2c679547b878e36ca9f3c3dd1b59492e30180fd0539381e18c92e09bff09049864deb8e161fec21c84370a760e9c1be4ddd899614ac2608c5a9a031ad428f4381809a15ec1c04cd9807204ca653d3e7249637ac66c8ca71bba0f347034ca7a8da381c1f0839b1bfe3404653524b99b20f647034d6b89963142624cc4d09863122680cd6b09263402229c453249600742a8929e9a030574680547980aa4a7aa3bc48b1bf151d62468df2a8af14ac294852d076a0ecc01094538aaa1162a0ecc3318c609cc5c753858d9a1b6c33d4df58d6a148a6e5c603053936de29694529ad750746b594571bd651d49c28db7090a37d425383951b9551d670393851b6e51b46ee83cd19b151b6294852d076a0ecc00a854906f1515e36f86cd082217a4209852d0d7b107c52e40a98d7a14ca053c0a701521c22a29c4bf14bd513e1398a1aa88b13dc53b541d9bfe381c1f08cd8a81b14ac2948deea7e30b5418853a189ee279a9a3c123268e188a6e4cdc909f6143c53b4d7181fa35c2705d27b23f9367e16892d09ad714ac2948d6b1b3e4e845368e0b1bfe13ec27c89e514e6503431793f0a81b1b3429586db0cea4fc65388339144e0bc45274e0b9c164f9e9c28db69c174e846b58d9f0d9a14ac36d84911c1619d43338a70a7434e849f385051bfd4f9e294851f067614829d0c52b14c54b5e96b8532a5674acc090538981e617dc96e538599b20f7c703534f8a5614b4210841313694c4e37a842525464b5e71685e49ad714ac36f86cd1ad617ac5374d6b8a564b5c4fe86df1ad609ec13789372662284a96bc6df0d9a17ac6b5852b0a5a296c36f81cb14de106437a8cd925ae329c11f8269142609cc527832b066a289c19b8a43948627943ab8a72a5af072c29581b900c6037c06389368f871f0c35152b584a60812939c241245146f629585290bea17dc6698e0d81fe1162704c82b106537ce29585291be537f607e92ce9bf318049254df381fe114a6f7c36f25293796158828c99671644659806a9baf333c9268cb897731454211809b03a61ba413e8bb92711374e57084f915b5373e93993849b9346f44f34dc58e0219ea6dec5631b4b19ac11585929b3b08cc3d84d9b8996049a6cbc04d04091cce3a487328e871fec3a14d938da613a26c8c4391b1b00241c14d75915210d26b8c32f053935a634684e89acb154410e4d618c3a16b42c640f58a9e086a042c36701ea02143844d5d8a3e149c6acc17109e1200640087809a6f0af410e4d338af24f9a696c5770b2534a63b6870c9a4701c404d81209a3b0af414d4d198cba5032684c39300aa0e8a66fc20505021e3c3b74cdb8e321f02664c2b31b4132ce13a820490d31b3c1a686dd069219cc188431b996e337c1a5834d052e0a642fa80eb1a1221a40768cdb1966332465d8cbf04a6120c01882a7069a0d3c1a48b4f06362d4a66dcd0919660d2c1a682990bea50fc66d88691992120c1b080ed03da331465d82410b3631ec66b886b0af24c4a434c8690ad215946dc486986960d34434856728e63832688c5f5053121a614288689a130d2c1a693c884ff094c13f4d058cca188267fc06b0fc6164267dc66b0b2533de0af812299eb33d40158027199133d6649802f18f533be2bb859099d709d413e8a0c99d3180497b464b82c2328208fd29306e503b6076864b023d338e395806c991f0d2c1a6898913460a1c4cb464b8c96323a097c19d025d333613e827516ed32bea298b04994b120c9a74ca1808e01b264ec6650171326e063806a991f34441cf4c7f8aaa18da46cc013003a04ca44cc299052e1544446c01d043d21a61a5834d1b7a51cc6bd47b18bb21642076c56f01d91d1e9d085928e3b166c411433f84764a62076c11f1a2207141a586cf069a1b741a7834925fe192c25a80ed042e0864a28803f003a15442b8867b053e217469f8d751b1a3674647871d1b2e22342fd833e8e3b12342458ceb1b4a03c41528869268e222a19fc36308b60e0c3f087dd0e260cfc675848d289e365a19fc1ef06960d3c01480f102ba00445218245142503b608f92ff0c9603b436e8d11038a12d422d86cf0442) (q (ReplayFast.packedGroup 6 0x8fe36686db28f2347c29f8a71047e33f42a08589290a19d444ec2a719392256079846319ed1e5e23786208a7f51e468f8053038e1b6c142853f05a208f410e453fa8f2347c65e85410b1252141528d1f0b1252142b08d1f0bf22254074884d0f2d09562b885790aee14fc6a2947904aa150211fd479047d09562bc85770a7e351412a85711a3e08f498685890a96521415382a519fa345c5384589847a510a29fc5770a6a15c453a853f044208cc2c48541257600a40ae889d06e61f5c3958d13253e356a689c541021a00a495d86cd0a561b6c2948013007e00740fd80690a9615b406084590ce6127c98a453f8aee15e429e853f0ae2344c5388dc31a3e4a7c01f8541005205740788d7f1ac1370e2bc85771a2629c46e18cfd0a5a14ac92680630476375e95d839e9b87095415085409a2729d403185770af215c4366852b0db614a42968dc319fa19ec0b08d130cd629a4a4286031bae49341cf8491112651ea6ebc1c70db6347c169929f003a0a6a6e1d40d14ea018c2bb85790dbe072c36681b90db61504086815d1b865214339866314d2280c24f823b19320e542f88d2501ce4fb26e1c6030af215dca068d8d0a8203cc0ae80290a7a14fc2b8852b0a5a345c926929f1ac200fc6bfc72119ce1c240438d0a9a2f1b7c0e58d1f057a0a6c00e923b043d29c6295852d14e1344e12a82a70a81326668f8c7984764aea63bd4851bf2363244ac2b1057a35fc078828c8dab14ac2968c79249a31da11fcd1f047e014c69b42558af215dc12a8d172909095653a82550aee15e429a853b0ae214ac2948d131b1a0dbc94a86d51bf2122c3008895113a116401880eb003a0dcc984929f0f9e057468f8c991afe03a46e14d1384aa15e4689856b1be6375a8dec4c1179d37ce2a0803d03f608ec0ae82411909375e689856b14ea09542bb85790ae2375c6a28541007a07ec11d80f30052088468f81231ac2379639187449baf09542bb8579072e347c11f92ba9b87379465e4d9f821a1502689c89d14ea150429a853b01e600c498483730f9e1fec260843894eb15dc2bc8d1314ea5212689c47b0a8129d622d85770af237e46c684630512339a12ac5410af215dc67e866b0db61b3433d852b0a5214b40af88b104aa03cc0788d8d252a29c66bf924d1a2509562bb857919fa057c36d86cd0cf619ac2958a71097214a453a85350a764c2444e84f728f633946739485005a09543cb4d8d8a5614b4693924d1b85358694f803f00d93516295852d193249346424d178c221b3436d946899fb14ac2968d8f249a345a673c52b0a5a375a65ec23f260132d690b872098fb1c2c6c64c738e561f82513c52b108f12fc2658a268dab123c6f945418daa0a2465386cd0db632d466e855f108e333c6808ce1237a31cc33986630a8217646604c739a0233846538847199e33cc66986cd0a561b6c3398663094e118462d484799ba329c4238d0119c1211e296852b249a32e4639855f19e6334c1b391bd08c2211c4268c7d0cc6187263ec5290d3606742914c738af2157c6798cd306ce116c24a8ce10cc646f4423882d123b21346b048478af21c7465e483b8e16494241cc1e1241d15062bb8cf319a60d9c295845b094e163448e882d0e161fec2a088228e3b07bc2af871c8dab0a2465386d50d9a14ac296884718e61a6c35b856d245208841988cbd19ba3304925859b0abe176466185b1107220ec90b882f19ce331c67c8cb9249a08f46678c7d0aee367267cc57904a60acc1014ce78abe0cfc1208cb927ce31f2639c847051231cc6738ca70dbe072c366852919aa337434f8ce10ada0cfc91d8cbd0bd6330465c82530bb213e45cb4ce78d9a06e4673856d24f64e1466381c70db618dc3018d9e99cf338466a869f19b931ce1448ca70dbe1b342f58cc118e613dc66a4c738a5231c42ec8cdc908f0a2465a474789ee31ca144cd45108e0a246538cfd19ce166c0f7855f290251d42428cf906ce06043a35481a8da51d61ef8cec9bc3121c6fc4cfd87c233f26d5c22103f5351665388470abe0a24294852d1bc251d46799481290e351444e8db103de166c1b3882524861f6c12883b50766006c2a7929f1b56129c1c19251008e346c64a823d0435522e2d2858ca90f0f7c423548187be33cc6d885f71a0236faa3fd39525d551f634f861ca8eb37841f083df1b654f9e2bc8d9c9bc33784a36849327ce0f8470153e7a8da329c33186db1bc21b3433986d509261adc65386df0bd6072c0dc852d27ce0e6ca4053e7839606e429680e518a6379c6af869f0bb231d2706c61918c5378624b946c908f0a246538d0328ae37dc6f08563108e36ea6f0cca70512340ca2b8df71a9a3834294852d076616644238dbb005e37843e7837307ba11ac7008d011c1d37860f78de0908f14a429683b30a92329c706946d1eda4c2c22d8e0f1c024aec2fb82210cc6211a9d8c25319bd3836295852d0af215dc6e04df5804204b26f0c3670ef2208c97085fb0bee0c646c3924b1c1d36b607e812c99e315bc97f4289851233c46d68ddf00720f1c6dd84931be936b66788de1079a00e46d68df58ade0de26f0c28919e2124c1e68dad87be36b26ecc033260604ca6eac579008a08b41024dc19b9a493469a4d01833a14a424a8df499e712246f94cf199e60f346814ce58a5212446804747912a) (ReplayFast.packedGroup 6 0x4a0c9f154d98a1e2d6c942818ea9af1bac3ab54d5a49a4a4413154d394f231a62608c68a9a32f2c20d8988a99f533ca68892b05be24b2a68c2eb05ee2602a67c99901720b7449e54cd96920bdc58754cba99202e45d582eb14515326a6482f705be28daa64cc0105ba29e2a63d1f922b617648ac54c585de2c3a59ac4131669530e17f8a52a02f016c10e4e43a02e3a541138e42a02f08cc1129016a9834a5c16a54bf88820092a5ecc75099629eaa5dd4ab14f2131c63054b9854a02e2a5bca55296b131c61854b382f60ca2a58c4cb169152be02f821aa923016ca48476b8af237543b58590936f104c4db54ad94a6130461b54ab899613145334e0d8c2e3832a54c4cb142d529e4e794a5899624eaa51c4cb017152862ec9186a93f527c2ef85db1fc9527e7ea85d91fa5527636586d90cf5526e1cc84b4a933014c02882d4a92f4d0c10e5495a4320812a49c7710fbe4942a48c2c30439523e1e683f2a91b067409854899ece3b541528f16a90f15e42c854858386037aa40c7e300d551fe0f4927aa8fb173c21740e78852039aa3dc6cb0db219caa3bc0b301bd4b2611992c8a8eb19cc18b54698162098aa2ad45528d20bc41778a78a8d302e417e8a28a8ab310c5e282f714a550ee0d881bd01bd47068cd91c1078e3da265ac02b008a375465a806aa83317e494353fb83ca037a9f3c0f10a7d32ce02287cf0fae1f4490b872b105e32ca902c1bd240905561538154a78f4b9491d53b38da64fea9d7c59f07710a4e2ac82929b2319546c84d058ac2341267cc22719f14e862b2947c9b3b157c6ce517b89f245ea9c2c1d728312f9e2118be6a6f7144c9d95305a7b64c128f2c2a523c94dc623b8dc29973078465c4ad389f62b4a9a7c56326bd36f62bc8dbca67302ac99c531582d64dea989c1e126e14bfe382927a9a3f053468f4d33845a34ca94ac65528752f8e0ea8be296b7075c5ad486b86c221aa3e6c6f90f99480e2479454885702cc2154d2f8a52480a11fc23f1a5d483e8398253206537ce043859b0499378e23c83729b8715a41b94dc189b60ee2097c039025d36462ac9209004a0e3425a4d8d8cba4f1a6adc5191ab535fe32282b89ac314cc9e783f49ab710f469a4d458dea16b43a793dc9a6b05c42764d2b8db21b4c30793289a4f06ec0d9819e9a4b167c1dd4d2180b2073268fc20f05a5346e0f280af0399345e2bc82049a27182c14e4d0f8a5a02cc0e64d0b86d6161494048ab9156156a67ec9eb02322b7a67bccf719fa2efc08a8a4c99fb047408b8a2099ef277c552811915890ab614382ac99cf171c2ad4cb984ea028c212876125450d0637c8340993b029420e85b707e9326604784e30771321636586d30d6d31de37d867298bb14a49d74c4d89ee4a8a571c5b726252b4e0b48a6494eb075c0c44a7183c2106ca0f4a6583ae062a29fc5f905190ea629f9477075229946728df094cb0ea4053853f04aa129c29581b9038214b46728f6d0a82067c5328ad30826379c1cd8ca302ba2792532ccd5005a072c0dc809b14ca328c1cd8de701ca4d3a532c04702ba0e0c63980688753029c29f81b9038213cc1d484a71eda067c515c50d122b14ac29484f715c50ea6279853f28ee06e40e08cd3051204340cf81830a5224541d48c9e922b0e6c1eb8de28dab51fc1b945bb84f6035a29fc0a706f60e7c2c4823e88a7180c31b44338ada08ec0fd423f997234d411f83cd1a4108fe053836304aa342c0f78cb9051208fc2198d350abe166c229946d0922121469c8d2701e6129c2fb84a98a8a10e2229cd3519720f7c68d443399720a2469584331a360f7465c4433821a34ac0dc81c10a5232e40cf818307ae34941cd8c85075305749d0423f847e0d961b2847908f636fa1b2c463047e116c6fc84791b6108fe2b7845b25fd029e053855f1939029e1b280a7290a150411f8d450d9a1b6c296815d0cc619cc52f8413257628ac1538cfd193208ec1ca8d24814f0d94053845b047e35142a0802904aa14ac296849102ba0ea49268dc708661d1441792bb044208ec2c9866b19f90ea611f8d450a82029c1b2815d0922116c0148d2b08661d1439192bb1a3e08fc6a2854102ba0d94014822100e20e5469280cd18ed0d9664e852d0a560ea4926836506c2029c22d823f1a8a21ac3e8882f04aa3674687443394e204840c18ce6814f33c405383a9847e0e7a053c541047e351412a84531b1a0d9c29f83a9007a029a1d4c541122a52142b6853f08a636341b3823f1a8a09541bc80a786ca21ac3e787d70e9a0d9c5388d4500521b5429585290a5a05745318a5914ca228c09084330952029c41183a302d2075c1d485bb0822364248ac4531b1a150423784531b1a14b4295924d047e351448a82331a1d114e295852908a524561b3866306d629d4308852d0a56493436686db0ce609542c9852d189a14a462e8915047e351412a882d106a208c3ea83a910d63484a368364993b14ac2968dc098ef14ac2968d5b249a343a1b2c52b0a5a0d92538c0f301e232746c6860d14e114fe22d847b08c631da11fc23f0a7d3276295852901d603cc22c8d8c847f14ac296924d0732349411f85df1a1d08fe296852b249a0e5c68d854108f2158c01883730fa220bc11f854704aa52242c84a758a5614a42fb85f91b1a4a54538453f9a3e08fc2a3823d2619))) (q (ReplayFast.packedGroup 6 0x538e37c94e2abd72b341388a9ea41b4834299475b973e09c462340d18eb60342af4c6f12bce27a45238a7b02ce143c34293172709579e13a842513ae282c3ab8a1aabcb281c13a8a28abc709d45b355e1a43656f2aefc2f719d557761398942abb70e146c655d989862e42a91c2fd04e2548aaebc10908ad5756aea95d713620bdc49855d785de0bc449e55d58172261417e892aab9f573c5fa55d384ea2a62ae8cc4504ea2e02a79c25329e5570e4c795c3132d573e13a8b5eab9b1a0c3428a44ab971bac6b055c98c2e18644e153b78f424edaae3c1df18cd57161388b64ab8709cc4b755c1ab8225b2396c72d04fa09d45a955c1931209cc4c255bf92fe09cc4e855bd9b36049c25f8936ab7747a4adac4cb19d52e465c895b512ed2e465c8827504e230da5c8cb7904fa2e42adac9ab04e6271297dca5504e228628f4d5b523d2310c1388b9aa3d347a497d55b5ab6a273aadcca3704ea2822adbca79143209d449e4cebab6e33ac4988273125156de529893b04e2285aadad1e91361550636c954119cd56ce21e8524ab63132c2608b92ab5f03fc24c55ada4f606cc16955ab891a183aaa6c6d30d965532ad4cc750a1e2bbaad2c9d30a1e255aacac6012571564614393aaaafb0a3c19e4cdf809a337a628c07f18a1558e8b58f2907be44eaaafc6f706a9553e120823d05a5534e6e59508a957145c52853f18bb647729bdd21b0621319e37983548e8f142c3a34c5181c61b2c93786d908523144a3f8a13290a12d40f9957d0485314693784292a9e556436986d903e608ec9f8833503d20cdc19592b92876521406f80ad284e560cacf8c5126a212d4259839501fe1104a558c66a6a3557ca694c518a4a104436c8c51096a12cc1ca80ff0882319c26595a498cf149405c937b2b5253da628cc510dde132c5214c5181721bd462884c12ac531466338ae718da4d4462853f1a4de553c36c8a130622363490d81510afa0e349f8927f252e0424aca802528760242521c4bf1486211aab1ca7d13d61d5c5244c6989822b9ca6c8c6c9427284c634955f8996558a634ca1318d25642509d55f099612fc52782731425557eac884c12abd56a62868106ab4f15f41c94fbd878e3ef28bdc5ad22f556966e48106ab3f567c27855a3822a0aa2ad0d5a10bbe176475a55a19d66176c76054f18166102267ed4f119f9567e27784450a4d56760578060aafb017cabe857d06d649fc926921b2086042494b9427004a566e0bb8090ab3303cc3864d719ae237f26cec5771b39565e0f181d703ba277aacad3f103e60a3ca13548583665212ac9c0af029a0182ac8d59114f156262a39588a7e34fc4121537b94d229f49bd89eaab2329541398a18a9e353c408e8a68ab1f1864a8d8a6aa82754eca09558d91b6243c30b8910ab1708ec16a55738c0655caaafcb9304e630e296fd2df0afa0e7a0c7d55f0f2a063aac4c5490ba1306e0b481671835561e3198c84830b0754aaf87950309553e2a9954eaafb1b8436986df0d9655f2ac2c3290679560e2cf83b6ab03180c95c4325820a0c9414b557f850e4edaabed2fd043d55ee2879542aaf312fc5315577897e284aabac49b0946180431b5573a73e127aa5fc36f297d55c62098902aadf0bdc584556d85220c42073c0b300fe039aab5d29705a155a61758b4eaacf01440a94ab5822a046455a5565822e2c2aab1c4bf14dd55862868bf6aa7f1464a9f4d099a120e72aafc1d506a95576224860eaab7045405c55598aa215542e85317a62e4bbaaabc2d1059e053410d5555887e12caa8bc5132a2d554e0dd8136aaa312bc245839eaa9f155c2e852ab82ce4aaaaa6c62b0d6d552e1c284aeaa9310f40b284ecaa8f01fc1215545a52e486aaa1d43d0d0a217c35153aba846059c9d55541870a54ba673c5cb19cd54fe2218d34aa7b082418494dcaa770dbc1b584aea73f0dbc306855a90a30c149cf820910a154e630084b2aa6f0e4c02e82d4aa6b0e4c1cf55338c0218eaa98c6b50c7154be21f84aeaa5b156ca95c43f243554a60f186f90a1649941768858aa4f142c9328858a9c7078ca7155258c32185c59f552385e2281aa90c2ef017153b625a94ed095d547e9e793388fe34c543f89338aa3b0464544551b8c2a185c51255198d0605a4a8bc6a32a2b4c5c0c455138c3602e2a88c6170c2a2c2aa87c4131ac154363d282b8aa1707746b05509a52e127a4d3c413134d541e37c81db0a1649949ff451b8a364d82a6cc11529b15416010801d017d4f0628593c125dd0c7e40c88150f4a1ecc15a8253063d540e0ec811501365362a80c15105a953fe26589268e9f1bc430b850f0e9e2d6aa7ed4ff29fa2ab2a7fc115022e2f4aa7ec11915b953ee2618964a65b4cb429954f9860e19d2a7bc4c715bd2d0e2608b42a9eb011ca328c7300d553cea498d96a9e3045467e54ef83ca343aa76c14b08ad53ae1bd8d8ca9d301ac386c7230e19539e27784e902ea4bdaa71c50d29c5539637c94e3a4ca1f3262cc4c118b15206a408ceea9c348fc0a9520fa41e176c820825320fd44ce8998f2b1e3a0f14790469d8d3a209aa6fcec11d5a0f3471354dd82a20b4a906d20d01a1365e2bd8d96a9b746fc7b283c7232d215e0ea8858834304540b1418d831a06840c7466d8c2e2d6c42b866ca7c7074c2878b5b29b2206440b80c70ea2) (q (ReplayFast.packedGroup 6 0x120c2369162a26f44fc23791369d773aec7188e3708d638fa75dd373090611b475d53739d4e11bc74f536ba16611ec7c246238bee188a992c26f14194bee201927ea543011c022902aa4cb00c424192869e93011c0228ff69c5b1834aeb470d810e1c326cdd3cf261d315ea5b84cb18ad337e20f834098db3f642358fb894eb05a427d8a7486b31bdc1ac4c698c8a0ada632c6f70bc5316e71685e098af1314526418783a2061a628cc5b098229a260fc4cb098a55e2070c1b30386038260cc36b06d20e7a60ac109093d2e1634281670d492b9e2a5829c8d4b5454352413d816204f253bc36f00320da4011812d0935299607f860e948b1f9c40b4a0f96b64a8419149e7818a14924f2c50b0a0a31924dcc1752b3d21b62bd8cde905314cc3dec41f27dd1ea622185268eb7142c29947578b3e0fe41d946c58686191416f82870d8a1ea43de81a79afe069c190474fac0209f4ae846818a2e1ada336c1e10eb5041e7a4810710da0f841ee917e8a6347ec49a40d180160cec0684185a5a244ca068c00b066a20a4628818501a214c4b0392fb0d021a1458886e70eae07849e04531927e5754498893d16221b9c28581e324ca319a068c74f0996076400583351052170c62886d30b661084298866d27860344375850b074a4f44299474f80160cd441485c318a2575426595f2830b0cbc00540d1884214c4a5a80b88017002c19b800b105231442f6841101a2061497d874f03a60cc434081670de21d6e04d850d26490616aea892529c624c2068c8290bda10442e186d90eb626e426580d082b3059c04d818481a30764af593c30172045404d850d01a20b5c96882ef181e059c5fb8a650d724e8c3aa40d18a1a026c08a81d929c6303c0b380c314ca056406849b98662002a3adc8290bda104462895d50996255ca7189b08eaf281c1388a208e9f277c13889d68d0328f41388a0a8cff3c8c0638e8e8cdb26e45c28271184d14c63ad89d28017283c414853115ce29dc60a84210dd607842e185d3001627844eb80a50b8627842d986d9097e13144f289e3280614cc6b0881506f61fbca02933913cd002e37581e10d96088436985b30db2143c5ad88150fde306430b87572856307c0528d6107e60e9400582d705be49ec19581b10366291451782d1252e13c2005c3630a1e2d6c40b884125de1a0433f86bf0e9e1bac25f866d0aee157c677882d0e16208c0058382983f0cac51f4c1996b64dcc1958a1e982b1084af74a7795ce07844148a7d1436108405186f10b8629842d986d9097e13145398a6b28063584299837b102a50143f7933914ed2b9e41485c318a2249449e893f12661bc4209892b0eae0cac49745318996366c50788290b8602e49e185310842305454f85c315ae1bac0ee85b30db21304a7b8ae70a1614cc6b0881506f61fbca02933915d5305608a850f0dd6077436586d90eae2d6c9f1881705ae4a0c93d84c1098e062419581b3183230540628c1a8a63170c9e186cb0172314436c93f70a620b5c16e927b180a0cac0d982d1252e130490d8c6c8a632bcc62b84c1098e14c46368c650136307c182939b0a4a3c9a62bc0b915e6170c62b81dd0b66026c2868c1f1ac253ac6344d9b8996366a9a6d2971a31366e4148c5112ae25f44e995a50b8626e405586eb03ba16cc36c84c71382366c9fe8b5b1ac220541bd87ef280a4ce44e54a0f8da6314441485c3269a16cc9ec86f127f2581c5078a4b13be2884052841b0c2e1d5c5ad942b147a205452887ef02f60fcc1d2936aaa470134103536b897e4dac5274a0faa4609c4ae389d7141e1f2420d881d16b54fe62d98c511052170c9a684cb27b3565c05c92fb2bd61d6c9e181150dd6143c9ec8c2727f235849f1837b25a213046c68c38a7b3143c375811505de063c06593e2a69b5754acb934d1262249449f893310b21f2440e841316b54d3626595f090533144414833523d20cd4ada482998a21b2c36c88292b8a0c1493d832b066e073c0d982d1050a4a5caf0934d2b6e579437895e92bce032c4f48a470eae29ea9a6d34d09964f64577534d899602e408a934d183a56a463a534d84ea1bd42128b730eae2e7a600c513269920a662885b32b8a0cac19b96091802132caf295b9068a1914b0789e9148e29ec14386850dce20a2b07c6ef2bcd578e08a813f05d6030a600d5b72c1e578c600560f83b202e4b07827515de307463a8115050e56a6ad493aaac1f04fc16e8b73153e583608a80c2ac1316ccb04960d127624b4492892b125e24fc37783450c8a0a1c3428829a8461ed4414560d89965822b05c5ad28715826adb80b91332255c4d289d303a2045414395a52755571662895baab875714ae15607943609c452b4c5f8e9a20da0c7c115031d140628a85010a22317ab02c5df0bb6478aaffd5592b1218ea666cccd2bfe30bab01c1db03a2252ab00d5d104e22e72affc271171557f60e895fb822a5642afbd5f7135157e68ac866322b957de4df827312e956feadf89b2ab9f210435055c5ab9e09f4ae255f5883e26baaf9c9b113a64ff4a93c1e30df2549aaf8c9b113a656940f186f910b21f2440e93fd0a6557be19a89eb2bdb02e4375875729b30cac52454b583ba1baca83850b16fe309c29988150fde4ce461f817109de1464a5a4c1f83ba02e408a94d9180a04fc061832b183d) (ReplayFast.packedGroup 6 0x97e19b8a6b0f0e097c0f4833513c60cac93a8a41144a587c534425f84be1ee619b8a6a84bf097c53387b90f0e1ba4195960b14811ee619a89e310ce20749ee4787866a14544f1425f8e0a51fc16b8a33066a278c1958a41144a0c8c0d382870f6e1ee453487a50f0e506c4fd825f142244dc20894d684bf07fc15a82b7035a1b0c12f51378b8a2152701c5470aa218f262dc42518b64a8a557c27b03fe028c2dc8861155e035a700c3070ca619ea6f8d1372745379e2a78555053a555a6edd5111625371e1eb83d51e7536e61e9926c9b6b36d41e983df239936d68cb83d9230936ce36c916305a536a6a7081cc9b030f441e74d7b8ace158c2b491e29aab0beca614d47a43647fa6a1cd8d25be52ba694c701061219ea67ac65305a1326e99485ea992734a41024b6599260c6c6bd8d551a8e36e41a586e10d9e0d341a78db50bd617645b88b65050e2d62649cd5501da36cc6a18db91aaa351c6f987810e5203b46c08c9319ea011464d4d819a8636e46aa8d471be61dec3b680ed1b2e36a43c68db50bb236041404db3844e36d26d7c2b31411360606583991b5d351e07682531a850f3e1b8887107a60f3c7b14cd58af20acc1158593105a485c074820700120a32651ce0119460f6466a4ca39bce371c6518db30a8200c465382550ac60d841b987cf1b02571470196731a8e1c747004d81994636cc294852d1b02020c1da8ddb078a38026e3c541194636cc22d847708da37c47014d81994636cc2a080311b020d840f68709290601346e3567983de021c3844df985ba570a6f8cdf91be159de6f2806c9acf031ca404ca38a820e6c6518ca7072a371c36f86cd0a5a359c2f5842e9acf00a40608d6729023802b3ac4a728c9360607980f11b0159ce2fc85f71b033604a068df0ace3107cb1b566f925a24bc143892aacdb03cc237966b8bee10eaa4ad495049959a63bc824caccf28045468115161d069e16f82870d0a185c0d3879905551e8638285ea834f1e843d981a6accb06cc93d56638ca212bab30c6310c52156ab2fc34f0b9a1b8ab28c601091618d20bcc1792ca15976328965b8e0619eab2cc4110739595e2aa863ca75b4eb435153a5836a4bfa600c5272851063e177818e8f2719443c945138a264e946005655870a5932b29c03b06f159460ba80249beb00546fa564f887a54bca0284b10da219640dd92090ab60ec4278564d896212bc0e186d90819592e34684f0a69305ec9a456498d1e1a4c2ad437f91520dfab23c6fd0bdd59161288d0cac87003404e4d05854e3412b20c5c32b7158fe3809612a57b122495e563d81fe0092b1dc66b0b2d58e6013806aac6f1bd429955c78156571ab1ad30d2c67151c9b354e583c65392073c1e901cd58c6313862d19cd58be1a686530dc558b632086d9057607f4134562b8b8a56e28f5d1eb043d58a632c84b4ac4f182c14c4919ac4e2464491861911cd589ea8989170c2e2382a89c6152a25589628a84ff1555431e86f90c7079a3c2ab11c6090c0a1b8ab10c0b52475587e34283230e3e4bbab0ec5ff0bfa1b8ab0dc56d0c795866094812b267d585e327864d0ab550960ef9424ac2b1974a6056138ca219caa12d42501ad0d6613e8358ac231c0ca3f46898d1a1a243688c770c5e18b4a76838b2501583e3178c76ac131bec35b55f78c4e31da227c651096901c622784f080df01c4000806e95f32be457f896704e22cb2666cccd2bed581e2c086e2ac0302ac2f15525aa4a5802ae0c24125751cb639695c095f32be413e827312b52be657c827512c1580e012933f00a609a2b00c0b9167a186c5a64785965e25a413e8b488bc716e42f1878504b9571e2de930f2b8e0972af9d42501a94ff69fe9198a7ef4fdc85690e109063e3aaf8c41d26c51f0e37687c327fd57ae2d083b2abd339cc1e48e6cabcf551482154c182a2363490d92df2981579684a909f07b6428a4e5c68d2bae272c2658938abc31b1c3688672abaf1b443558c76aba31b4c36385eaab8f1fdc3c455c58752329aadcc7010be1520602385d90abe08cca4052d78dea075c96b55b794fe2a341398a86ab5303cc07890f89e630dac79855a58dea1bac622559f8a1213d45645579960209cc5974de38052378a5f3c27517cd55560ec9602aa7f1954aaa553d8ca654f2a97c6552a5d4de62de9378a6e300ac9b854dd8d1e54fa28dc68d0a3552be32e94dca5bf1614a57529582964a5209dc13f02753d1660c92de9e6315f42ad43bd9e8a0ef41e883d9077e3cc2a8ad5152af20f441ec8f1caaf33c8c1ef9134aa2b456c89e83d31e5553de26d8756a96f199c33590e4a6d712b422c533da6d611dc23c8f94a2ff167c1d943bd877a0f041e9917e877b3cec1de8f4c918f231c99e8479296b117c7ee5419958a13ec61647538ea60d4a8b1c05322c5500e0dd84eca7fb476c2368fe6a7f300bca0c4b35883e2cd29fbd3f71f2a11f47c253f7890211fc85953ef84d609e45c553e38162037a9ecd3d914ce29be25c8a6ea7b3131c62c52798dea49e42f153d1890a33c27f9ca0113ee09cc4f74b439686280c25f89fc9687132c5a1484b90960d62733ce67214208b47f945d19c4e08ac70943fd8afa0ff42e84c65a682212e4258c64a7832bec594827316754e8e7d28fb308d63eaa9b9c15d01dd458e2bf821a996b08b465a5137a26e))))) (q (q (q (ReplayFast.packedGroup 6 0x39fc1f0837f002a00b42b7912702ba29aa1bfccf1005a0f641f0837f0a9212a488084850916446c895815d072a348c8835101a202444488983952209444e8809111095200b4891908d9ace4232888c4a919e20f8488888028a8705740798367005a150a401c15d01e60d9c22d802d072a44342a1c047094e200c2a1853b07061f843a6872b002204840498068a21b441c248910ca22312a40ae8cf108b600b42b285f7072a200c8848663024a0a9c95d90eb044208ec843900b0bb21dac129905890070574079802d008e129c21c931110054406254806306fe15542a48cf108b600b41b483d907c2446c88c8491223e416c2b2815d223a198c09282a7257643b411d908b240217b4071900d1d0b031c2ec825312f5394e1b38047094e0044401843889530dfc2cc8cf108b60f641f08e7f092212147298e812232447c1cb836701e615942fb911d22064a3c2544e5399e20f841ec837f1cfe1214248859908b60e6c7418e8906ce03cc2b285f7072a394c73e81ef1d0e12a62538577095139fe88d839b1d090dfe67883d9079a0f841bf9163073639fc74284851d0539fe1f083cd07b20dfc8b1936f19e200b473f8491090a4444892815d076e0fdc882803d14d6448a73fc3e1079a0f641bf916326de33c48899121076e122c9b683f7220e05740168d23807a449c535cdab01dd0dfe678845b07b20f341f080f314d6444c88d83b9076e0e6c26783eb07ee3a148838047094e0dfa535c0f319e2116c1ec83cd0922348c880839b072a3a2473f8e871cfa17dc1db8577094e0fac5358438a2033a04887911f072e0ee41db911d2206133c1f58577094e29acb354d2399e21244079845b005a0f641e69101221e348c88f510199e21244079845b079a0f8488091170bee03cc2539115087222a4a325101872a33c422d849101e600b41e69101221a348e1dc815d099e59ac40192bb0e9a1cac1108d22a22f011c88b83b9076e129c26783eb06ff0dfc21b536f86ea33c2535ca6b0ff94db688b8dc122554d362b5863ca6231d343958121013601a28bdc395220d458e88d910f1b82446288ac395224e44548848dc1076e0ee4023912307d6133c07984a706fe10ea535c7db06f922be30088a589b6115a451c20904d10cb619680d28d4f185c353418b82ce062a42fd34d208521562a49656901f09f44c347f58fea25ac13e8b308feb09e413d89b28f731244a984787892e04c23b4c2531be519262488cf08c8f094c6ea453f89b6480a100c0e903da17e407888230e12080429f41a58c92191c53c81a5127a09f452a8339065627ac524931102ce143493e46bf8a564dba323cbc7034b069453e864714aa192449e827714061afc4f5850f0ed202f452f841b26da539235fc1a50d7e06d491d46bf8c8e2954324893d04ee280c0f18a7d0dd61da405e8a5f08361ee429988210f961e1c10486be8f7306f445884f30a0e067cb0c8a688f0f06941324769834a48ea343c2a3017119260d293308c8f069432393311279191e53e86eb03c20cac52486850c8e205440b87b32506210419a89eb0a1e059ca11818929721a8a323c1a50c8e29f42878b5b2546104442a8a788c8f0cd44f545118a224aaa191c27d083a31920d2c64714fa0c8c2e28a790b9e297c20c87872bde29520b5c3a70d0e05ac98a8245101e06943fa83f28c8f191c4f5832306721e1c52a464783ae0c8c2e28a790b9e297c20c86f50a1a14cc41087cb066e4d0452a4323864629f43dc885e8647171453c85cf14be106445189eb064624f413e95ed14a90c8e45189eb0b8a29e42e78a5f08320c8c50187691492535c05c43238b8a29e42e78a5f0832228c4f5946916b620843e5881710824a0c40a81d70dea16cc12888af041228e41918a4906561afc52a43238f66143c3428167064650f4a1c9267270a191c32492429147171453c85cf14be106437a833514aa078c13c87b90a66280ca72882105ae1f2c9ce86be90bf171453c885f13d60ce452a827d04f224f409e8a0290bf173c52f85c514f2106437a81d70a6620843e585c514f20cdc52a80b904f2557c8fe8a03101b0b5c9ce47878b9e297c2e28a79083216cc0f1873b18ca171453c85ad0f0e29f23dcc7870a1629f23c3c4f311623214a19833b14d214244f547698656295413c827714f22f5449e46bf86a24b4442c46bd8946370424f41258bee03cc092466d94fa14544f54613892216a62b5837881b300ccb1e40d381a6069406c44d9868a04fc3b24321883e45ea15bc4130d790ad630985a90d41097e05295f0848f0c5c16942458a66203426c41a38d7e0c820a2c4ab073d050e210866c82370cdc5358145066a278c512811b126a1084a6b411b866a278c0f4811b14d20cdc535878702864bfc533951b1a89050e0a1833714d6046c5348305144a28cc0d38145865629020a1c14324de299a0a1c9fb0286284408d8a690b1609bc0a18a110b720cdc5358787066a278c20f92d68287046c534833714d61b9c3c380b124760cac512951b0b6629040d395431466190c5318d8d24ae0e64953411b8f722894a0d89fb0e06097c0f4833513c622944518787065649d493d8a4114660b5c0b38685050e0c843db87b30f4a217c89b8a6717aa284412281ff048e0adc15a86bb0c8e19240d181450286499c3b493ab0236004289bc6e92c15) (ReplayFast.packedGroup 6 0x403622d822708c211ec8c594491f75402e2b69233044e4092804c45b08ee402422f8479207a51247ba500988b6089c804845f026603fc8ed500988f23f9a7d0c4db0a493e7e1b582652732098c73f86d92b4e113499f4f9da7de2ddc1378c2e9f373e6c136826b13513e6e5bb827712e93e6629385251d13136c24f4e87a816149a742ca0d09822de25c9cb9309822862741c9b90a493a0624a948c9cff15549004e7d86d60e2ca96485b90b639f4136826b135d39f64bd827716f939ee05980ad076d11361b5838b029612cc226855a9b4b17140684d7d84a24b7a526c11b149935e61d792349aeb4b7c8ff9399208649326b3c4cb13e12b96867866321a50fd61cc83f50bda2f121fac3f5261a15b4535867915ca28821faca2107ea13041c28bc09a8f170cad34d23898e288266ac6510cf532663688c7694e3434c23b90a887eb29c41fa8a2094e30dec0318bbd14d60e6403f8a21130a077420d8a71193213045e04c99814a106c0ee92cd0ca254f46e2867b17462f1437286fb0b6e32746b08bc90ff213cc27c850709b22f0caa48bbe94e326140528b5326f21fe43a080d70e5a371436c95b88fe702c413443f5a9460b5c0ee837b00c62ef41848ba3027e13042638bc1177e1944b07839900fe2f244c286eb08360fd43f987ef0ea220540b18a710a662d6c0868bc309e62a9469380c487eb029464e83f5178a16ccadc4bad8ca212ca572cbad061920c651094a310622f145108ae5175b077437a86530982131c5e08bbf02a212cc6c6939b0f2610c41bd8bc3177a583c20c85b71792507c27c8683102a358440581a909ad2b9603f93010a8e01fc9864831906229ae05c84cb144120c6216962a8f075984b0947358bf20a8c66a437f8cba54021bec4db1c59096634a832882af09640ab837f07be1cd4874823b06f91cd61bf83df0e6a421239bc5791b491cd61ef837f02ae20dc11090fd0abe1764b1d425986fe0f7c87e83df06fe055c110872b04b239ec84280c71ace01bc8048161106109660ab83df06fe43f411e8bac82af0dfc1ef83d921ee29ac73d839921e643f40ab90f904b240242af800f0b1243fa1bed00904b30f7c1bf8ae521f9055e1ef837f21fa0f6487b8a6b1cf60e64879857706c61cd46bc8b651afa0f8487d83cd21ea136c30e9057020607bc043878d21fe198c69181650376023c64c83b50aaa0fac95e845708b23e5c22d84a51b1a00b41be93190fc21f7480487830e6e201c6b3804d1be613340088259021e055c04e4d2386fe0f7c1e690f507c243ec6be8b650e6a0f6487b84db14d639ec9738d2307720ecc00a84290101348e1ef837f16ca1cd45358e7b1afa0f3487a83d921ee0f8487d84db0c3a040c1cc90fd0a9e155422c8d8d26022eb68048ae59ace4212535c73507be0f641bf90f716ca35f41f090fb079a43d40318a6b21f2136c30e8103073e0fdc1da83b3011e15549b581cc94d70f7c1bf90fd1a460dfc1ef8a6b21fe0d9c218802721fa0f6487b83cd21ea0fdc82b8ae503de021c804822d008a351c38495a91759351e390806d02ba2eb69148f9694d70d9c21883df06fe43f42af83d921ee0f3487a85f714d643cc1fb90570cc62b948048579045a1c7491b4ae59a8e4932535c3df06fe29ac87e483d9aea51922a1c4630a851cd61bf83df210a0f6487b81b5079a43d487e8d6720121cd42168427175a20f473f924d1a1a08ec821483da6864b7c10d839f0a9e39f41db473586fe0f7c84290fd1ace40242ec855f07c243ec1ec90f7039e0f3487a8ae5044239fc1cc8e7b20ae031c39a963b106308ec87447358b36021c013882d106a20c43bc87290e6a20f4a37806f013a16c40ae93aa9cff08f41cf4d6786fe0f7c2ec855f044e15e42c8882d0ef21da482b4ae5a10a06cc9a18d67073203748798e7f09b643e425884a7138a2d0404d827715ca079c61b4e7f81ea39f600a80809acf43f48428e7b073e1d7c063823307ee493496f8967243653dc998478d890e22ba140c77b0f1a0a02691d0f314d72474842458f8fc6164a101c2270bb215e42af876904a61dec3b6882f0f1a080c2c782e504fd03d61dc880301e924760138d6689c3168427083b890074e641da461d811a0fec1da44a989c257aa1bfc4a906fe0f8430e8fa11f3e157c4018f9d001e19247d1480386fe0f849e88f9e8c3b12a41f08f6d27ca44ac8938565001e44841c1c48d19e1003e253857706c6198c23085f7123a003c00483830fba1c2c3ed882b105a2094a45861c89530dfc1f084a9072a3e649f2910689530f641f0837f22364f947cd437f87b212a41bf911d072a44221bfc3e107b233c41bf84a9100603cc1b3808308b600b42af8a6b07360e5473e910d02ba198c0929059054e07bc95d90eb044208ec843900b0af201141298c9294d7157c1f083cd07b233c41bf84a91006116c016911b221e440c248808d072e447c82d8e810cc6057409282a7257643b411d908b0bda038c80682631d09200e401848522f6446a401d105072a4462254ccf108b600b41ec84a9090a200c5358d2322320e6c8468e829a4703cc48ec5f70aee1594253866308721ff43fd882f123929ae8918543223a0e6c743480399e212a4242849108b60f6488f91250a860e6c74444a999e20f641f0911b095244ac2458e7f10064482254c3e107b2)) (q (ReplayFast.packedGroup 6 0x88e8c285db232d039621294d680171c0c7004005873217b4201800500fe002c072947f0e064a9c96f822329620f3a072c00b000a100c1cc85ed072e039452983cf04d6088c50b8bdb13d207540fe806314521624176867914f2503c63387c526b608e4331913f07a24572072c00b000a100c1cc85ed01ca0e641cb951481cb01fc986856d0cf2533411182f905e620c496f400b800a01fc2018399298e002c33c901f017203941fa82f305de2cba072c0b900fe00d41cc836b03d251fc36480e5254e02b496f937704462c6c16e8a0287eb295413c8a028017001403f9442800b100c01a83990bda015467c823d000a002c4cb94c717ea4b4433c856d1b5e0fd47cf95c29b5f00d42018399132e531c0058cf900aa08f40028bf525a219e42b685ed1f3e33aa5fad4c7004217b41b594af17ea4ddc07e8581293e0e4c0af93b919d52ffe8f495d919d5265e67c83990bda265c005823d000a4d445ff86d904ca265c00583990bda56ea5ffc14b096611045ff836b03ea39fc2264bffa3d233ac2648ccc932f002c67c823d000a100c01a839900aa19e44cb814b175a194430084410cf61becb0d4b9394520b6452943f585ba0b8c1fa49978bda19e42b68f9f0bbb33ac2608b90801733e411e840300aa0e5c1cc8035000a002c2ee9514932715b419b86368bbb17b44cb85dd0bda13046f487031c0219ec3288bd905ba2ffa2eec5ed145237a40f08679282e18440f389e906560cdc5238a7b0d0a059ca6b850f0dd6032c9d6400b86d6531c0058679259a505c38186110ada079c700867b06560cdc32086d90b021944b0b864d1f3e0e4c2d18299075a14942ee8dc9172659bc896911a8bbb177416e89931727108c43849938982264a2eecb9304ea16e49078983131a25142ee957a972713045ab4127899655da005c33703ea531c1a483351f3e002c6d786c90db6049c80f961d0c6d049e80494af172609d409350098172533c13a90089b5f531c010836b26ee533c13a8daf0172402650c8b6785ba2d9a6d7c275298e407c33584532012032c819911d099636ba67cc03519f1407ea63866b281e199c2ed91cea02b09dc58747858f0a405413d8279136140564e782771885402e8ff82688807015401a8241080602027bcc9bf167609dc6174d1784f609f459444038806403412083991a2e47fc16292a726621b2ca3a4f19951e132c4ea4d17a8d2100e120930d048200d402a840301011016580827512d1100e2a3824125be00140108223201a00d41cc85ed072e01541b584031fe60c3418b8d17069a481c32995b720160b5408484c7093e2cec5858115293d100e02a824125be00148068399072e0d7419b81e90a8e0cac2028403072636d6328865d0625101620280e503ca07a419e44038692151c94f8021002e17b41b58673271636d42028c5d255a1b8c20183bc880b10141de4db58a8e4a7c2a585490726562425986e308961a6268bc32f04824c342a3900d073217b411180551a2e1b24365826515f24a9418694c10725345e02a83991a2e4a9418b830d072619743394d17800a005c67cc05501012fd6010801726e92eae5d58a3705de2fd257fcfbf08e63ee2457c6b52c350f3e03f8a00800b0f3c68b83d1000915762c08651072500162ae8399115e00143358663202a403481b4005915e15741e785d91a2e158c1cc82230af2164441680050ef2485c126866b0cc611e47bc907524e6417a457c55d079e17641118d170ac6165c0028399072e117c45783bd07be21c43c68f50915f345c2ae83cf0bb2088c2b18597000a11dc41692170ef20e6481b824d20e9001641a87d5105a485c1e7855d1a2e158c111839907be0dcc936800504a63bd21e7c55d1a2e158c111839915fe40d42bc88af19f20f3c2c94cf98cd6198ca63900d23a122be2ae839915fe40d42bc8d170ac6088c2c883cf906a1f542b18f57005e0f1c1b991b5079e116c22f8477238a22bc8e84aff9a2e2bfc1e98eea95ff15742ef836b00aa00d40128d17073217b4111839707a6158c2bc8591106a1f544169217077a0f3c0468efb04c6094c57f800504820dcc795845b08be33e47af837d1e31345e1cb901f20d20e5c80f902304a615741cc91870bbe17b4111836b006a3cec0658db515fe01fc4bd424d84a6166c68b80070499407e2ae8223203e0e641cb805506d600d401285d90abe15e42c8882d0ef24094799876920c9409604185d90abe15e42c8882d0ef240941ec8ef104a60932812c59b07b23bc280fc399072e407c80e500d8482510a804cf650bb63d526dccee904a63be26dad33f04c515761cc83971b7236d42ae8f549bf337e46754de9a99652bc9a849979276262416e82f705de265c4e789af0ca6596a6dccdb51ec915766da83d11e71088e1cc90250446089c9368223044e40941cc855d1b723baa2aec3d12049088e8128399044641041e8903284470e6481e8de904464564110930d239a40942ae8547072e402401a80550102402c7e9803106e61f3c3bc8f550ed241ca805c36b201603fc07d80f901fa4034189831706fe07a46878392a07b40941e883d31ec940961cc8397204a089c6da8f38a04b0e5c1cc901d2046407e1ec8ee0a01b2eb41c98d0f03d20c3432982d4a0174b3ca1392eca01300d4110845b261a15b4804900b201a4cec2309449203d) (q (ReplayFast.packedGroup 6 0x23da05ec01f119a0dac1b68be7110202a621494f0803f02a409e8147003e236c0a380a9027a007c05e8903053e10645ea890c853f02a409e8147003e22e41b7836d053e4d24485816912221a0c37581d7222e2414281932d28560434308931c853f02a409e8147003e23dc48888b9017a55c4a6b401f83d2007c2a9829f282e49d410e9468853f0064011812d0ab20cac14e854d06d20dbc31b829f0172230449188fd1162074408a87bb11e60a1cafd8f9709e612842ac854d0c6e0dbc48c94b5122d0a7e00c8023025a0a7c289851b11761324444451b923215642a686370656146c47c84c91135146e2ac802306560a743dd851b11d622ca28dc16703a204547d1828711de23d434286e7222d144e2ac854d0c6e0064011812d26390a7e2ac854d0c6e0064011812d065622d447388d711221a143738167263a074447389190a2623820a3c337028d06be10481fa828f0da41b683bd017a240c209813d11721434054833111ee075c216890d0b6e1bd4b388817250605ac48586350a2e241495588da827b02a405e836d066a240c5ed832f11ee04f428d890b220e13cc98a880b102a10b4486889f03ba59c209ec0a9066a04f44858911028e243437480bd120616dc19788f717b6104488384f302d504f6054833503ca02c41a783690aa60db41b785291ab205c40e686d3027a09a4a4892cd10c644ca0a3c0a9085a2f6a054c0a9220e051c14f8335035e21cc185887e90e721cc43b88bf116a13cc95188190f4a21f4a0b887f9182132c444487d836a222409f82dd099658b4b2d88c090ef171419a888909964b6c46045bb83b2019c2dd429f828e0a7c05444b78e7a206c29943ed858a08721a2c1e7282d0a7e2a6829f00320d1214fc335116d051e054910710e613cc05e836b06de074c43b832b028e0a7c1f687bb11da235447480a5022a0d0c0b3868503121d543ae871910ce04e40a092ef11e223cc32884b68eb3130c05c43ed8a9a006447a834590a207ea14fc147065621cc05e80230ab20ac414f817d068a0fb447f4345827e074c279834511ae045416e8759013606323acc7590ea2058c0318c18868b04fc1a281d309e6059cafd88dd014a1c643aa9434828f21cc05e8147014a22820a3c873028e225c3ddc851035f153400c81fa828f0cac0a381671135051e195834503a622cc44d8147035e1eeca1182871121051e2ac854d0aae154c1b5836f0272051c25888aa90ef02a437f9359222921ce4398615110d21ce19a887703ae02f444184f30dea1064299881725060cac43f887302ce4f7c43e48eb834e225a461c5590a9a0da41b7863709311f961e291b08c6b0db41b78d688c2b1c149ac43ed91ce0a1c4618023003222cc096813f022a0b740618f80815302a42e291148153220405e8903082e15642a6836906d60db41b781e1220e13cc88e890b269223dc05487e512221bac3428533102e4a0c42088eb07da2424487911f1172146448286350c2a1a841e29174a23f026c0c549098fd64452475d10709e6220405e8903082e07843f289110dd614cc40a836f06da4474485934911ee4454a1e8643121e1fae38093588c870dac1b786450c8623ac68c89088fcb0dbc1b6911d12164d2447b8529220e13cc44080bd1206105c88a834f0dfa34bc346851711721b8c482809b02ce1f9448786f117ee045c44f47e58ca212e448440a9a23a242c88384f31102078405e8903082e02941b6836f01521fac1f287e50dd6447a3f2c881017a240c20b910709e607843f5911d12164454299881725061f9288fc9110a2e241422f8f468fcb0dbc1b6934911ee13cc0c587e48fd7220488e890b222a0db41b7809b0fcb22e46ac86c726b102a63f287eb0fde206c05483f2a23b02f4481910709e622040f08417222a029488f8533223a205288fc6e526b1447605e8903074e1fbc40583f3262a1b0447b9277065e22e288cd1091215445e08e861b2a2d445605e836906da10bc1de511389622422888d10d121120e604d8838817b173c05e510f91ee1a0c9a4890a817b0dac1b680bd081d4436328953a880f170c203510982e24ef2883c36906da041a882c4cb0982441448b865112254416260953b1225440e05e9238a203372c94b8105026d43fe183865305a206cc93a50fd8a8e154464d44518c12114287dcfe122520a948f050f9883e16b493c44e58dc6139454249e793ce149a87bc1e924e92a16b11845695072a1454881a7150543d60eb84fb2659381670283df19ad43ceabc8b4895b713dc286850515b543b6339900d0cf543ae28781d726c942362858505167d41a68348b08a10f0bbc16e8b14a0d32c3c1398af48b7b02ac2de950ea0bf2c244ae827115e9416e26589f4a0af27bc13a8926a02b415c80a4bf597ea09ec13c8930a0b3180431e5015978a40544c45057a0ae261413d8b08a0af09e413e895ca07b53ec493502593a209dc622502384f226a2700c4c51c01407ea7e89e9023a28a2633cc671401402652b84c118753e7e37d867a9c0327ec2658b3c9bd34ee4ac1826498ff152463f4daf8b924cc26bcc95504e22a7267cc37f1757042490d4b9397562e4c17182dd1789319e49d827714a52fd649389f704fa28024cbc4411063052c5d644038cf61bec31e43f5816e35e21e7c6270c5a156a11cc4211311088e11185df2941) (ReplayFast.packedGroup 6 0x1ca47dc0192a8123e600c8ce691ef006469548f5803250ca479c019286d23c600c942691df00649e348ed80324b92475c019272523a600c932891cf006490048e38032494a470c0192501237600c920691b7006490247c180324822012c0190049156e00c855a83471f143e087a50f66068a46bc80322fe588246ac8470171182630484dd08b1233619a812c91870cbc09648b3826e0cf242dc6511b89144e0df85128cfb152c459447388e6216a27fc4ff0cf923062088d808d031a34340428f82e60a3a451c5c511450d660ef8358917f08f4b1a407182ea01c245ec64d2bed171e37c95a487eb171c1fa48bb80324cfa45cc6f1148522de0eb932c916b078490648b38aa255ca458c5032a3104ee0f8813a831f076c0c748af8842540a149c657052522b69cc94d48aaf10842ab425da6464a2c12e45a58b4a208a3b0c7610a6522ae0b39116914f098c36581b524f522860b38142913f143c39d432383be0c8a0c4c5030311226e2878d44912f107c448c50d0e750ae616782cd0d9259920b1c1d900ce058a0d1c1a3057122262a98679110f194c186428f851e0ca20aac0310ad20552441c62f193121f6018887c90ff193c2c3487da5660dca431c4212a51216e23b84612311209e239847108ba463a3dbc1d70a1a108404d920c8f37216c57c46ff89e213ac34685268d433c1485383df2191190e7bc8d172046258a320cbf518cd18d621184151265156600c86290c624f1a2abc5050681154e380867286df194c169436da3823d3c8c083cd1e7902a620980a882d713dc209816a86d748bc6964369822a29d219cc6ff28fd0cce0f293e282730bcc17f80b8804702c4451401fab9e205a00cc02306d200641b7836d06661a8424d810d025a0dbc1b68369003e0ccc350849b221a04e44614333803e44344134139803e44341b5836f1a320db40118369003204cc24c83330c2204e419c92d082730dac1b7801f096254ec09c8641221a34642ab88f3017223f414385530571155e1b5836f003e12c409c8d190996225c448889b050e35fc2a9c7a30f360ab22a6d50d0f6d146e8f38fb908c64622191c5b70645101e22e8fb6803f0db41b4836b06de101c24c86110a3613044318a770c5e4424459863509f21bac19a801f03c6190c433881d2cb214ca28dc36d06de0da420384990c2215642a685570aa622ac265891f14ee18bc884892111c6246c27c851a90c712fc4314873a12a42641e290a290c713044584827898e21fa203c5590a9a155c2a98863104d0db61b688730d410db6441910d080e4c74308862f06da13cc2ac854d0aae154c47188ab124221f445e85190a370cd428d801e91071564203931d0d6a4ae2440c4cf0a4921ce2ac802306d20dbc09788af118d1eee376942486db0da41b5836f10e622041b683cd0f763cd2439c36b06de220c43983c71ebe129c7a147bb894e3cba1b6c36906d60db41b787ba91030f7c1e2888091070da41b5836f231a129c8b9488186d60db41b78f3f094e3d1a43fc4c5116121f60ee86eb09e60db41b781152a32246c9a488fb02ce1a14a6b8b8507b24eb23cad3df0f2a4ffa43dd3490a4921de2dc927890e70dac1b6836f2372129c8cf486389721a82413c913098e22aa3ddd179094e45c236bc09b197119f61d3867c8d434414453418983aa05a40c446438d061bb43514635898222b228dc5590a9a155c2a988ab1236248434187c2880f0674203451383821b8a21dc653059d10b690b80bc885719e405c440780460064096400d801a10ea14fc49f0d6a126a0a3c6531a5104f636886c70ced02f62bd9522815313dc3f8401f827a007c1b5836d0151007e00f890b017a244420381bb0c6a145c482836b06de12e4889401faae2240c05e8911003e233427b829e827b04f44868881003e233488384f31972220405e891106de10ac4858d2f028d10ae440842b099e007c466813d121a220405e89110a421b5c19988f6885702f4488851d028f026c45c413d828e04f2203c36d06de592a0a3c8810a26441c27980bd1222007c466814712160a7e3f8833111ed051e05e891100460da41b78517120a1ad409788c6827b101c48140bd817a22e428d8643027a441c0a38519120a186c46d4147828e0dac350842d120610ac14f442d828e0a7c485851b003e23341b4836d085a0ef2350c90b0a36190c375801f119a22040f08533102a1fbc350933912051a86203829f028d101e21384068c8702f445c84f309f2446228dc36b06da1044289888129e255c2289c411084a106c4868407120504f60a3813d053f16b4486413d8dd604f41b4836d077a4f1414f442daa3e0a7a0a3c147121a10b420884072ae110b62168512880f0dac1b684068a270da41b5839c885b1a6c2858147121a1bac09e829f102e2104350889f0a26563214fc50b0dd614cc0f0842d1101051e88384f3028e0a7c00f88cd0b721bac09e8347113e0774b1b8815104e190c48785138982444214fc36b06da104420c94f11205051e00f88cd0b72174c440887b03c2109493c413d86da0dbc342910e817b0dac09e8147017a10ac486414783ae1bac28a801f119a0db41b789032ae214cc40a88170fde4a0c4209339261e242c9a488f703160f34a1c413d83ae1bac28a817d0d360da41b6836f1102108408385330a4a205c9a49283223e)))) (q (q (ReplayFast.packedGroup 6 0x70465181b919ca1c3e65685290a8208846b98ca7191233440e386cd0a561b6c33991fb0cc61c3c4914cad998214a40e586df047609a411f8ca7038e1b341298cc30bd632b42ec8b58998714a411d823f04a6329c2a0822119a224546ea4cc18a82329c0e386df0d9a321c2f58d4d0bb2057451441b9992a332c65381c70dbe072c36681b901be355c2f58df7018e2622658c015076931ce2fb871c8a53329c2a08d9f257631cc2b18c8106ca14a41b94c73994e071c366852b0db63254423815d017227c4339822d2b8914a69ca92bb0a5614b42948ddd047d14a60e38a27194e09546e692ea8557154431d41c78556071c65886df039609046ff823f247658ca155ccb1038e0aac36686db194e19cc11f80a704760c4c15e8c72838f32c466181c71912090495d8d5719820f7c6b741c7998615040f68029008a0aac6b985290a56071c6a88def1ac617dc2a080f306ce33046b78d3b194e021c2af859b04aa4b72661c1fd03961b7c13482ab0d9a1b6c2f586730382328c29585291426323619a83370a4931ce2a082ab038e32346818cc3123a354260fcc731bbd219624f8c50855732c40e08ca30d6a0aac65382552b8a180c7d185411a024034ac0961b1902198422d8865192a32242b182270da921960dc81cb01be329c1168dbb20450aae30881c71c160aac3ce88650a82070465186b51962072c0dc8529198640346468d5101be0574063893f12721a0c962458f994e334412a852b0a82248c60f858e9a73339464a4d2f8bd6284a663c08703de01147af4cb19c16329c6638d411b46382c6588da70ac20954294852b038e35dc6f78d990bee0d9c38e882d07be362c95d82211b6e164a671c3b3226532c670581c71aee1b6c0e08ca30d9a1ad433d9580838f15040e38ca71c16070465182a51b4e37846cc83a91962363c23188a899c3090c95d4cb19c16331c016856d0752382c0e08ca31bc2366435a86cd0a561b6c296867b08c618dc3dc85511b1651e41c9856306e632446c3803f0fae08b467141c78a82329c12a82a501e207c436f81cb038e090480692bb261a48ec6a78dbf0a8e33846b988bf010e0d8401894791a7237441298227009a324a0e3c541194e0a1436f81cb038e1b340dc86db196257140fe80df05aa34bc95d830d0bd60cd487c8c89045a408a87cc10d1902089c6dd96670bb232b2697c1b90396037c2a0810d2b8a07046518de1194e09541108fa31902408c6dd8c95193e0d942b185fb06e61f3c3e887fb105e34bc25f85929b7743e42b1855f1b7543e602282550a56429c66580c702ba248c49b872b097e20dc2c950a784aa32cc6f15023994e32246ab80450ac6378c7dcd29312453e8e0e08ce519453de66758119199932c665382a5050a32c47bc8221047634e46b98ce1018e353c6818f9784a617641404f79854a0a1495d8dbf19c20f7c6814f5fa72e1da27a7c01327693d1e01c8495271d3cfe49682d91261382e36f81cb194e15041538e0b2b8a08fc0538ce11ae648ec707891d117e32c2705c2d70db6071c0fe82d30d9a06e433d8e0a9e7b00cc6d64ca5854a3292640cf3d006200ac6404f3d99da00a464a4f3582be4c22454c4a71bbe22a4a2d4f2f806604b26f2c06d1bca04826fbcdbb0bb2355a6efc4a724a1254e4ac84f912a53736113822d1911361e0ae815f1921334e0ae92f485130a246694c6584e63192681cd87054a383a48acd030ee107060e089149a071ca449141c18a5214b40e083b299a3011402380a6945720b43859674922b245466e83cb1bbd24561f083c919a107062a785290a5a515c1da8f2f003651b494f81c1122a0f846678ce119a615940078ca6922b13cc66e8289021a12720e0cf2f09e606e40e08497033e28ac6818df719ba37342538183122928ae27981c10372067c1f08ccf19a6129c5154f2f9e5e36ec1f08cca9e5f0f6c1ee8cdc9cff1b6496d4e018a160d0227fc169014a491c27f491991da24626c0c015253935fe0ee81150a1e4f849ef46ed8dda145404d818e9ad735ac5088b8d89962e326b5c4c5098e28626b4ce01167a131c5014d59a5be363252dcd5914be12fc52d4d59898235aa6a2c2a702b60492697c0f308da10e25eacbd5029612c2695c7d30fa220ac41792249a5349649a44d2187c242c2673c42119cd3466b0986c71ab5210e37b94248be3170c21385f08ff3078406a45e58dea17923a0c1e1014609d437a87f90fde1d0440a884301aa14cc68bc3e1257d1b5e28686d69a2b09d42dc81e114e9339e285873a99731114094849a98a3307c8fd8c5080bb01746904c9b8dea4d2a64cc50b2ce1319e482819e817702ec0124c19883e538a455c68511552fd621e80c50a2e554a5edc16903ae091211bc42503c208da5eac4af1b1a195414d4001800200240914281850237ca57cc6d90d9619d253bc48925f129d628590f89487524c05e41af8c0615b46e58299002e06ba2cbc5df019a01bc39588370b2b165c29a8594924700a468a49218afa581a48fc4470c06042a1e7c2ed29c5006600c83ce9237006487e491980324efa48bc0191cfd1e0e00c878281b3006406c491380325982488c0192c91243e00c964e921b006464d4179803205e2485c0192c05242600c9618920b00649c3468980321a22481c0192c2d23fe00c937691fb0064b1840738032) (q (ReplayFast.packedGroup 6 0x131c4934d578036355a884d343043d4226844860aa20f06dc0e480dea03f53f480f8a66a20b579c92650fd8dc64ae287ac365025a3d3c87a49fd8e0627f287cca091436069c50550f5804202fa853c05b042d422616482c104854166368832705a9408e4d581069b3f1ab46cf4ff986fe5084a9a4fdd8cae095202bc34f04ca48ec02b8ece9a0b006c6824fcf9d0600927dec6fb0db53ee632e8b429f6f528c4f84fa3814a1eda7afc00507393b3e296821c97ab49645ea447f88fe1192766c46509064c82708c10b004934160098d048d7f1afc32c855a9303261449582e31301383e0e38e0b985638262608a4c838f131c0e34dfb9386261c4e08991034e267a6fbc0b9145a50445d74ded873e0e8c213924c9bc71414a724de183ba24c26e8d3310d9651fa6e6c6950ab536fe6cb8eaa9b7b0d3c47592909b77031c0374db782c2057c71e4db1a5b2057c7084da99e563c841e48f269b4f2444aae4da382064bda6cfc6b304a9366e96c8e189b333ef47e74d959d9a3b5c1e28ece9b1f24d46c5c4cb1381362623c847b08ea465232bc65b0cae156a3dec1910f7926de20f89b69b0f17342e48d77922651ea6b9c5a104a926de21089b69adf184c33c4d638cc605740d24d5f8cde19c412a4d578042054a6a8cf290cc63cb26a7c10b11753536ae489868d171a2c0cb81911a053506a7e901f023534ee36786e10bd534e6a4e92da8e6b19942b087349a57161c4704d1b84820e8a689caf925b50fb62c183ec9a0f087448288dd0399341600e890a831f1be40c745238896148a36ac47902ba378c43e87d700121b52681c153039931f69b8866318fa1f42680c40f085d33fe33184771a564dc2679c6e30ab533b600b860a99cb01142bc8cfe828f1c0496681470a5a087a66ec0fd004933462b5848b20b1045e6688117125604744924117822e04644a24cd1926a261c08a894e999f431485a8ff911524222665d1c7239217648664cc3817255a45034cc1811e0732659c17909d932b60df81b7033d329e00e8458994b02440124ca3922213a2644c15f1911327e136827716a532563e084b099230d8c1b390b895fb09c457e460b8c160a6a644c2b323c9321e48884ee990309b413b8b7882ef129c07985f7192e377a0b9c17702e6009263ec82f0b2931b66cd8b5a94db12fc2658a6c98bf0fdc926405b80b6015c0e64ba9808e08d45d44bc18ac248525d4c15b005201b2586d42102921162542c56926bd289e1198579196511f6259814b0265119e019836488cb289c2328fdd08fa3eda232c46508ce3efa513cc6d1fc527f632994f88343075417781a093570edc1da85a109d9029e0e6890506c90176053805c9243029c9c848eb814e248244ac0a72c4d139605384e4908f029c54247bd814e36a23acc0a72cbd1d360538d128e2f029cb1146e3814e587236fc0a723d51b6e053962e8d9b029c68d460b814e182a345c0a727e5040e05381028bd3029c475458f814e4b9a130c0a704c11506053868a8a5b029c97e452b814e4c121b2c0a70e2d0a26053923e84ab029c37141cd814e073211fc1670d0a4eb20e5c26b04da26aa0e3c4b9149d07060e084c709822ce20e0c9fb097227f20dcc5610c4238242c940a78a5a029c1e983d119b9029e65380a70396129c296837103720704651854106ca4d3c3eb87d10e9a20bc0e38de12b8a40346de8d98838f14b41b8854106ca00c465381c70d9a1b6c339823f1bf650346c480f10eb2048a11fc1c728cd029e0538ccf03720e640028d5e814f329c053852d0ac606e4017828906e61f444178dbd047e51e41cc85471bfe365211fcca7014e14b42b1802f05120dcc3e8882f1b7a363c0dc81c70d9a1b6c806867328ce37420e5c1cb194e071c2a094a30a5a158c12a8371038e0d949a7930918fa1f3a0e5c6cd0db619ec0e3852b0b1e2f041858307161a2ea42f481c70dbe072c295826916ae07fc11f45e98d9a1b6c0fe95c50ce5163e16b81c129c90a2629683710382328c2c7845f06ca3784144400f8ac2003a296c8950d9a211c36d8673038e329c513852d28ce37b2296c8950d9a211c36d86730dbe289c2f48ca70a5a317c2eb8e0f0cc61ef262fc8950d9a211c36d86730dbe289c2f4852b26a1289e1cd81b8912b211c36686db0ce6211c6df81c728ce329a411c57b1045211e0dc900d038e1b3436d8a270cf602e2387c16921e9163e0e08ca306ca163c6df8d0708be33cc6fd458f86ca0704651847708c233b46798db0875315a465241b9837214ac0e3884683731b6c0dc86cd075219dc0e380b88a5317e415993e7247a34121d4cca70382328c6f081b9038e0ea42a08d9f0a52163c2488d8b190232546d8815f112a08ac66896768b1f06e42a085290382328c2c78ce51b15163e0dc85410a52163c0e08ca31bc21c3c6788db08e1f0ea4116854102b63344014806d0e4e1d240e388948b1f06e42a08529038234e46514529875207046518de10e1e14a42b1822d0b1d1c3e1d481c11946378422d852919a221ac1168fb88dab1cac49145298062071c6488c9f1b7a317c44a41b9838e14ac2948221194e150412a81b90062158c387845b108e1b52387c1c119461c3c6f085290442150411d823f0372322465381cb0dbe09a40e38cad193e11b45aa8253190d32b62b18031214d32261b890228373) (ReplayFast.packedGroup 6 0x4e4c9fb444b88962eb240fd583103d4e4e26d8776a6534ca4018802f1d914e469b6860ea7170cd429253878842107c4b35385883e53425accbc504d62d625e5c413179536ce4768db284c31d64a488260a30347048c0937fa4da55bc59753779f7a0c329bac2d70cf14dbe3178678a6db03fc7974c1581fa305257ad36d161e257413a8af4a6db4db4136827b16b14db64c4826f12d943263d4849e9e0b0bb41798a4c85d30ba450e48b1822a22c21e0d34b18a50efe86483bf07823c3a1dfc3d9077e3c12864cf0721860f3486843c1878243229b5d5bd08464d429b2ccc507be3682981d4bb18ae09e46b44fdd869a3f72972cd69297609bc6b54fcf82f213bc0488fce903f207c12a52bdab060edc1da86931abd210e0518842962f4af497282792b6d1386ac184e104a9055698190af21ca3e440aa9090946b28d458b530384563fc47fa8f6b02aa4012705c64109961e120e3c1c71c1529be851909b0bae428251ace0f03820be417084b91469071e22d81c7038209e42638a6e9c174f64705827903813e767ce93c0a57b4c0c5654ca38886328a58bcb17257a2fc41738a4ca6bf3dac7fa846d1ff94d6e881842ea69f3bfc852909527f2420a485cd81240e242c3cd4ad995b213044f153399ff642dc84588a92195101699c8404a69752dc850866321494cee99d826f04f625fa99fc26f04f625d299dc9d104da2e7256acad50836255299cd33904de09ec4be5339973609b44e7533584da52a2997c27b26a110162028b48a65b23e420653299e0200b47c25303ab6e09ac54e52e5ab6e09bc54c5207802e4c0a888c6d905a943b696f85851159351622d920690e70c5c899885d23824b92123c2470e0250bc8764247a4de17b4213839b073236046a28be1006a091c573942f282621cc3d095832b7a2d0c89986a104da2d9a439d26f1b0200d4a178ae710ba00d493785ed1b020e64a098427073621cc1db8549261921ceade8b43148a21ca573d42f11fd091e189926f006a0204028801d1a8a50bc12382d5261a0cac5734d45a4de4c1a294c2a70a5111be2378d4497b713ec5ed45978466165a65cc5c122211d062128740922f146465c415589060552347c549122d19f62aa867c8be710742f940718d1e01c222bc4db090a15241dc80210a96115a649c07d00ee0092296c1fd0a5922e626588b88ddf07b4649412588de049215ac6ef05691a9e37386a6a64308d4b1d476b845a1daa809c57920253f8e05f81cc9b1311c47f14aff9b122bfa98cd003217e377c86c4fe388ee3f8a522c27704da29127cdcf9b26314c7624f84a30a32116298ccb2912c609c457d523d8c0648f2988c16727bd4c26a729008a3e32374168518fa22a0cf2522ca0d09962dfa1f1c3e3148a14ca23fc03923e111a6234847f231d4c169828f0f265e3c1a982d30521520f7c868530587b20f4c85852fd8fde4c3c1d285a2a5df0ecc1da854f25cf006c10d52e59b1a2d0a643c5270a4a137c24f4a7789e229dc64352dd89e2121464340a994a228f450680a914950a7e1989297053d4b6617b8c30a58b0bc41778a68871b2d0c6b4941309660e34a5f4d6d820a073258bcb1713f532fe6b683df197d4af617c82e114654acea0394e4a55b180cb0d52ab9d26427c119916499db33b40fd4b15965e2c5458f8b31034e2c22953c0450af24ec28a6ce8b07be3a5a733c3cd2299390e7218e66a54b50bc33d529f86160cf294ec25305014a2e488860e95af2a7c9bc8ad6a2eb1f04259512d91d244b2757cac115ae1fc4575491b8dfa246c2f585bf22e9387e7578e1f078a38a2757c3df078e3aba350c6a125153b369908ecd266a1192949c52709ba127a947c50b0a1a2b3a350c6a1078a0f34780528b8d424dfc787401f8dd6007c29952818ca23e7a93bc6fd1a7650bc48d8d130a820062939c8e904a921b6129886ca4db0bf4a90525381ba036c0e646bf8d7e0952923c701123548fe481960ea47b18040855239811e0ed291bc05b04350bee17682fb01714896ac3922488ab50a422a9114a46707f410c852d81da14b2912d54d11d135666ac837e99cb1584672521585220c32907d61309162eb2906d59f283148260dd809111b92a2e27b850d1515481e22a88c6a40b0d3446e8025039a041416a5201910e19ca58bcb2905c62c5a8f5cb45098228128f2c4a3093e065426f85249a07163c68151e18a1a141454451db80360e4a8e0c13923820bb417a8a54a383470405c512b829644aa8e0c2ff05f62882576c34b039913d627a8aeca373153c1c951b1877e3d2a672c22d19c935160148d44a33f05746e4518d871a00928c5c3b70779394e2308e52a31300541db518193e227dc1788a02a2f72c4c50282f7169945e62868340a2eb0064a3d51738ac6157c85851719dfa055c849516382be05847174db18cae0b426cdcdb11b35446632b82d49987079c97f4b679986446417b8b66a233446450c512d8b46156a895c441096136466c8844d252944a64fb84c116551ea63d48524a24f28dc53d8a79034e291a348c3290d2237327f1cd891fc544964ed82df13b1448e3718717093d2eae5d59042a2431a4419451178da2445a88fc9030ce5051e6e286dd028d44769a286750ca6087a88cc2df1411445e2d18656a22b1a5ca5951138ada19e2888c5bf1aed443e26389eea21b))) (q (ReplayFast.packedGroup 6 0x1c0c339852b0c9a19443f98da3118e07049ec826f023613045c344df857e01ec028804f000a091c87b8d8d038d0afe15f831300a2091c027807b2606374497242bf80f6013c0028f0080f7510c03d417b93e60b644fb407b82f601ec33c417182e20afa10ac2151b5e244a040cbd913a901ee04093a300a205ec06d807b00ea403419b8335094657842928f991f9d0bfe5ac90688103013c002830d1b1a05ec329834d2746014406e80db00f6583c17f930d201a152caf084a3093e4c740408c872b090bfe1a680210206317424d42e985fe0ba215fc519241505ee0bd93a300a2037406d804f048e10a415f930d2886151c2a4849f09464c0426f858f06920ce408191e51a05163ea348a1289bf013c002843d0766319c43942bfa746014403a807b01ba036c0278005069a363498694430a96127c25181030c124c7422c851709b63f3a0bdc31706920c4c9d1805101ba036c02780051b1a00d4986900d066e152c24f84a30206182422c84df09b64c742c78fce81030afc94b8def02f6494a028c08122260144040804f000a091c6468b3d10de323419b83351a0a533ca65827b1ad134166468d6929760cac6a0827b1f663e9423b8dfa991b19043c284c90c850146040911300a12f664f889f529ae2812028d44300a12bb61db913280a3013c1238aed00a2128c24f843d19192bb6027824700a2013c1238d81000a00d448586d928252abe1799086881f36546cc83cd07be3ed2040caed081e2abc903804f048e00d4986900d0102152ca3d8d0525ee35da576caaf1b02013c0028651006a504a207d443081d248651484c117b1103e9d1849f155e128ca3d9451240e36040278005048e2bb438196132246116435e842f09be103c0da803512412bb69d192071b02013c00282470f360c346c686bd26b52abe1238313009e0014437cd8d00a356f49978b42809f013c010801510de04cc9d1839b2406013c010886f1e5e01449d1839b0cf20cd49df486f80a24e8c1cc839b10de341ca21933d0cf22abc5ea8aec9a0f21bc02893a307323634a218aed8cf23142437d3a3009e0e6c437944315da013c01093a3073254bc14d845b00a236041cd934b0cf2127c2518f83087a4604633c33927152bb69d1804f07320e6c6c6886fa886008424f84a3261a152c22c84db0d4101460278d8127460144010801502663cbc214839b261a15243508d2102df14641d94051a88601441a4804f1b024e8c06e839b015a008463383130e0619cc32686512ace340c437808f02de116424f8aec98cf4e8c027839b00a236041cc8d8d21ee4c3419b854b18a2363401084a3263a1ef2028d44300a12bb62908dce946b35cc1d94051862e0c3432993a3009e0e646c68d8101ba006c1cd8021002a104463b930d0a9601448f9865318ee128c3decf990d410146633931d09e61cec707404f80a200cc9d1804f01ba036c1cd80750732341c3de8dc1146a0d245764a35a30219e4901813301f2113c51a5203892a34826e0d3a3009e036c06e805100ea0e6468387bd0066354c57647bd80660c4c18683490e060a2423387bd02661944a0296632406584a683c04f274601d4028803301ba036c1a68aed85120092028d3a30736510c02848a59b821554452405195da01449d1804f01ba036c03d8075085219e4683830d066a0cdc8f9c5271a41341eaf0947b069a194c7de86a11a420edc7cc854f1a0e48127c1c155269d3c167c890e5054a424235ec49f09461af426d945295db01449d1804f01ba036c03d807528862bb262ec34d11ba31740e6816d0a492bb624f867928a2040c0124051a7460e6c02893a3009e0e6457686391e020c4c19c93be9e0336346284aeda7460e64028933d18a236345ea8aae80a3510c0284105820a0404576829880a34e8c1cd805106264e8c02780dd01b601ec03a849f2696496405c8155230200941a481028bd3137c22c4051869a4e8c02780dd01b6127c081807b00ea0092027d207009e0d240288f2f03ce06442f44051a886014259ec3370c7128e66b983b885b70b6c51c4b1b82720b7458d4aaf86264d2c05c8b3d1e0a05567c190a5054a420a028d3a307364cf48f9804f0732481c208824700c63c0408d86a1006a4c3498380810a9637a4028829b02aa113c19a81c127b22b640e88aaf022a3e1476483df1f252abe5d38987155e2d520aac3131ad205549354f01809e4e8c1cd9207048e127c2518337066a56cc78051f3a8864e8c1cc8d8d009e002c62893a3073236341cd9207048e3c0621793c50d41013e9e380330102013c02893c1240e3cbc9d1839b22264034186947b2bc21b6c8f98d21a7de3c0469090aca7df4fbc1ed83dd1e1d4fbe86f93e787be3c2a9e3d3c1278e444a9f0c3df1d914f7669a833ca78f4f04186865327460e646c682d70736481c2088247006a4c3480680810a92152ca3d95e1009e5264217840f053a4f141dc817b25ee13b427983411c1d4f1635e849f0aaa0eb422c48b1aaaa22c29e0d3a307360c5c9dfd18124d54ef617982ed05b628c29dac47108f23e3a9d8c47908be3e326a0c11704f635025accb5904f209bc5a953ad8df619d282bd05714014eae301863ca227444c9864d77918e35da9d1d2bb1ebe4c12744ce8909454cfe31e95590dc535ce2cf8d729aef070499f93d88b97167c2e58d76a727) (q (ReplayFast.packedGroup 6 0x24f449781a7127d421e00a81fa9da738e40638ed2944f299c49a827d149921ae513886aa0d3128c24c903d81fe4b3a586c5511bde2c32407cbd3101e2efa7f1c05b05863f8a7e7d0ed1f9d405e01c833f14c93fce11d928c9fb700e49c74fcf91ce15444564fbb8cae3ede6fe92cf01f20b527dac21f0612086a7d9cc7f22320c426a7c263037a070c6a7445d88ba42aa7c1cc57297609cc6b543ff87460ffc1cf4f3fa9ca44a26c3cd8704c93cde96f839e94cb099447382630db21b4c45d80fd14c93c068fb92590935163e1a0858f099602a2766c50f13a502ee37886eb0dea31d205bc0b701751f863f08dde929b1b2c2c34419883225320ccce0b096501c60388296832706640c981cc9d430054a384ca587120ffc1fb8ca486472b74562894f06462b42228c68d08a1100614b8895053203742009558904f007469b4473904e11ca35fc6c90d7d3a1690d8c5088e711cc8ca845f23ad17862c585e08d7f1b4436c86be9c87576c21740d38136034a70ac2992ab2225205ed2310179382e36886d90dba1afa082c105053508e620f82389bcf0f1c1ef91be9bb702e451182fd177937665a98b7f05ee28326e8d2b11d4a0f8470d4dc7a7fa4ccc7ed846b1f75370648884f097fb54946ed80b885cb370417282f105b22ff26e0c2e517e20b7c618438d808a15e41c64daf8cce19ac7b34da397922a945de8c6d16a50b9605c8bbf05ca2e9a6ccca69149a0bc45124d959e7e26024dec3f523b5140e4a789bd0a06270a530c01d017e037251fc3df1d4127864f08a3f1446535c5304d6d9c26094c70a4ce39c9a094c7304cb182b63e125fac55f04a61daa59ed14d1c312bb6063929c94e7142c00f49a7854a43a2485c1c32411216e6b685d18ba20f741ef91668ba33cac1ed8f2685b707840eb8924842b242c16d821481eb090c07a422994e612fc53e4061837606f403040f584520e7c6f692df10b64d64382918104520e8c1cf842725be47fc2e28ded175623cc9ac86fd0ba2216c00a839f23fe4d0c4d38d69273603d489949a7873e47fc164815100725604882832f1b02279ca0092aa871b4bcc2c84229a85e3714114838d16862cf44d3438da85e17b4213839f04523714ae88d6916862fd45769299007215241c692cf1ab6338a1c6c02101f20e32576caed1ab6338c2a481fb196244ca5fac5ed084e34eca1786fd17ea28d48994aed9b0215b463f81fb002a2bb26c4c62b0c66156a6c0c49f095a2d62114cdc51c864704721926f0e0a0cd4ad694cf042a04e4114809b05ea27aa6bbce891bdd35b689e913907c23c726a0c43b02f5341668289269a570dbc0bd4afd95fa2caa683d03d12d134164fb827113dd242e48582149a072cbc1388b0085c34454292417b85c205ea657c3e11e4532368a5915b0792455a643d14f0cc6454a633c43d095628d262ece8f02ba3ea20bdc17b195d30ae8b192d2974714b491b4a438a124c4a33fd2d50cfe426a312ca431f4a11ec89f45d18c4a37b2114c5d1046a08a47744b59893e128c25589e6967b52bc92093a510b92c6e12a88eb0cbd2bfe32b82ce955f00ac0344a4f8ac6159c8b54a4388ee11e47d943a99f5e44ec8b683a921dd18961cf904323fd187e31285370c3d269e5a18fb71a86242e4858a0305be27ca485c2f7163505ee557817a85c34ef44858a2105c22872485c2f905ce2e8a10cd21b23fe12bc2588583202d053e6a1821725be08640a796288a37037414e42db82720bd416d44f58a12141c27a4407a3ce146c23a84068a5719c4371852a918f50a49ee48c19b122bfa438c4a714851a6643888c10d3121ce4dd893509862702437c421134d1fc621095bc8d33371c8c983d91e6d18266428d2a8bd305e491c458f984e2dfc61f87f1181d12ee2c785e90976130c52645e994aa12f4618458f9872293c2648c2a8a571a646af419b949e12fc52a4195833606540e640db81b6428226fc4a30bd2127a234c6790ca2598c7cf8cd088cf244427642eb8bae437a174c5d71f250a2636c9116848f151c9ae421581720ba405c8b0505d627c2099c29d2ab21d3203dcff300f6285c1358a5281bb04046b640db8bae428a03ac5c10b0d01461448132809f4e8c028804f069201d406e80db066a119a0e3c2c3014d01d60278051240e0cd4797404fa7460e6c0288033009e001412384df00ea04cc07c844f038d01d626f93a308d2037406d804f00a200cc00280750852163c33c949d259a123cb3182150a5621fc48994610512119c05380251aae0cbc3298de6842b014424a848f274611a406e80db00664f6c1448467014e009469a8d57042a4bbc083458f88d201d49d184df01ba036c123804f00a200cc002841105ae514418680a70ca63634161960f0a560bfc2c791292a4e47aa2c7c58f04d609e4a948b9c8b1f52b41378e848a57361c3f944df809e091c9818469048e013c0288005274610a4986854909be163c8958f2f10e60ecca0286d11ab5137e986854723020c5c9d1846901ba036c028804f000a091c9ed930108ce36349a88b4304f2558c0ce833b0bb24024285916689033fcc26590f288d3091c0278051006637643cd890b1b0e382a028d3a307360142232cecd08ca120423442bf8ca619ca03dc27926490146a2184df057e01ec9d1805101ba036c02782470cf25784a3d830d0692) (ReplayFast.packedGroup 6 0x139e6e382331d750fe61fc808f09ce144a74dd1d31eba0f848ec4e8780be009272ec4f10da62c6a6f3c08f076d139e27383b89b8302ec45b42ab8a8e0aaa6bdc68d29cd327e28488b68e671ccc0904c3b9af630ec8cc8565232d30ee2af856123352abe8718ec1044a4102444c50b1111047e557802b023d3056abe88f089c7138c91c4bcb9bce0f348be4b0d8a4a454a563c01b237122ce1ee8f391eca0f6c7b043dd9166465c1ee91dc91670f841ef9190914750a445948898a1a2ac2435c41f17951a761a08bc48be3175434e42c583c6370212bc1c3021602da0fbcb2315ee09d44af414d83ee053437e82c52ba21adc244819d1d4a222418881eb1e9e17c41a6921b26b217ac87a807d1e8907de19b814d858a053460a92cf038f067424c832f252d05362f682c5029a109c0fb913b09323a941888317038e095c1cc8d8d08b215541d9810684af50bc586823b06fd071e0a68ea5062e50bcae88311069a0b1421381f7093210442e9845b087a110c834812b0322065c45193611d0e006c04683b1038e07d4486855b048225341bd8d2104ae21acade4257824e56f41388e5d014630ec12b8dc12b96296a0fbc19d05c105362f6835b0e0a0d2475282c5084e05343d093591b4a3484244819d11ee07dc87a414d9d4a0c4c0278705073e1e8456382c302992b1e56393591ab1228e48488a297eb437c9f390ac90d734846e880c710d63ce479d93db17ea3bc2435cd7b07b600ac7b2886b1dd5257664f895c9113222418b42c5858a17b2563d42f1bda0b52162cac7058a3a9437e8681084e50bc69d85eb146a0c5c6d286a09d0f23747f182d4958f128c56385191a7650bcae88ea5058a127c2138311062e3a1c74d8d8d071654ac0fa912c9d37109c1208b0c9d0f0ecc30e83b50a9e065400d824102a2497a563cea5058a127c25185251f323a1c21e83172b7a1a841b68da503e62b1c47993c0958f23545638c3b115e185c52a42c5866e3a9430a849f066a128c292843d1f3256f409386a104da2d0c0fa8e9a816b0d3451a83b5058a02d2586c39f1bde37b458695369d4b50bc2a944dda246137274dc3350f4243244744e1b9d4a3a6c1e68e1a9fe33fc4a2d8ffca7bb0084220917497ab36345ea53db9dc2031c7224c6f89f231ba9bfcec91e220a9477e4de18a164dfa61dcc47097e30ea6e0c1e11bc1182e6e0860aa11f3e3c84782a521c136f64d584ea9a8f064409642699b7a09a20a6c6d906fe0b540a68d46958f2b3425f8ac6a78f108470047598cb61d6226ecd810946137424f53c59c2e08b476d4bdd89822f729c8d0a908f23e2a88ecaf9282e1c0c0da923b22392fb65f694d718093cf679e939085c30b8419e53c184e2049a9dfc26d16fd4b06960833ca77b143428589589d6f3adc7ac80c721a54e96678839e843f14b410f494d8d9225329d1c585073d38464828e10a71f49c4a03537f89ee31025cac4c117294d76285850d15214d6e3db81a92ac14326864852692ef072c4bb534fa81227aa41ecf111c2e3c347818f090bee20f2579c50b0a1a2bca987d30f14b54cee95d83a295d3143494784bf2a4e2ba282fc1e107c52c6e12a85871221137629284dd1635327e64f905e92bb25744c2826b12d949e693c80b8a51714943d4928aa667142c27b89cca65f14142858bd6a64f240c33d52ef811a4cb296ec90b06dd3cd61128f34849b089c126422b84564bba953c13926fd490632c9240816b02d4134444b8296112a949c68d25254226364908884030a941004a77922229da729c5f71ca536462a58d9099db50fc676512992224b7279ac5d9254d331e0138cc69ba711e479a44ff83a613fa27ac4f51ba5443688689629bbb37741214ad5a2522bca38fc71f2845106656a842508322b52992c12b0252009298ecb67299609d4a67530392160b42980c4212be938d60af81611c690b6e0ee82daa5e752bc62852ef8cca2f0245dc8bb11dd4b9613a899ca51b4a3405c52d5a7da56d49a54e0b8d92382a969c1e1130901561ce83a300aa4c9a958d2b12bf120e62868838a563199c33591ce8f83143427b8aea833345d43e08198a2d345a43319164a55708441695295abbe47a2946cdd905fa281a93ccaa505fa2762929c0dd052d49061c584ae955713dc2868aaa90f721ec19e523784fa574a732ce6b1ce239044548e64989f14344a249b5936a130c62949b5936a108c20b8c4e936b271420a89b4a04b4a5c24e47f58fea40945a55231872a363290ed21d1e1948266d69208907b129c41e4d01872a3402438c87121954826096833d01f60962903c0ff19290c3e1a6830ea40b005c68e85511a6d480e160832704a9479e20f842113a1479605b840c9b830d2c14b417982f237020ccc6c90331476e09395bd04ea4d428ebc65d18a1470647c842ea37f0904027407f80fe013a8cac35d0e0d464e514892b04ea281a8b1d33b16062d2c13a896aa2a7126489d84588e9f1d3cadf429591ce0a541315139a53639a2874d0e92271049ead88127143134a66948298a29f111c6a7514d80b202fa8a5c4b318a144eead784a295072a0c547513992ae274ca6b89a4a253132c4f650e9899643a288cc6c124f1111e473844704c5445e26589d8a227239c94a82639176098a769ced31f1d43ce2658a1e98b709ec62d4e5d9cba031c77b50e9925a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1984984820101120f342d680a9088a057472b929d1c8d11167e08fcb1f9a003c7e8408981120274397882f0e461114a6f8e4d17823b0a222d2a100d50226044808720dd0f96359815d081d0a3ea1d81e5241605c407193fb0c3a13cc9f1841105ae0cbc359840f040f0574054d4e50151004614894852876038c11d926f08b200f4a34801103d2505c182835d066e49541958d0f0d5a23c470a84850882111410388d5280e423a103c0c1040e501c1474207a4de4d4446a940721f618741e685d923750046148943b040e0c2400883e48a8b0a948234011844208ec071943b290a0a4422c9469040e0c240088661072a15147878ec91c2e3c3478184dd0052334a2a2c23b08b20884071943b290a0a44a3482070612004424283950a8a3ddc8278e510a86412a2a2c2210476038ca1d948505221164a3482070612004424283950a2614f426e8c910852116c0f7859b010e15147c390b9218239ac7fb90bd0bee03cc7a493a68a8b021c0f7853d0a260c24330823b044249bc060858d0a8a51bc18c929f0df638548b88e65115222f40788f8c8b1b3dac7fe85431c8115163bd882f0f021ca43ef804d0af6377c03585931d7114f686c90bf1f26150c73b401185ae00441f2c49d2bc2496404ad6092b0900462b78371082212145d68429072a5784a3d87bd074a13cc33080c1012a0f943f487ed0f3a1f2c1f1801105aa389c29ace291c2635b42af922c87c738747798f411dc63cd47a14011abc251ec3de83a52b2e13cc93781b900220b84984828510b216b46d18acb2b46294a008c0c1037249bc37d8331247e145c70a8599076a020c384801116b23b72008c83d1d8e3bb4078801083733b5c7b48f6526e638a204ad5e128f61ef41d2959709e6116c060820103720cf417085250632133c04a930907c616b42d38535204e3fb48168f6f249220049704535a53a41ac8368ce51ca90f8e8d391af1f8e40ac8d5853506ce17dc92481ed0ac215e42a24095ab2e49bc06093090a7a02542e394e507c616b4565453d8cc214f42d685a70b5e16ac2bd858c8b572ba4a408f710a8640e22c6c36303da20f400880eb053617d43b388250fbe20bc6ef858d20ed004602681ed06c622f400887e11cb514f629a86090aee15ec82045358b32447c37283e28373198422d926f0d361bec198923f0a2e38542cc83b5010606e2100c2d5005a38cc71f8e371c76003c71e41b9818206e429e85350e1208040ab87690af216ac8354201a21646bc7e3902b040246aa384c5770af6403c5ac90408373030438481b902ae1da42d5906b20da39542ec8ce48ed349bc814902d1ede176415289208b57094c3b482810efe17642d5882b1f8a46b48d282a50c4506e68d3910b235e3f1c8d585f7054a06e2384c60902ae07c45ac804d107a1c2407b80f11ef51c261b188bd0e12397c3ff8e6296b307c45749481117a03dc81c4ae99c92392c0078e4e917b0d8c02394e88c1318247308f7d0a8641e2304c1ef107a182481d8e4d1ca6411241ec253009a5252100c2010ffd1ef62d1923f10f50a3e1478e248c133dcc079903a8a27009c0168e2e89bb15942af90e485ab009c0148ed51d8a3b5c79a8ec6851f3b9c7b08ef71e6a3d8a103c311056208ec22c9469007a0a4422d80e308225214a1d822105ae49bc0608429072a48c4ace82d5067a1c1c18c90592b0a0a3c9018c15004a0344acd875724fe133c2b88207090a144c7398f0b004e1372289cae915e5137673990dd21c23e3c9b990ba840f20f426e8027040d137673c8e751cd639dc0078e70840f3d2403587210ef21c2c90b9319040e51bc7f542d586220a44a42823b24de0cc426e86c90a26409416a44dd81c611641ca856f0476137435b931f0c11137614886810662038c214823b09ba038c20882d709e651a42c744dd88b20c440719231047651a49378a1288b30a4422c81e9282e0c141ae81e901be02bca42839f066e13745ac8f448d5b07a4687926f03e60cac4788e1502151166148849f28761ab418495e124b25614251849f01c6583c28b88bd0ca2193c22c801d0dff10a4a9a46ad8522127c2519485287608ec93783110a261ab419e81f503e641642238329240603443de46ad8d02127c25180e3290a1bfc356481f8cba284a356c4290d5a0e7a37fc6d9053e0b52356c6ad11d6448c6cf865d194e0e4a225c579040d0a46148833528760a44a4281e51a1e4f8c36693fb19e207cc19d88f10dfe50ec90593fb24de0e7c28f844b0726153c73d8e0f27b21a84207836d0d6609cc23d815d14211bfe11d831119f23142148c2d705220c24a0d95e101c61044a42943b0dfe0cf4ac29259175a30049598e0e8dff57842088c772c12194427994e51c1d197e6b98e7a852308eca3481f303ea038c6789485287649bc214839f0dfe0a440f4830524aa0d741958401015a23c4085865f18a24c6c40f81068cbf12ac2c086050cbd0a4611d8cf103ea1bfc1cf9485287649bc1888c4b05aa3aec198905905224654475855b04aa167c0834ebba90a4a5c8a54c4b8da20b0498f95848dff0e7c071842928d25214a1d926f0a2614842939293066e0cc4475831123ae0b546cf929724fe1bfa209c41318950c3e1a4900d061d100e20186789d4b0dfca1083929c3f011408f4e1b8de21bd45a446b39c3e386a289c6b32329) (ReplayFast.packedGroup 6 0x3cc253815d1bd61c840c08ca097973d2c1f091bb17964f947a583e123762f2c6a191b31f9a0e6c75693d1072a46dc2a1919c8cbf197c6a1c3d92361197e6a18f5487b715546c843d187a20f6a1f6c6dd07d907260e4865e9ca7005c9ee4ca38aa2328a728c4272c813926184804e872319641c84e4783fa03b437e92729c7f114c7d94d1d8db24222651c54b194513e62a88d1c89a71a0c27c84d2817b02f41c04e33879a4da2715c0192c111a9628786f502d21a0c38785db0d49388e317960880e701cca1d4e1d9a3e0092707c64f0cf537e60d481429bb3574437e86b70c5624326e0c7e312450d7e01d848d06bd369e28a95909b470ee497783b28827107c2094d9980220c32467c8cf0ab6084414d4d838f9e370a3a9c0b111dd06860ed87530341360631886789adb4b34a4e85a29a5334a47df8fe907be3b626a3c06f099a201c3934d299a8e34a471f4d49846a19ac0b092f49a8f3e5476c8fe71fd224747e483d9072a3f5a2efc5df019626ba694cf95009e088411e8f751fd23f9c2bc855f0bb216444168779242e09347bf4071a4b234a49a480709a870f348d94d41943609c449f4d3d8ac216542c88cef0cca404a68ec6551b4d341e0de81b5033d33ee92682ce96e72dcc2658a0a88e3142ca22445d88e2117267ccf6d2b5533ce914867899a732e496d4cc18822163e412858e994f2b2c91b894a8f4f1b3c1a686dd06921e9a647c0ed06960d341a783492b861cb465382531a9634f46a485d9050e30341388c8e994f0d341a4834f2b8603b463b8287191636146c1855f0bb21daa63bc34b069e0d245b891ed16d531ce29d8537046a33ea461cf1d11863c9a636cbc906762a92625d2bb0ada3f3c1cf4c1ba0063b6c1ef8ff4982b42147c282a521653046248934c975b1cec4d44b5981f6351a574c011062d04960ae812491874f4479240fd81fa230c9e44ad7801e455206ec0dd058e33040124a85950a54745404a85822a559210dc25104351e5e2fb87968d7f1afc257490b92160a24169448389062a1256ac67911392abe333846e94db194c9d64a39a25e055c78d49e1a4de2e4a4eec2410021265e34290ea908f28e4010884692c708ec18b48db8f922074b38432d84fa0cb41ac48cd885e15041db4893a95e4b7c42f483d873e0fdc1d14827a51a376417882ef14310bf66cc82fd258a4b6217ec0b905fa2efa412c4f714da4eec449481380fe4fea400d3dd23191ffe7bc872c819f077c06747ed8c4e2432155c2ab0ada33ca3f4c7e90022480418b47e9869a513418847e58a96151c4138d1c8fc34964a1493d48fbf0d9c639414da4de05323ded54506fd1e461d385f28ed30c2c93b4767860e350a384c84b0f921cfc3fb948f01a91ab602780e28c1300e4466804f03d2037c05980ff287602b430489ab2576041a304c0390c121ab401c819d025a52341898997009e038c7a784931d020d7440986fe8d5b486c1838b4281cf0d24a0d863901cd182624494488b7b0b3c301855a849f166c12745ab9a8246022bdc57b1079169e8c391770792460a1edc3db0fc912e693785a7097225a22d3d26f29fd12e693784b912ca1c0492385eb0b7e1e0c88644b98b4e49bc38085eb197212e44b145a7a4de1294683458d9bf21cb2081c1030f190b0612a82c111290e461c884b484af06f412b43ed80b60fb22bed1ff214e06ec22745359b020e7a28ed2c9155d11169378b43024e09bc9a840118022038a04ac06b0fc634b2008c09528760044a42844519e24fec05980ad033a11fe01c94492045116621e9406812b039c008943b1e9e04c4a0d84292bc202541cf855d2c1e0fc66fe9584812b04c4af0943b0076124c6d6809482f34c9462840e781c65214a1d801101ce04c475088d903ca0cd41978d0f062208ec678847f1ff1039ea42943b002211147a7823b1bfa039c19b83111f6e50841bf8c4b09261bfa073c0112876521422281f5202e4b3c07f803904763d3c2088459060a0cac92a80e7013e147427984930a4a0e7c1bd8179074a0fc429a453da1ce3c441ef90b287e349bc05d853d07e227ac53e8a1918da297a1f8c1dd0a66205440b87ef25062b5c1f893df02ce304229ec4cb21f227842de81d715aa27740d389da8a6b49bc05c84cb145227645038a2d1446075c2dc95ca82f30dec937817907164d4409385b90176296c6b081d703ba4d3a28ec0ff290a236c89d94070822043493783950962049c45c8eaf1836370222cc039062248247dd44458d9a4fec056932487c720dc3c8828285d7177c17542d58afa4bea148c48506f10a3ea728bc48403194463b41b98bbe4fc20b8c5d91d7902a693794ac811302bc05991b91cf5004614880e32876088400893fb241605c430e8089015212141ca81b91e1e3b247888e171e1a3c0c26e815d0cc600a497a41b98a7a0f3473690c51f12150c85a40a981120a4400880e302e24fec30e86a08113004419a8291287600440f2920b01c605c49fd861d09e602b4a428d0f27c6104411d822105ae0304044828f007a12141ca832f192a0f8c9378a130cc2030405482d50a6a537a054c0c1037202a410094df1c46003c7154201a902057476a4089852250ec00881e52416038c0b893fb0c3a147427980ad290a343c9f1817d082208ec11082d7051e00f42428395065e325493780c11426)) (q (ReplayFast.packedGroup 6 0x6244db88f9195a357a0c4cfd51d6a47140c4903480d333c4324856f1bfe31e424584970c5e0814473856f1bb2116c19b8068840b0cdc9bd4069a57608840348a131cee400c86f90d9008a03cc02581831e1d01263558048831303cc022804a82234aec021929e8093010c95d856f0c6e0c24a39863d092e3344ae886d30da219246ff8c79007a01241ca85871226168494f811102ff50ec90541119a02095c21740498c924aec2b78637061618f424b845b19a2574436880431bfe31e4071929f11ce05f469384b30bba39dc78790d1019201247c9409d9e1e0324868408b891654ca034ca131f25012e014815d1bc90126013815d00d1010e1a592bb044215bc6ff8c79065e0cc4021801119a233c424b849128520124045804b1f26414404e90d881173b5c8cf8f628097009ca038fe1207e475483e91dd008a0d9c0798253010e1bba024d4071d7d010e198832f065631e401e856f052a0c6495d82211bfe0b5c021810d0096398473b8e4d19c638a402492e901961dec75a876d072a36fa025c04327ca0cc4197832b18f200f42b7829505ae012c8718f0f20a2400c01381ef010e022c3b88d3305622d6407e813106220ca424b95e081d7125c31c408b86be43641b38c792006011438a80eb259d012e1af9429009640fc77580c72665012e1af94290632012c7b28efb0c8e094c3b7877d011609241258f4d010616641dc404b86be50a40868027018e0124129907f20fa254c12984f32852145427e874f092e174c67290808093250c4b9896d12fe215c3e287c90f3a1d741548285222a06244bc4043865e31e401e856f052a0c646ff8111008638f47be8f931ee63b5c129864724324ba2021c331065e0cac63c803d0ade0a5418c92bb044237fc16b80431952398473b8e4d19c638a42bc92e90ef61db41028d970092012c755817f01960e5475a417f928625cc0bf897e80870cc495d822118f200f401480431df63fbc82880c70bbe41e4231873102ba420403481830c2641f22efc0c72576088466887312101010e198832f065631e401e856f052a4aec11082d700863c3c801809d21b233448738121808a248c3318120813b31e48018045010e07bc01492bb04420d9c0798c8280874aec110856f007a1d2477580c70e5e02740218041254221d481d80c71a6200a41ca85ed206a118c0ae874f0bbe01a40bfc1d510b205fc66d487599a24114331815d0b2e0e5481a472f86ce21d481d8183052240fa04ec08703de0274397872312450276014809d030640fc9e8903b2b3201aa3a4c0450e9104467f28ec121c6410483f8f650052011406381ed04a6021c4a1896d10f24ba40889396922b510400b8dca8e9324543234733818e1cc602286632c7204863f18aae80d30484034800700121ccc04e41218e4e1c943a487312c860482066c0c7019a3d5a663d26f14012b7e25c8966955f08b45e049cd829a10ba452c23b23fd222e75b80c9019a3c42423d1cf0bb2434a377c5790ddd13e627c855a907f2e04598826d1365208e3319000812b011c04a47fd89b61d5c42345038196273a1b1c363104513f6281895909fa27323edd1330d66056c20747438a1a2b7a192d26f052e0c9470a81011a1d197e9f08f848c47013c71745b1847a013a2d7c00307c216bc2d88649235116c600183d90b5e0f841ca8649238d16be00183d907c2188c2d885af0cbe0e549f291c68cbf0f841ec86230b6216bc9f291a88b630f642d8865f072a0e5c759465fa3460e6c75445b18b620f8432f839523524f448d2465f87b20f848e393d12385188e8e78395235916c6079815d06ce0f642d883952576088485e906b1b76331c39390290e9231e444582a7228916c6079815d06ce4aec11090cf20e636ec663872720661d2463c888b054e45622d7cfd3072a3f12001c65f1eba0dc490985b10b5a16bc3118f6100060f54911462399e2116c01e930b0c263b547b380f30bee4aec3118f41094e10e43fe87db1bbe3ba463c823d1e522abc71346239e1a3b541ca83971eaa17b40718e27019a057449d45b1807a0dc490986231e820e541cb8f551c4e0f547b0930b0c263b547b3815d0aca4aec1108f0d1df2176c066859b00de20fc2d846238cbe3d74678845b007a0dc490980032616184c76a8f6701e615942fb84a708721ff43fd87db109a377c3118ee9054e31e479440038cbe33c41b892131ec20f547aa839b1c4e000c7b68ed500521d0a001cf5d094e0e6c7138f6119e2116c7b3849d2576088400181611e5231e47748f0d29e63be2001c5f7094e011c452806d000610e43fe87db100a377c9718ee90cce0cfc79448a58e421fec27b84348cbf33c422d8371242612349e8848b1daa3d847b383d50d3e15947aa83950736389c014815d0cbe0424306848d1daa389c0ae848b1ece00f466b88a5054e4aec14e92591e5208ec4ee830506623c3448c8d4114ad229624588a525762f5492c830911a922967b38d431e51197e7b38ed51e2e522432f445788ae12141bc8015002e22923a1c45b0922122c7b08e9b073603cc2538e2702ba13dc28684370e8604825e5c6710e0d0f165e583cd07920f147b0465f81e217e49a343c597960f341e2865f1e71364630084870c79350e33c945c8cbf197c5e583cd078a484c678839b27a24c2c1ca845b1c4e3d7476a8f410052) (q (ReplayFast.packedGroup 6 0x194419e868d0df6582412a86110c4e18b447e82ad11d22e0c5b08b8b29d63272064c1db12ea28440ec83530f921d743e28751065e2a6c1988b8f0a46143c6bf80c9031d076e0198b1a829f053c1124033a73249bc2098033009e0c3c0ed80b127f649bc2f78add079e2f4a2f7c1db061e02c4019804f27f61d0c09886ad06a209e42f784f315b61a346158317061a1bec36d87590b9238aa3a1ca25079e278a356c30f016200cc02793fb03b61d0c9378a6715ba318c17c852308221ab23a1d40103b60c3c13c85ef112e278a2f7c1db061e09e417c8cde83b700cc1878afb0162013c9fd8a8913f6076c9378b3b0dee107c286963710421f2c1aa82ef16150b961728a3305b228920b8cebf02e239ca019cb1b0bde00ca172c2ef05c62e9a019c07f00662c6c3a1823b05ca2be499842e580662c6c18783510d9e02c40fa88ef0c0617fc039d43b2b0900ce58d80b1061e0d4417e82e503ca01cc97680332416104427994e485cb0c3c58d8743041249bc1724743a8d22c6a172c35105ca565ca5d955f0f92207459f84cb0e8659c259fc9e30a1a59c258dc30f06a249bc58d8a1103b62e2c5aa82ef2abe1f2440e841f29c6326454d833b28392c6e1878a1103b649bc5c593410f92207444b8c9915362ba619d8b8e94c3095434687e4861f29845268b8d061e0cd4530830f03d249d45b08a61153629845aa8a4d022a0744187833706562e3c6d38b6c80a31ba4995403380a200cc06f4a61861e02c40f4807f01bd28d65e98e0d18c10c3e5bb8a35082249bc6178a4d03ba2efc03f8333158a04c467b850d2c6e205c9419311180e0cc418785271fc128d603f926894132a245948523167d27767898f251e3e22a476f47fd9a5219947c840ed81da1ff24c9c0ed1b310c96076832492f303b4a77405181da014206ec0ed01b9254e0768ae8855703b415548eb81da277235fc0ed0d7d233607688cc802303b400842c181da0b022bec0ed0af9040e0768102912b03b472e487981da494a43ac0ed1c2921a60768b1a832703b40c9440181da100242cc0ed1745204e0768c668a5703b4295451b81da146a0cac0ed03291fe60768d7289c303b427047e581da28d23d3c0ed25791df60768d9e8ee303b487e476f81da3472345c0ed0d151db60768ece8e9b03b46af405b81da016a053c0ed014d0176076805c8e9303b4475472f81da2252272c0ed09c91c5e076874c8e2b03b438b46e381da1b8a36fc0ed0dbd1c360768d0e8d9b03b4366454181da1502280c0ed24550d96076836484ab03b412a41cd81da0732062c0c5087a500a27ac50109e91c2628781d716b64a140c546ef854228e2099c0ed0266008453046e183be09f42db80a50e120d62131c01504c51b7611d81f503e60a52367c62d0c4e1d4a323c0ed00fe36622f7c0b11025177e10482428b43156433c42638042098a2c3c1f526160e7a291c50f29c914767298523096513f61cf84b5095e12142468d2687a303b499f43c38a5a090a1b0c5ed136d0896110804f0449089e0d38aee844b0d8411283c307be1472112c3610442089c119822525764082113c36104420f4411392bb1c890f4611092bb1d450f0e1e183611c4e089c70943c3a5960d861b08f0d06c2438c1e1822125760f7c96143618786088495d92c3045a0d8480143c3844239d495d8e691cee0d861ef93c486bf08ec3f281fa869f343490d924c869b0f448da83c323910d2e3318d288693521c416824d8ef2485c126431b807636b2187cc330b5a30ba12bc20b04c5092e18589928493433c84d90d3113a3e2a102c0ed13ba090a0f6c27501461fe20e2c5c528f906fe542811b036f275408e89f0831319946944111894e0442076c189257606dc0c481ed0dc21b3c10285ef049203b40fe81c50dba090c33d8397096a06fa124c349031200f42b78379069a0c440c481c50d9e0d3c1a4920f0bb908160c481ed036e071437086cf0dba0d3c1a483950bd612d42ee41ed80fe441a0dfc1b70dc21b3c1a783491a5d06de0db81ed10d2354a0dbc1890c9206240f68d5325760d2c0db81bf069a1b74102849728d6067cb07929e840b33c40c441ed85ae1e9a0c4c189197e2d920c4c24924de08140f6834d0692092c5c992d10bb2511c65b80ed069a0d3c1a48d4b0312094c5af8b4f05de2822125c249018208140f680ed044e34fc6628f971b4109261028d3b06922d941a6834f0b1a4d92102cb65040a32ec1ef8d4a840b0814120830e840b1b8436781ed0bd603b4129857916ca158c1b0834b069a0d3c1a491070e5a31dcae18287040a31ec6558c8b1a22490a102c6e10d9e07b42f58b6501da32d4063831b191d07b67028b64831303b46648d848223325ca3140499e5e3a840ce849880870124021862b19e103ae039920a80870124021862919e1010e088864900860cf4075856f18f2349c71f41118092180430192bb044215bc6ff8c79007a0d2418580eb06ba353c87e80d11cee400c86c8f931e1e41440f6804512460d9c07980290e1901a66d287a080930624088856f00d218dc338890d25760c2c31e849700921924021833d195a47046af41898ade01a431b804325760c24a39830b0c7a125c02486491bfe50ec9059584822315bc6ff80e30ade01a431b86490ce2243495d863d092e116c6688049044237fc63c811102fa) (ReplayFast.packedGroup 6 0x198c8734b3f8c72544c6944a27944e299c1398a4c944f076c5134b3ba106429415290949637045c67b827d203d06460c8819703992c2e031839e95f74b44188885a95d34b4418885f08307060c7834ae78df61a02536c04d183e248a0bbc47b02ed27f61ec800285d70bac86e49b5a30229b40bd471789ee142c5a3432784aa0c9c38b48c38be2450c7499165118600b4a7a485fa6ee0c5a255d24d09560d3a403c9b5082d18d60cd935104fa56f220bc63514ba105c49d47d9945216b451647d3940a16b450046bd8d7a4bda354c5631ba5186e30d839b1d31186e1ca914922da3cb4852891d22dd17c67d887d30d523ea42f88fa519e24f447d78491072a186c69445f18be23ec23e9cecb1f5a0f847d8475984c637a236ad39f1b611aa67d883d91d95186e7d3800f1f5517c61ef8eca86d70dacb3a45758c3634a229cc9c3048d109e0278dd6854b17e41529264853b088495d804f044a0a7421389fd0ebd109e95d804f065606bc87f875e853b4aec0278f36809315d416b8cc30be217b4a1786a903e60cec1978427048652bc57382cf07360084ac09297053a012433e8d4505f9109e16b926f198615d42f885ed084e50bc354937d2baa209c1978d1f03e624140fa841103fa0844882885f0eb233c436a83a52252066c13885388dab209c93795d50daa1e0eae38a5a8eb31aa416b926f0aea0cbc2f68427220a217c9838ddc8dab09c40cd46b785ae07cc11e88ff25a1160682183930b0233ea357c2f7184d1aa616b8cc325a217c616b8d388aeb0b5c661833b0aea1c04a1792471a264d642f5817b0b7e555c2cbc913255915d619a91808ae72ef452582dd17dd15c635486af04a914e60cd88250e75118e37d862f11061ada1d5d225270506ae2a385490f05044624b87588083010423184791d3d0106718845f1c6d00fe2bb8110800f0a9c090815d0052198c00392bb044203bc01f83951e3e31e4771403fa5760884031803f0b2e3c3c2eb8595106a1ca4037867f18f23b6a01fcee518f23c8a003c12100c60a9415386630ac211ec1d1839f08220dec57493710f9e1f5c3e987d10fb21cac403882f099a129457d8cff0daa31f4491806f25d61bac0eb850f16b649f4003803f008214e42b885750ae6358440a81ab02d2497c1d585f11e992bee03182331dfe3bf41cf8ff31db52ba678e8f151fe63b82090c22d024104d601c961b067604d256dd6630c0253b238ac4990e2a454a33ac675027a194c9194475a76a11d47c24aa9848e0e4a54dc23b25bd2a262b6890c923f10f425681950a491c4624984970d6d033648f8636813b033404e45a7a1aa031c7ad434d869a169a358d2372bb90b0605c84bf155104ce6818277277d04061a0819a817b02f41989472817b0cdc388810115121c4431786330c061ad435886ab066204cc94b9101017a486c3a98a9b058223e406882d71982038a54dc6030e2218cc09980bd0ea61ac435a926f06620a74010929724362a249259101067618bc35583c31b12038c21483b50b460344615819b26a2225c9a74a898e2201fc05e81329423374471c47118c060cc414e80170b52180c19882990d621aac50886db0e2128463018331053a008435a9101275e041a14fc07f074504ce198924b053d040691492bb053d02f630183310532040435886ab0db64a5c90d8a1126d6180c19882990202270c16486b10d560b0467081330c060cc414c810113860b2435886ab0db64a5c90d8a11017a4ee419b8a12817b180c19882990202270c09983eb05920ac4112839b072e3fec05e90b68267180c19882990202270c164856b0d621aac7ee8a1106761a3c099833703d504063018331053a005c2d486b50ad6180c198829d142223e488080211a4a23b4358813305324a5c90d801d2b4e040419d862f15120e8454d8db301a20efa54dc35b03d52a262b5860314224702512c9eb13be0bc44ec4a118c0615ac358890c8307060c7c549e38b52005c674405d80ba15720cdc19b0982132c61c49c38d621aac12a436188220d823a4c749073d267e66e91f093234e6446b4975a49a09a22f0c4250bc11dde94b877691fb15dc7fb47ed9eaa17647ab47b18e0218b43f647698002248a3acd24b0c060cc4b0d4743921e0de2356c039289515a62b18372825f03fc097453b8ad2370c94387d10a76489a321c55f044a1ec22f7c17b19ea4602275c3c529b50da674b8e8f07b23862187c3c523990ab627583fb1b79063e0ef95f280673e743218251006503564cf89911b4e270a064c0c91ad6076c06a8ccd12362e3c6b580c903b603546668e7f1b8a03545bb82d7031e549a06ac1db12ea28440ec8d6b066a2a6c5aa8337065604545c7850f16da56440058b608193284406480d516ee0bbc5aa40d5866e35ac38180c905ae4bc40c78a9b171e28442878b5b102e4a0c5aa832b26222db2064c1db12ea108406a8a9b01920cd45bb40d596aa076c4ba809b0a1a03245bb8a1103b235ac08a88af171e0ab406980d500ce06a457d8bf70ed21bd45c542ad9422076c4ba88af171e14340ec8d6b0e7a206cb38891b171503260648b54831f35ac0ed8975084a106c5c58e511705032650881db12ea07641a987c90fee1d743e2879d0192063c57481db19ce25d20c7cb6d06a228446b581db12ea2a6c260811506d24c445c38b8909e6)))) (q (q (ReplayFast.packedGroup 6 0x1341cd83d3299e532c2118846829301fc005804f048208f44288335057252bc6fe8149036606d454786d906564a5c4328397073610345014149809e090411e82b9066a37f4a578851001601fc01a927b06561b2436592972a9e052443283970736479450145039ece0f7c8cc43d39e5a0f648ae42318af215dc816404d80fe3da4026919b2b820e6ca07867923a22c4487396050a0501368df916f21ce478c11883d323a20e64a078a85235e517c11e8577105a411490b804d256a42021e9c3d31ed12a16a07867908352466937807b162e045417f41b7950a06da25bc5b918c9066670581991ca610fc48c400380063d921afc35f00264812069c4b701a52bae71d80c71da92b9e328954a95cb2f445538bd70d061bac5ed405183a6026c0284ad5838a0342545cda5270506ae545833b03551c5e17b841a83572a2c84687170a16281426591eb083610f46ad92410d8e06ac4884a8ba6ba1a36279850d151647843468e231e312b1e3758df927d12b06265841a951f553c0274a71834a28624dec54f137928fe695918093e737444f94a03936e476c00049f39c4a28fc75f49f18042481a43fc66b08351f8e4b081ff12e51b860f181e113611a565d487e319dd14a68578f8521663fd4294908487db108443f426187da098232ac6950b4507b621281ec882b105437042578026095a1edc65507b5278e24589e2934f18bc5734489817a114a097c489025d022e2b5808a8a6f49bc29b497795de255c951881510162b049b48aea92d3403462548fb8aa24a2a458c30b22391bfe03f86fe910b05f445846a583ae1a92092c029024902d68bf80b490ff026c9ad484f8842417a130c26110b1068617781a08b570b5c2d543f98ff20fe23eecd81264d182e6408976864f182c16483268f5f004418a45e79eca000c459441b8f5e2d2420f87dd151e106c5a685e7164a1ebc5a4868503ae21c23d7c7dd151e179c592816708362d34375926f028625a22f3c41b0bce25a4937832b0f5d179e501841b169a1f7454788af0171106e1988b250fba2a3c0b3841b1c362d2420f850d0bce22da402c1690285106e19b86fd08362cbc3ee8a8f2302538a20dd26f12d2104420d9245166d1f763ee833b169a201443f8b2f14064a9c7004805900a213c43fc33b169a0cac5928685100a2d243ee8a0303ba21c628593d6909f2d24597878504e62c040278332900b1f7419d8b4d066a2cbc02495268fbb1f7421089688fbb49bc20f8b488eb71bac3ad47af96922cbc5a68a03083e49b4a9345e79406556c54740e180fe02cc07085e68f5748548904749a44a591a028c5ad00a11d1623c85f08ac7158c5b0445d88ba435422f90ac8e4727ac1778acc8e3f4abc3a444f983ea13e2389c429069e0e7a175c701085d073605b8025039a48d20dcc1b905d51aa62e285c10b864b9cac141cd811e07322e5c8f325bd15a632988fe8a770ecc56383b48a6f17142e1950489a3269c89f44718c2219e2192c00f1e0502c619280b110f1112e3429317266d10e64f88a0513e627544fa8515050e1c7c89b443782ce4f2a1b1c4090b961032124d1db26d60002115d64d11f611048f2418385124c0a09ad49d10fd012e657915a800308ac95d800119e208aa000c00106c639bc09a8f8b0492434c115848b219603cc24890cd08b608847fd80450306012a000c22b18f20d8c1d0805f04560ddc09a8f8b1cde057412490d309224334245909b00022ddc966862f085b32cc2384363845608841cb823d051b0924869822b0916432c85b84a7026a3e2c0798491219a116c867856b1ff64ce46ef86030fba1c2c389882d087210dc29b84cf09a234b486186611b4602f463f42498c2204d47c5828d2576092473783630476433c0908ffa86c704d47c586112136199c153842a849304d4ae08248851b04d47c5847b215200c41d18035219e198c2b482a50fa2422c417828d06be3fec1128bc0826b04d42b7803906f204d42b792990442112c1b18ffb21a210b4869845b091a124c86590cd0bee4e84427882f1782433a225c42d15c90d8e09a856f085a434c868833f2136199c33c80b90546422c7838fdb09260d8a09ac135074510b62168f6d215110b609a8371074504d609a822ba15243441ef8f06826b08ac914823d1ff608848df909b0222125c1cb908b026a42dc159887086c70f84866422ba37e426c21690cf21a60a8c845822b257608f47fd90d1209a166c0f782210cc6157c1cb8bc1216e35c441685f506c510b686790d30cc60b5c215430191ae221209ac0ff0c0204d2115d09b0c2242a42b18a711e0e00bc1b987d1105e08ac2d88ffa851b426c3088ad481d3199429d40019cde056c84582a101e2088486780010cd60c043d587ad01d220cc639828c800300047fd842d219e39bc0ad802921160a8407882b119e2116c09187450e462ea485b8d0d00023fec014908b01e2056c150845b02461d143918ba9216e1614402866b099a1294456442da19e422c15080f10d5242a2000d0cf05ae07f4121908b05660a84110842d02be19ac18087ab0f5e485c95b8001089510b611e8ffb0482426c84590cf04420acc150810d2722057c3358397060242dc21687aa849319e41244b77821a09245b6c0bd2b012d9671a8c5c96c31cdc9ca856896ab04c467b85f0969f04c42f84b47a1c6) (q (ReplayFast.packedGroup 6 0x80c83243c184461692146c0c71e69092690c8df2845717cc9e792a2821717b4115856f1bfe042c33c8cf1007a16c4027807f072e092496a93b92226201a124c2250cf24ac4146875123d245748a0915922b6111c56b422b8bda33c42b78dff021619e401e839700fe0f049fa822b04910f0603f83970b6215bc6ff810b0cf2114c17191db0781114e03f85b1021615bc6ff803d295e1d0c4db92b10b6219e419b833505c60f045798525263a455a1fad0e5054e3e4209ad4c714dd042e6788135021616242b784911bfe0fd419d83ab0c56239c03f84532b76000484f83d52145114ea2a86f3104e1b5caea43f5826a162424584970ade00f42298c7f1a9e15bc09a810b09160e5c03f85ed0d7e4dac3114135821616242b7930d0916124424b8dff007a527496686290c5e56e46c3839700fe01dc09a96631966244c2ee932d07ea341c2b4940712ba237c0dc8b9292bb00042c691568bbb26dc2ee800082170cdc1958363072e042a1b1d581001651ca085c56f1bfe125c245930d0b1217b419a8337044212444ae941b026a23fca0b8599036206cc0da846702160d8c4db80011926501c04191a120e215ec818495d8ade37fc2c4848b05c60cdc63f86bf00fe17b412448df91be0f641eb916691bf3cac1ea8f2685e30bc452f48a7806649bcb1f8d6918ae09dc6c74879814609d411b415582aa0a9c1518f8090eb1f3c87790f120aa093480346af8d5e376a426c309042204d23c6c03928910f4e1e98b6b25ca0f4c6064767a0ba3bbc1ef90628ec33b7c80c83df20211d4633c92d1273a1d422bac1190ae91d4633c92b123d10bfe17f926f12b91c8e43a80b310f106fe09881be85c7229c13242d985b22a944ec82e315450b6639189df05b2276a391c2ef05ba2aca379d279144a0bdc391454d88a631fc2a646bb9b362d941ec8db6899312f426489c68d7324fc26589d28c472ffc000457d80720d9220cd4cf084a532a20bcc53270a106420b811505ee17c22a6caff25a11366543826d12950d363cd800083ff1d3c28a840c8343136c3c680210769058e217834c81ab0cd40b18ad9066a0d4452680d502c604c40d08115237906861a88a4d03fe0c2c26081a1167107fe2f88351149a002c2608bf905ba2f3a0b1c0d5066a0b6c19580e1084a04c40b18abd066e2b84342887082c703841a88a4d02c607fc19b8c1683ff038437a88a082c7109437a86610a1e2d6c40c8815102e20843a887b3250621042a6816302ce1a140729337141e1c24a119267258e237c5d38113021e516426c884d014259e20b1cbb317d2045416e813f02c617c41858b2081ab0cd416d894f066e045c4c381ff13760cac06a854d860e579a0ffc3511c11068654281fe81c352ec0d081590b4a03844df8a8514ce407c09881ff80ce188a067c0e1185e05642d280cf14cd068e286843682b3056461781ff03422b7419b8bd318c60caca6b8c1282b315340d181590d36068451a86390262407c69441598346318437980e1137e068456e8c63203e0cc40ac8c12834706842be8c6306a6299c0d08add06122f4c5fd81a30662304a2beca6703422b7407089bf0dda2f4a0d0ca67066a30bc5e981ff034110de0f0876083ff038421089be81c3038419a80e103ca28046178a6717a6104c0d0d5070341038653380e103fe10dc617454d886e299a070c0e1185e07fe0f481db04a252ec9ec941b0ece16942be8bfb150a07fc80f81311ed503865338c5915ba038420994e281c310a4070443785de2f4a1a9c131203e17c20eac30b2cb9033e4df827705f2033c56e84211c020682067c9bf0136033a0d0c33b18c5033e17c89bf04ee077c067873d0f8e0d4a067c9bf04ee019c06781ad03422f4a0d1c16705de075409f828703460d5435c86bb0a9a10da542c29d00651eee05187ba837f2ff40df8d2894231a6c59f4a038262045c2f8477ba44e1dea500c07f28ed259e112841a91ff1c0c9934865a4360a5a1e0c3c1000111d69da847521590d364db834c908f216c0af8161142120066ff8e490a8e32f239bc737066a06fa39bc5a5066a013ca00926f0a4e3b4c88641f183e21cba2e6c5c915f2173448945a590022d2c2d289670e6e2a3450088af161d1cde19a8b2d0b4a4e1c4008b4b0e6e2802400c337165a1be42d2896706760cc454688a1164516962d28b2d10ca211c54688011696331c1958b0f164657f42658b1921ee106a432c847151a20042878b4a908f169419a8b2c9003169419b8b2c8c8707940de80ad015e4c940cf45a5900216945a0864303565392400d4c5198d1cdea838b0e8d63194440046438822038459a45a58982331a29bd5a1018e1fb2281c4f30e75084e009801b042623fa206cca70d6235e21e9d1ef16e209c44d141f1852e14dc43c4149810e15ea06cc04f029201fc01a804d048201dc11e867903ea0cd419b83d31bea36b406c8a3903e2103453291da83e307c487290a52696137480290db29961cdc2bc82b306ce17ec41685a518090f4e0268149048219e419b833503ea08f403f8d2907a61034852934b299e532c0af80b913d629f407294d8881b129420694cb20363cb48b685790c8620b4385925107be45241cb913e881b01fc01a85d90bb645b48e7931d0732444a1e9c04d07a64d44628845b0a06176485290b32652158c80243d380fe) (ReplayFast.packedGroup 6 0xcdc02e81e900f601fc09b801101ce091c95c81810dfe02bc06f4181a90a54fa09bc05d062604dc02e83370c7202045a181512a7e4ae209bc081066a182419b805d00f601fc0df8535168502ae8828d0c81030894110807b00fe495c79b405dac2207a4381941b24ea01ec03f8411073e47fc112860900ba19bc06f81c9015618bc19a832b07ca0202055d6110e06017433781e900fe037c0e49485283649d403d839f23fe089408381c10d6a0cd44f3403ba4de169420881db13f62ccc0d585b9015600ea02ed611283607a493a807f00f60e7c8ff82250c1210a438186731b6a19342ae805d003a137c0e040cd8b5a311a04ac22d0e61023e2e6933080f701fc0608395011e01ec95d82210022503c066916b1d2e451c8b7856106d602548b08029070617c2066c08f00f601fc95d8011281e19e42088cf1019a0ce409b8171066a0cac57981811b6e05842498ebe83034d3c4cb8a48826f01fc06681e9007a33c41ca912b11e2037a066c07f2576023c008807b281e19e4066923125a1033603f8011048607f4214841124de4d440cd86f725a249b49ce8a5f1432284cb00407b811e0e540c08137045248c40668d6908360ddc1ba825d0356106c6b4842900fe104493784cb13f2243c19b89ff0f5e21744fb83a70682321c46b807a84bb49bc26587d2819b08a491884a5026e0604047839508520dc403f80c1002209741218bd519e200f42b7912b121e0a7c4788301070610c49e893fb078a056416380b9211e033446142c78cd645a212ec07f072a023c114829f27a24c7ca4284b4845304dc0c0808f072a10a403f926f168631449a885ad00220ddc0b8833b066e23541658c8504ba08a416342cba4de4d442d68171066e066c03f801118a210a42c385170596284c2ec88d707890b2e9a58c2b112e27aa163c4f307920f8498f849d06362d646fa948505a226ac9688f20845304dc047807f03022d0c008926f26a223542d68171066e31441ca842927a2123412e833107c24cc494b8a1326fd04de0c0808f24de19e4a3d95e111d6169411485ad026e47aa114c395089e05e603f948482e350541144137866e217a066d26f01821764a2a859506a20f8a047c0cd1eda15ac1ca842900fe49bc678845b06ee1244245817f257631e4021808f026e05e431b85f52a5e328c9a89407078a05c42ec8f8f21764354079803e82f3116c16b841124de0cdc05e862b06221d4c6c68a130336333c1e48340826f0b5c03f841124de1d64054833706223634ac98a130bd20cc409b858e815331fc12383b31bce119a047c22100fe05fc16b86610c5e598c3378671061602a43d3808f11461f92054c179078a176405482c7280e364c43442c7882253920bcc07f078a157c0bc95e902ba00a497a90bb079242d20bcce2f1f0e0dac7c640eb88223cfa066c07f072a15ac678848b25760a7c2488f6d01d61044214926f019a58443178629293a4b34acb8753058e05e449080a924de539437c853305de278440a8a5d142e213497e891282f303ac03f82432c2218bc96682c70c521d4cacb82210c221044060817102f2058403787270f5a58dc40a882110161f2c46382cb05b20c0444d90c7289e4022165c62f0cc20884158884d0606244c9918d6d04e60e944eb8a1b26aa2852163c8c7280d033603f83950ad633c401e848b25760a7c2488f6d085249bc9a888d501d601fca1d9485019a0974163813710490b1e9c78636819b0cdc92a80cd11e109760bc807f048607f48fe939d04b90a7ea4284b084bb49bc0bc92d1104e363452d85b90156066c509825c82f3459484f85d922cd056622c940080bf5604ac2403b8dea542a002c00500760562029c05300be0e8201dcf6d007631e4958403b98f200ea05bc58510624a447da403b807615bcb29403b892e19e41e0858500be1234249810b00760dd40e680b724360e14686800111ae06946468161053d02de01d8493091a0f0402f858506ea073408581790e92342c9a880b70f82332a0e6c911196505e624981cd27664d444128178839b493424981cd248a4d4405b940702f33ac48e491570b5a058453e40b7a49a0dd42c2805f092600ec0cb93cd02f202dc4de81910d16156c16582c6839b49341ba858500be124c01d86c90d96114c0cb93cd02f207344de8d570ab60b1e1638cf888a7124c24b831b280e472c8ab868722350f0608583a086933db433c415984fe00147b692bb070600042f681590692000c8e69073010e166c2bd85ae8693000408583c10692474475a809d0e623d5a1e0d0751dea1ccc72c43498bb2157c1a44159a06640dc81790351dca176423083e102b2124c818429f9d6a3ac41f08e20851b2f74516427f83020012111c087272e37ca101c03919b900162f68001044609fc8c28f33000a46142af9186800b0014110825100020a3489a918720ca0a0410180c7203a08f474e4005873a000400285a504663a72146c24104763a743b5901c84ff00041119187078208848c2828d06a20a7c11d901d20ca09fc126878a853f000414f84531d3a031c799445388a644d214fc335066e0a7c4c489d112aa535c19589a2851b0f040008223230e461414f872d1e664194146913508a63a7406389af05de33aa146c24104763a74146901c87830e7400092df044a0f02229c001117e40748c391851e66))) (q (ReplayFast.packedGroup 6 0x80c19792972c2a127c0448d5c818301fc047943b290a1b344bc803b00460174937856d179601fc199802300f649bc1e88519090e0e7c19784b30e3e0e4a047c08f00f600ec011852700ba21ec03f84870a4a10f421484f3290a0e7c9268225040a02f4075408f80ba008c214803b05c212a47d08527011e01fca42807b24de19f424f84b3257215b43a9839f0e2602f416a874d0be249ac6ee8918817b0b5c6ee8a3e811f00ec011805d1bfa0b8201dc07b020e023c03f803b27f602b40bc403b811e01fca1d80bd0a8e03040fa80d100ba008c19e807b085205e4147801b1bea445445184a324b2115433c8d8d1a6e0dec46082250075034602e807b00fe254c8c0885a818315b405ec0bd0aa20174011833d018244546b8942902121f84047807f290a034431b819f06124aaa0cfc1fb002a05e621483b681a350a42a8807b00fe03440fd8015076e0e4435e40d180224aaa060c08f08520eca05ec08f00fe50ec011805d0ab64b04047807f2876008c02e807b017a0cf4348939f1bfa128205ec08f0262156c1d2807f2876008c02e807b082202f419e8691273e300423284f515ca076c12880d1033e427a05ec07f2876008c02e80110f560cf2047c07f2876008c02e807b082249bc2a785490aaa023c16b80bd0ff21c1c33887530022496c0fd92990026482c4608fb5044a282205ec07b020d023e03d8107011e02f40f9807f2876096406083b128521f840848e1c818315542a4808f0ea602f403f943b04b20cbc6b8802324de01743fc87070cc2088403d80c102f2215422d849b1bde12944f988471a8d05e603d81791a41067e87082a71f1d05e603d84a301a3008c02e807b24de38b423281db01c250741398cf7158a1a9461640bd80fe50eca42802300ba01ec19e81e527f625e40cf80ad0c8611fa047c54925321524011805d00fe05fc0fd833d002e004c2aa85490a9e01fca1d948504b21d4c9d4829a8047023c011807b01571ad46904023811e01ec03f80bd073e49bc01182d50d6a041a011c0ab011e008c33789c2817b023c3678023811e02ac05e805d00fe0c4418b80d100460824a42911081a3023c0bc805d01560c5c18880bd00fe03440db938d0d920aaa0bcc05d01560c5c188808f017a01fc0bc81b7a90a562a0bcc05d0156023c319862b0ea60c44937881e8157081c0558179036e1b6436886c9038208a6214807b00fe0e7c4ba8444838302ac02e8179040e06dc36c807b24de197432c94970fe6089424041bf80ba10445aa834109e608b20dbc0ab00ba05e48c0833b011e10440e081bf09e615c447a8b55036e0d020dfc0ab00ba05e48c081be836f0174937813106a62d5401985f104f206da0e0c0ab00ba05e48c0833b011e07042b8825d123208a45a7425d815601740bc9181045b01ecaf241c182f202ac19d808f0382081c114c05d230224642f8848f1bea00e48ba8444840f02ac0bc805d230201ec93541c1a4de10a4aff4179811e18bc055807b1f3e194c328864f0382525c11240ab840e3e7c103808f0ada08a40bc80ab2a7218ea055c22900fe081c047856d048610a431595510ea60cc4055422980fe10a403d8ddc840f023c2fe82070ada1d4a103c07f03d3090c21484ab00f601fc1cf408f840e08a432e926f011e01740f4945508220cec379850d193620543f7842905ae46049ce882703ea0a241d2930e840f023c03f82d704525214103807b05a20cc419d8dfd2a1108a6047805d05ae19e49684207811e0cec09882d700ba01ec03f833103d24b4417e9485040e4c7cab58464840f023c02e81e925a20b5c8c0939d00fe521417e8331067604c403d82070cba47ea103c77d05a203443bb41e9a6ea023e214822903d2017403d807f24de0cec198825d045a0a7c37d808f1326194c53087e5190a560c26d8681002a37d40fd958904a2076c2739392811f0cec198841129ca01745aa89a7011e081a14fc25d045207a402e807f12a61044a72805d06762d540df8517051f0ecc1da8549210d097611481e900ba01ec2798c85263e2984363885f10b508a603d86a100fe01741148953132607a4937825d09e61414231803284bb0cec19886fb00ba104493794e504ba0a3c5de8aa517621bd42db816702d622dc5e1868119ed097620894e506760cc437d81e900ba49bc12e8c25181a2b2c52993110eaa202c98a84c7187a1a04019425d882253940f48331067608b402e95970df658dc1378815102e202c941825d1496277c51e8511262a076c3408a5084bb104402e833b2b2e58dc40b9283102a202c37a94e503d20cc437d807b04ba2aec561931515921a040988cf7081d0976a72811526221c3c2608c091816131c9cd88a6845b0174acb841124de1694346963729ca205c58f8b09150e27dc941931083d307a403f8011045301ec89941e980ba01fc008833b04524cc40f44229882232142cf84f30766539428b8b5483d301fc008833b00ba01ec208926f03d213cc19882070a2e136c1a9813116aa37c41a0827303b5081e02e807b00fe10441da8b3d1bea081c2f841e980fe00440dfc07b10b506061fc8de6826f0bbc60c40e79866131c52b40df9d4e3a8c44e8e30810300ac1b9405d81be0caca3f86c9066a0cdc040805d03d201ec03f926f290a50ec92b870d073e02ac12182d30b4a106c265843881bf) (q (ReplayFast.packedGroup 6 0x6de00881b68bfb004444245ef80222bd22f4c011270d1776008886e8b9b00447cd4405802210122dac0112b7916ae00889808b3f00446a6459d802237ea08bc011022d072e00881ca8b330044a52458f80221e122c3c0110c8115c600890148acb00444e5455d80221e6a2a8c0112b8514d60088ccc8a630044396452b80225752294c0111721145e0088cea89eb0044ae444f1802247a2273c011299d137e00893ec817f004405f41eb802207aa264c011126912ee008893a896b00444b844b18022260a255c0111319128e008898489430044495449b80222592242c01112b51206008894088ff00444b0446f80222692232c0111339116600889a088ab00444af4453802224ba222c011128510e6008896e885f00444b6442d802225fa214c01112e51056008893287f3004449f43e38022271a1e8c011129d0f2600889c0878700444d443c1802227121dac011135d0e9e0088988872300444934381802226521afc01112510ce6008897c866700444a242e5802224da169c01112590b46008893c859700444b542c98022266a163c01113a50aae008898e853f00444a5429b80222522144c011124909e6008894684e700444ab425d8022266212cc011139d093600889d0846300444bd422d802224c2114c0111361081e0088950840b00444ac4203802226ca0f4c0111391058e008893881c700444d6407f82c60046008807f01c5079608a8ae083b7175c4fe41c9874a134a0e0cddb05de1aba0dfc41f26a1033e25d80cf082a312452c41b790e61324298419f9b520f84733418591be455a0bfc701121905e635a8f1081d349dc54540bda69602f459d85f0817b4cf429480e9006202f469440e9844a03a47c8900121ca322484840e98ac603a4802410b8736042a0a2d34b0cf2259a084c3b9020d040e62f839e81d7004421740d18ba60cdc19a81310e6d03069d180f4817b3dac7c887351f0102c61728a4d17e20b745df40839a7217b4024839b06760cd49378063009e01f40418c510112171447993590c7e245c40191328113066cade812704e202c2041c04f285e01f411085ed00920e6c1cc942d0ba63634a0984af096a020c0d981c32266558c42d926b0206136c61d876706020ecc3b080890b32094cb34882c816707842ce81f8816356f40cd81710fe21eec09340af82ba0e32056c56b0911014e029837107463d54056823d1dca15e41208f2304420004029866b25d620b47ab824d1de902b60008f5500a60dc405682331ebe3882056c0010bda1fb42d2405d84760d7a029c0011eae3ccc0858e21000a3b440298f59015a3c8c333856508de3d440ae847b04fe017434f8f53090a17b4513405d82ba11ec15386670c3e214c95b87290ed1014e0028ed11e66042c01e8e2102ba02b479180af259a527405880010486038cadc80530fda0174248848b0c5e10b47a940b19e6600f42b581fa815f02b40578f22815b3ccc0858e211eaa0014768815d015a09fc63c8f5700023b942af85d9071902be799810b1c423d540028ed102ba19ac00080e3034a24f450c82750bda29e2056c02902163882047c5b5248502262c88d3d046101ee04d86f280e742fc1c0900280bb407c19a8b9304121ffa01dc66f0ce21d5c3fc852a8047446400f401180761b44011805d00e6023c008807b011200e4060407b81620046008803b0db21b24011807b0ee215b4328864f03f6004c37f408f802200ec36c86c90046023c3b8856d0ca633b2047c0731bfa004401d86d900ba01ec03f80890ca6264c0bd85f126622464935408980e60044047803b0db2008c02e807b062e46042f89331123206fc8529095213a128424187cf0ff62204b364073802200ec36886c900fe49bc0f2833328762164112808900e60cbc05e8722811300ec36c86c900461dc4327808880e7004401d805d00fe01cc4438952811301fc9fd80af00761b64364802300f61dc432886fe80e70794008807f066600ec36486d12876216402e85ab24de4fec05780ad290a023c03d8073007237c4935849f006501ce708819d10b5004601d86d10d9201ec03f8089002208141e1807303ca4fec199943b01661b7c32e8ddc80e701cc03f803b0da21b240448011078608140fa860705921dbc3a9888c80e700ec368802300ba01fc03940c1825a03ecac2408983ea023c01d802300f601fc2fe80890ea61c4c12140bd8ca63ee2047c03b0db24cc401d807b00fe051405e805d01824604047807f12a600ec36c86d10d9201ec114926a8183023c03f805d017a254c0f4803a817b023c058c07f0076017432989930cf1023e03f805d004600ec302961b091e121c0bf943b00f61b6436886c90ee2194c7809584811319bc95c403b804600ec058856d1b2201fca42803b016250ec04793fb015a0ccc2b680c1096625e428c83b50112017403d8713017a44ca060c0230a3e380c42a891102f213c2058c0890046017493780b10cf21c1a058c08900fe023c9fd948500ba01ec0e480b1018203442f7913281a30224aa340c180fe521404480b105a2023c9fd81c906660794a1d805d00f61b7c9a28184816301fc0478089290a079419780b1252e0b4c03f833300f61c4a044c08900fe017406087e8811301fc02e80c10022191c04793fb015a50eca4286cd12f20ccc01d802300f61b1c1cf92df1d4a) (ReplayFast.packedGroup 6 0x23b447480e101920cecacb84130186143425b83d101460f849b140c38c5e189c31688e901c2097c279833711da032447c833b0786483461087410be632741d2837b018635ea12fc62f066e189c31688ed11d214d407080c911f2097c20986d70d8d097e31783370c4e18b447688e90a6a038447c833b07a22b14568832303be1bdc1ab825f0f921fdc1e685f2872318bc19b8bbf06762a9c3d880e10c0e225a1a6cab514650ce652081151579051e3f5814685ff382c22641818ff20602179c45b14210ba63318aae85cb17b41a642d3802e27c212bc56b2ca1007600e8256855b00642c7404d809a3b0a155c54b11f5052e0a5851c853b07c4200426f883e21c2136c03d1add09ae13d85e0837b06f4156426180c6222a12ec6570b7908fe06493791841084e2d68a52840f14c4320861709e108166378c7483ef126418d849c83a336bc6a841cba2d219ac33391de82f706a421b414f8b561d3c17782dd055505060fe93b8827b17fc09e4133a93e0ba47c840c38ca2113c34481bb2c1213bc56d40338186006420d80331acd030e01980190172030c13684cb0941030e01980c3003202e450384c3029e2d5a061c2ff0067006401980c3066a0cec197813304d609b437f84650452069c1559615006604cc13580c3066a006413682290396130c3b5413381860cbc19d8335006604cc061833500660cbc19d8019085a12d419c84bf034e182cb0a84388267006418b827702661bfc5b5876b034e2d7c26188930c15030e0618141006609b400c8127029f0cacb0a8313029d050601980c300322912061c0190186032e0658338818700cc135814101860cac1988202818700cc00c80c304d605040bd82f503a21ae419b86fd08ca0aac396828718d21e8c3da92610aca48cc11241d180660064135814102f6074419b8317112612fc0e541d180321ae20bdc229066e0b1a0a0c03304d6050400c817b04520cac16881d109820f8a0e8c2d103a20454237869b0d4a5644b0a825c836f0b4434d81310c7215d41e4417b806609ac0a0817b036e04540e884c30c160cac22c8515089506de25f82e482f700cc265876b0656114c0d3961505a50506019844504d61364195844504d6136419b8205003209cc14d81a704f20a242619615040d030e01980c300321014065826f0b31032e265835e81870064202827b266900ce01980c302820cec19780ca828329fc54382710901032e00c80c30c0a0c5c10981f70d0a006420d861703561f0c58a8893098606da061c033066a275400c8ac08067030c01983370656050400c841b0c2e05ec37884cb0a1e0e444fa8bd9019608fa0a0c01908362814165917b164e578cb068b1d0282224c5a240338032106c01980c302fa18148c08115098617c40db8039207a37d4a17917481870064061831684272cc45818271059507de58f8af704e211520dbcafd0935030e00c831305ae0cdc19581b7140a0b2c593811501860504b0a8b44836f0cac00c841b20b6006420d86e70c2e05ec0db8115072206ac04d823e836f006420d817b0356112a0bdc1d103a60e42019c019036e106a00cc0190066157414e85ef0b4a188c0bd811503a20cdc30f832b0dd207dc2878b850bb6535a0bdc0190066157414e85a5066a29fc13a848080674e64019817b25765784a3d8265247620040de81b504c20bac1d1417b8066006495d900d0ea5057e2ff8dcc80af30f456583b509fe3092019d2bb259a00cc381800b00ad00ce33c80330c5218c4476804f0032161c2b8842705e605ec17785a50ca6084c23f87551b36031c0af8aeb0bb238f2213c0190b0e013c67985f102ba2cf2019c019084e00cc2638586884f109c381927b036a5274005900a80af527402b44bd852e0a6400e8d648973120413e8a8680331c042f5947b245212e492387010bd616fc00c89130fd61dbc2e987370c0912e638085eb0b7e491c4898019255a1c0495292470e0217ac2df801912261dbc25c87690fd6174c39b830d0b9a356425e8b2a8edf1fac11292df248e4d9c6eb476b845a09b450647698bda1fac20882710e0217aca178cb90192371416b8de28ecb018c2e980eb074106260c485f087b7098c47381f307b51d861a380a30ec91d263a484c8870f0e1c4a64755807223cc010899e85d30ba400041b78996188a067c0cf036d0d2e1a58f908ea74e643894227838612ca044cab715e22ab41138abe80230044044434d80220d323a8c011294d1ae600886b88e9f00446ca47498022362a20bc011082d136600884d887a700441e94635802218d220cc011083107fe00881fe8e8700448a647358022280a06ac01101a91b8600886e08e67004456a4731802225da396c0110fc51c8e0088e4285d70044175471f80225412389c01128611c360088b1a86c300441b041c58022071237fc011107d1b7e0088ade8d9f00444e6440d80221032366c0110fe91b1e0088bac8d5f0044466458d80221632162c01105891a960088ecc83ef00440fb469f802256ea346c01127791a1e00892d280ab004402a460b8022182a339c01126011966008931c8c9f0044627464780223402321c01125290c8e00883228c8300443a7463f8022464a31bc01121d118ce00891da8c47004482b461f8022458a304c01123cd08e600882388c0f004440742db80220b6a302c0111a09))))) (q (q (q (ReplayFast.packedGroup 6 0x31c25785b48363157c677800f094e20b441d8e4e82df28ac6ce40c589e633c40358069285a01cca1795d106224b44121814b06020314041414b89e6067c6d483cb22a1030ea7280c28293292c9bc8a0c80e701cc02f408383364f042da405f8bd61b9496d87a100c617b4120823d03ea50b41cd80830292017c008830e80bf14ac02f8fa30de505262f586e525b61e849c185ed082249ac295854d00be0d5c9a580a50cda01ec45a4073a85e17b436585c10b7e0e64120823d03ea0e6c6e2808311d236940a4807329361afca9781b308924bfc2908afa80e708f42f6839b285e09046e280831b4a314436585c10b7e00d40fa88e902920e642e185b300c657440398f3d1bea512c5ac8e81204501ce00691730bea50bc2f684110442174c93584e716ce4b4405192ff066e073c0d895750f52035c2928c910e72225494487ef074a096c43083f30af2521c416870b0e3a01ca0a4d42f1f6e0b3ca5795ad04ba351433e82fd24d503a6184837f1551017e0e08ddb05e2292a006c2210ba60034a1685ed285e017c38087eb19a601ac0a4824101d222cc27584e101da3a84127814b232e41fc8208fe523b2094c0b7424f9e723b546dc8f5d02df11b4064414b87be40847518aed20cd0526184806b248e1fac884406b99a633c202fc5ed0822003416b82210ba6052c02f83950736000c11d816f0b5e0f840358e4b1cbe166c0a4406b804e031c023806b0e4a1e3ca72828282df08842e991ab1d8241fc82080c710d9017e0b79197029601a454595d1285a003445984eb1eca06848ec824100be3b040a691e3018e11ac2cf83c882df052c0348a8b2ba250b400683c5116608ec5f0824f00bf138c31c805f18fe05ba127c3c5116606840a68527033a371c0648db907be40841299066834350b426d81a1029a147a0a5c5ed001a03a678690e304420f7c1e283e1215e43741cd85af08ae39d411d856f21ae40049858a6d1f2102063a68c7e801b0d3411081f503e60da400683e101d24284040829081d334e41278369001a0f841a6822101d233c42d7814b21ba0eac75e907b00d2009c325859b067a0c8c390414b81d234e4127800d03ea1ee4985807b00d24d2c1fa80b880f701ec29540e99a72093c1b4800d07be0f141a681f3285e17b4a168243215e0f741cf8ded01d21ccc7d0834f029623ca127c24f00924282127c24f069a00341b481f504420124148c3e11d2a4184ab1916522be009c06381ef010e4c2c2d788bd01e617c2127c369001a0f840f981f500920206ab1829122c90036794804906d20f141a680031e72389c2f38f0d01d2149c66980690ace3be419e85250a4e0b847d08319099e116cac08f5d01023d9c2fb87cf0ef21fec006824e86d33d9487180e9069a3b048b580c721c6012434691dd0a4e334c034852a869b50bc2f68083073637141a68a8b00d2558c27588b3047a07d435b854d1bea3e621abd26d0a56030c379811507d90d368718227a15e0f7c78640c18b0247fa008c371285a17b4a178dc500d2369489985d127060044121839f018237b40a39109060248ec26d8226802317b4a178dc500c6020c1cc85b10a4e14945f0940500210d0e1cc8395028e4b7a0acc08d0e85051e1fb833918be486c9a1858117561974075814702b2204c2728da51a4105661fb80eb0ba6317c90d8151175612942c286fd2b0230ec42d804902b2072c4f988b303e607d499081611d0e1b5441a83b1101238b422d84cc86730fdc62f921b26861604306865d09520df426d861d076615240758e47123d0c8e3bc8e06861f0c3c12f83231ebe4252191c30f04be44f41cc91311e3a16c482e859b010e404484a82250af50c3e085825f9d2e0c3c745803d06463a3c1ca8e8d1d2a097c9e886131d22003c74c432388220da2187c3711679097e70c83e11d25088e01b867883a70e14a02417b806e575cb044093844613cc2518093154a074c0bd83eb01862f142db841d014a1bd46b087b706f61d92111c093154a128c04d817b07d6030c5e2841d014a03ac37a850d239208ac21b83a50bb20c3a049c17b07d6128c0618bc5083a0cec5e4809301d616b428591c88127348c5df817b07d6030c28c809282f72ef40618bc509461a1c9cc8b530a6216e436b8a7518d904ee33c95db0619040e286809b02f6050a061ca2114d6334c2638bbe8127128c5e18bc5177a1e443f78815189901f628792a3102e210494188150f66208421286eb068650e4a11816703161a1450780930d4617e409d876100fa1c62058c5411b1101f60508222806f18bc678862f067604c4316807d0d5607ec19b87b1006e1ad405886270186270c476825e81871b6432889030cde168c12181030d3101f601c803d0d6a02c423a81f3003100de03e949d0d6a01f4313862d11d223b4058862f067604c4061803704bf095423a40378c5e00da12ac4c70a2d030e185804e80fb18bc01b807d0e9a0cec31781310d6a02c4317868908a2101a03ec6b50162189c317928100fa006401b845d25f211d203ec7b1067618bc098807d0d6a189c31684030ca602c42d48475066e1c342c485f111ce1632058c6ab0df6030c31783370db602c431783370d56030c37d833b04aa19443a686db072204c45aa8ad90be21f3408a834d0f8a298c3d2957f06620ce2061c62d0c4e23e412f862f066e) (ReplayFast.packedGroup 6 0x7ec63f918880d7003402080f50d5257443d0938310b6138c035819d07e101ae02080f5001a1aa42f5870104be17c4935803300d6358cab140ab9a6a030a050c50d01a501ce3a2830e80d3028406b405f801a013a024c00d062d010600692ba8077066c2da82771685004651684ab00ce2c4a006c00d007600343f5861527024b44024825f00be010400682510442174c3b38011227a3c7406382808023004402fc041001a2f8411d926b001a2f8410487eb0c2a4b42024c00d0b8a017a020c5ed0082003401e80ab27021fac5e385c50c2a50bc208962125a2504c0cd952702e10106006803b84762f82006c00d00e601a4024803b008239dc05580a9a17e088411d8cf10086400c87385610cc604841b58f93091a4362020c041007601a42f6800d015215dc90f800d0aee02ac1e690b481570e542f640a9844200342af85d30b2220d4394882d0e1617b401d839500d201cc0548e171e0659d40238f0912460e0c76440a9844200342af85d30b2220d439485ed00760e54020804900d201cc1f083cd218e39b411d856f26163d244918f888083012411d803b0bda0e5403480a91e9201049e88cf10916123400680b10ba6088405585610b2220d439489231f263b241f08f8e815300ec02093d100d201cc70b8e7707c239ca020c00d00d200ec2f68395009208ec02093830ba601cc6788cd3007a15bca168221015e39dc7358e710362184c05440af801a01a401d85ed072a012411d80b100824e0c2e98cf119a608847a480af0086400c98c90e7245e0ba2057cc910ade157c2c888350e52248c0578f091f1a58e498583e10b4d02be2af8591105a1c2c0579675209502c62bc88fc815f157c2c8882d0e161f7c38e96750bea4ae486040758b364e22020c049007617b41ca8cf119a650b42b7803d008223a4a17823b00ea1d5c05886cb03025744a6e95852ada0cf2055c06900e6003411085d31e22439c69490050a26157c05740418bda50bc38283050f420cac1ad81810fca24340f8844324e2184c47b403b80e601242e9806901ba02ac0069173044208ec076801b007637d4062932908b6334c0a682472b02565492f84a500820dcc734929b071a3fd2020c7cf0fa21fec41794871fe100ee0768021003607d406e807300d250b4024823b0ba60e7c055800d22e617b41108335065e037c6e580e90622198496d8cb902fe00ec2ca8f451d4217d422484cf105a20d425293290ff61f54080935f00820e349d89138820310d41b990aa81bf012403480dd015650bc2a9814d0622037c69040ed83e603740398069285a01241cf81590156560c1db87a125b631fc0a680c5062223740ca8d2081bf068474240ab80d202ac03980dd2706170cac1801b0b821bf492f942f0bda1d5c05880210a82574492780ed0662219427c40dd80d21a82024d42d01ba01cc1218069285e574400682210ba6371406f839f0ade33c422d810126961654419882b024e012408c869b0dfa391c92787110bea30ac8fa89eb02f2026c1684127a1463bfc1e6909882332bcc863930b18560b444f58a7d27864fa2080c07301be0e7c678803d01ba01a4ae88f6d0916184c61590c709d20eac6e480490295037e2f680dd00d20e5435040dd80e6090ca1795d10bda50b406f810106761bf4357852d0fca005400d808d043e07ac06e8581274a02c637e80b10d01040608081190e0250b42f68411074a01cc1218069028e48c40fe8783024d051e08085ed00e6051c121410180e6040406281190e02037c2f6942d048601a4ae88d0d06020e7c208856f02924c2c2488c2b02e905262b781491856054412b8175a69629544f5889f14f90546054849c829312342768175259d040608c8701285a01cc121806902020c0402490a31dfe49ac67883e10a32427a080c0df0bda1044034804921463bfc1ef909524620f84080411980e6090c06f95d10bda50b42f595830036087c08c8147828e0e7a08cc5ed285a17acac1808d00360054a1781810fca15bc678890d29ba49c430982ab03d6037206fc5ed082250b4039824300d250bcae883510e0a0cdc978927b0f4214b43fc81b32b06006c010821f0a024b3c15883430106344c062845b01be15bc4678c2b269629244f582d1179a29f206fcd1300d201cc00682210ba645cc93593290232165441a88370faa1c6c1b983031962037a08cc7fd0cca39e434a90c0818b01a467891f2818750045fa40838b2e5602035d13f1e5a0f7c8b7406980d601cc2f6839f018601a46d28083018a090c686821103ea579c0a8921b0daa0d0c32a40c5818601a4041806b018a053408c807300d6030c0348083018a0c4490d8da5270600343c681a1081e0f941b6847b0cc629a208cc07300d6030c0348083018a0c4490d839f0bda041c1fb811918ae1e3446080c904e21d2208cc6cf0bd903160348311243636949c19594818701cc035839f06f650bcae885ed08221c0496d92471b8a51ec48d85c30b7e0b5c18586111512244c1628601018a13cc06194e502321bac07341198a66539440c88150f3a1fbc1578149023208fa062c107118e1f92035c5ed072a01ac03480c51b1a020a062c06b00d217b41ca8073285e003467880c506224b4412f81c104823c9c48e914284830c441ca849127a2124c2578ae90c3623542da80c7000d07068b38f2b27a2)) (q (ReplayFast.packedGroup 6 0x4b424a80f901f60114123830b03d6029c1ff9022808b1ab400d800f026200e409680f900fe3d3c3c391bf008a0164053407faa7e20c495c405987fe0e4a022c6ad001e04c424a80391e9e15b40e68df50f0e006c914804518fe0422022c30b03d5006e01c800f00360d9419b81ea8037006c3158497006e48a401c8433237e003c0e18059049637f418883ff1d49006e098800f801a48a4007812b0252125424b8045003601fc1c48d1b120a329200dc045245215b4007812b0866123c04086710cde18a418487f90ab6006c1c793248037006c04692410d150206006833b257231fca6e83b904c60cd416a87070ee1011600791bf004f125c1cf400f867618e4337867111b246fcb0d80070dc63db47a2400780721ab423e40038012003400180270abe02540228f11243a020400083bf03b6115c7848461001e03847818493072e3b2470b80070249020604a8003008a3c4401393d1072a0c94784404587b2000404a804900064f44022856f021631e498583950101011600193d107b2000404a8049004e157c02280870ade31e498583951fee43040908f86808b012486d86630ade31e498582251ffa01147c64087812a000c013800f0a864f946944075810e01d204ac6490005009e00183c508ae435c78685af0ade042c9858f910a8639d2001c003009202547b68026800731e40018f6d070602ba04acf0b07aa00041ca8f030bce157c0858e1719e20124055848b046a19ac1b58f088007009c08580950006385c76481211db502560138cf10216089404e848b1c2e3b247858edb1e120f545369220804f33c408583d907c200047398f8f072a437485d855f004e150c84f90d518f2122c04e8121012901ee1ec8ec88093042c0248001018600242eb8679269601ec0588cf080f700346158a788093030c00680c50cd619e46788009021602a404e80af091a30ac53c85ad00920cdc19d889d00f63b22054c00d072a19e4004810b27a2124c6158a7905a216b4024833b13d6026c0548f10818b002485280c527a242741ca800f212d03160558008804f009c6a440c38ade00f46d5934b021639d42b790a121ca002426e8f0d0b5e0f84013864b21ba1c9c98593d110563e441fa879721ad02c624b8493091a02be004809d015e3c2c7848f0d07aa003c91040af80120f841ec90d521ba00041ca800f217502ae77f83e1213d02a678483251e19027678883e121c1025676d83e11ffd00a629e8d29021639e401492bb0442439404a800902ba137497a90c1008a401463c867905a20e5413040458af201146e08592812b4d2cae08c791cf202548728d29044a01144918721242e34cc1588029013a496478890db06ce03ccb3c9052813b0254112834b2696002426e8f050cc628e4334853d2b824dfc73c8027008a05741c69053124617543908779242e51bc699831d0d8902564119004810339ac7178e411cf205dc738406f96d209d4164406d801a52f200ac00d002901ae006821314ad017e00680ea809330ac9a5867914f900fe46e82cc80770034a2a402b83d60d9200bc3fb0e3d00565ae84ab04ea2f92004c0091cee16c480180091cee042c78790b1005e46fc8518017001239dc08590b10056117c23b90d90d5a439a004c02b002a3db40044015968e002478790e30076428c63c80432006439c04a8015013900ee0158f0f004e438c11a803b02223f6c873849302c2437c07790bf072a0f5c000403b8056424c7b682d721ce0a8c215402b807600ac0048e76807700ec7c9802b1cee010c63c90e321ce0484801403b805639dc004800d007642fc1ca80012146438c335802b1f2639dc0ad803f05a2108c53c403f800209b429790de8077438c7c9802b1cee428c0ad80291a9208d465080ef22e61c84873870b28ca59d425289e321b100ae085802a806300340df402b9f2642c423c8f930062013c8df90a3047a400c00bc56321c500268588009260a1a84690801721ce4dc43e7870b005604bc86c402ba1c60034b3a802a802f003400b853f1e8e436484980f70bf6438c01f802ba17e0fdc075401788ee117c873853f21b100260068f9302ba0024000803b083e12ea004c05f1f2605748588479005601241b980170fae42fc39590e3001201b41108225046a47fc85182bd212603c40354009a16211e40ae800900d721f404d8f0e80bf00342088f9302ba42c423c802b00c612ec0248373023e387c3eb800920061cac43e806f21c608842c582350ebe0b440059179045901268b990e280771084000401786f62c2a00ac0632576090c1ca80a8801b003495d8015001a1a8401980190c2a012400a8017008217b4899800d285e049c01980190c2a0e5401d93d1095d01060a5819f22cd005e69c800d002e010411a887e8083005c00a800d0ba613ac1e2800321c608bc06386de802f005402f80410d650056a16800d002a1aa403587a10bd61c0418b4015801a01ac14792bb0eb200cc0578015002e00e4ac183b70aaa1a4c0588705066e0cd43fc80811b6a05347cc86bd015502c6006806b015e005418b830d0e021e9c15f40af80d600340fd8549076e0084a20875900660a3c95d82d70bda089420886cf19b24e4c0d5834101a22ca2035c04100d6017c00680f50d5200343d085eb0e024602035c05f0082003407a86a9270617ac380806b0ada) (q (ReplayFast.packedGroup 6 0x5c201dc04d201a410c2b6810b006a16c401f402180760084330804d0ada403408580350b1202f49688337066a0b8caca8c7f049a0cac33082ad00020e6435f88b8817b52bc01fc2cd15fe00fc0dd81c30a9e155405e8090807700843308b6d00990086026856d00761224026900d04464ab42c48603021600d46b880db28e6534c010856881b701348068223255a042c19781051e0213cc06d4105809a510c2c4900d293a099496680cf0c0615b4085803525ba15a4a5786db017a21341c38399020a00040b884c102e90416109821f05de177206dc04d0b124034a4e8265019e180c0318259029e07c411b81eb013e0412067c33706560d8a01dc04d006a00eca2040bd8ab60ebc02f8d0880770134806823d019e02f401d843b03e102f606780bd01b608f4026900d0ada033c19d854d293a099405e843b029e1094085806318360a0c8b884f305661cec43c8b5e81b708f4026806301b600dc29588390de5036e026856d201a018c2a6843b029e20e416c40d9ab0a05cc19e40cf817a08f403b804d0ada4034085803500c60cdc19a82b905c6036447f81d5065635b406d8151019e02c42928282819f23fc2a781d5000234240dc83ad019d0546040841105d1036e05e82e081b315b4aca824702a2139c5b380a3046e13cc0e68746817b08f4026900d017a034c15c82e30499034e0ad939d25a102f611e804d0ada4034085843b017a0e6434c84f3077a0e9406980d911fe07542a783ad1a11036612c81f1029e4ee413e822b0ae5034e06782590d1e4ee413183ba819f088c9c540bd809a4034111949d047a15b4308810b073a10441328259066a23fca0b81d5065635b40e78081016201bc00a82dd1b9202f450d827507f102f6ae692c710ce2074b1b4015802a58943749637102e210435186850d062ed2058c3ad00bd01be03780bd04ea033a040c21101b2034c05894d70101036616e80ef014e535c09340cf870250ac13c40bd80de2d8ca158a94809b036405e804d0216018c2d8804f237e07d433c80db27324e741ed92d10c4a033a06dc281267a4d2c07082fd019230c41e480db1085036605e804d0216018c19b8335065616c48df82e30cf24bcc10280d9267a4d2c2ce80c913ca21e206cc205049a1cd413a8d6a817b16c4026810b006a46fc027948d03ea19e43c6813108e6299419a82fd02fe49aa026d1bf009a042c01a80bd093e496402785b103ea52bc6bb890a817b01340858035038e36b2026c10b006a46fc02680bd0cf20364180815b0b620cd415c8df526da09341188c95028b0e64a8a40d9817a46fc33c810b006a018c2d8814503ea299406c819d20d213cc93584e716ce21e40a8419d866a4b4493540d99216410c16793d3007e2bfc36486d9259e0ec40ce8714817b46fc06c85b102aa042c05e415582aa00a206cc04d237e00d4031804f047a07d433c914f02b60ae406c824d061e17c424182a510e901368df810b006a018c3308207009a03641818d2926960744027823d03ea453c0bc823f07be1342181c20701b2018c0268661237e4d2c0e8830102f208fc18e4301806a013c11e81f514c9081e02791bf06020744a07934b0cc200d411e81f514ca0c8c1818206864708f401a81f514ca46fc03182b9049a0c761ef830e860346fc0858035093e4d2c027823d03ea111c18083038cc20cdc1294301a696198410382b9049a198c26583a885e3094412642e980064c1203cc6c100f10b86279828285ab1044196806309e60b540018dce85ab017c001883c8507000c690414d850634a417980c5029a0162155c5ad001108160a882aa801b00341024089801a022202bc00d00ad09560068254840f003410340cf801a033a168c00d0ea10b2600687d8857f003420b42b7801a0f4a158c00d0c690ab6006841883ff00340ff40d5801a0352070c00d01c10aae0068352854700342d24291801a1cc206cc00d01b10a3e00687228507003480f4281801a3e0a138c00d0e2509b6006860884c30034893425d801a103212dc00d0d990966006858c84af003434e4253801a1a7a127c00d0ce509360068658849700343234241801a0b5211fc00d0c8508e60068640846b003431f4231801a18ca117c00d0471087e00682b68177003405d4213801a21aa108c00d124107ee00685e883e300345c941e9801a35520edc00d0b31070600682ac837f00342c341b1801a15c20d0c00d0b8d067e00683fc832b00342a84181801a20a20bfc00d0a6905e6006853082ef00349a84175801a14a20b8c00d0a2d056e00684f082b30034a644151801a532a0a6c00d1c19052e00684de829300343834147801a12ea097c00d155904ae0068bb6824f00345234125801a3072090c00d16f9047e0068a16823300341e04111801a0ed2084c00d074d04060068aca81ef003451440f5801a310a079c00d146d03be00689e881db003461e40eb801a2e6a074c00d04b1037e006824c81bb003411840d3801a2faa068c00d16e103160068be48187003454e40b1801a2ada057c00d14a502ae0068c368153003457740a7801a29ea04ec00d188902560068c70811b00346354087801a3152040c00d180501fe0068b9c80b3003463a4045801a07a2013c00d17bd006e0068b96801f006c8df800f004e04c200dc01b24521ab401c91bf001e1e1c0988f4f1bea) (ReplayFast.packedGroup 6 0x9c049807301720cca062c027018a0b5c00882230a5503160628027866e0cd419580110956009c19981d7003e12c2062c011045e024c06284ab0a4601cc19940c581260044117833b0c9e539205cc011045e0d4444f8523036205e4047c2d7273a053a039c011065e12c400883350126078c19d84ab004e007e342826e8023007c19d8027045e0044049808f02f201cc05c80c501b6033c05185b903c21bd436b83e10bc6212c0fe82c105ae52bc96840db8a1a2a4a067c6f50b72028c0f6818f0e7e19ac42485e4818b00440674073803e01cc0088093004e0cec4d38aab2625007e00f80c5004e004404983590f8e21143e4873f011e05e411783410dea345c0f640c5811e00440bc8093045e38045ae401f811e00440f08027045e0b5c06286c10b72209c5ae850b0b5a11c400f40c5811e00440bc809303c2009c11793410f921cfc0628d151022058451640c5811e00440bc81e1004e29d45ae4073811e00440bc81e1018a009c06485b900e629d45eb40738022024c062802706762a9c2869312802301cc19b8a2d00220a3426581d5017100460088073804e023c039807d80660aaa039c08f004e1bd41178335065601cc46488cb140e2a4c5a8850f02ce01f408788b680e701cc05c830b066a009c06d82750b721e2443081fd020b001c12140db804e207408292a280e71a6c04784cb046a01ca047c08f01b60cd4082c3371111036e013822f012609f40008097a732017a047c0270212023c00580970172359c05c80db004e4a8c40d884509960b241354097811e009c1178851012609f44068340811f023c04b8baf01b70cdc067c109004d025e0478a1d012e528c50e4097804e4a8c04780cf01b62a8c1a2809304fa025a06dc0272546023c46988d1102e4a0c0f08bb901260cac5d09337021e01f2067c81b0e7a0784013822f160a09ec50e80670b7607e404f88e51749023e013808f0211025e1558026811f023c04b83370023009c589827b066a2ac40088838812f023c19a8027012e033c5404097811e0cac0138251018a08bc04b8b07019f09ec1554097a546205c4209283102a1ecc0f086f50d0a062ca1c9337141e508c93392c7012e03c46f9828b0f021dfc95b882b0246132c310408f804e4a8c40b8841250620643d2881503c2031406d808f0172505c06a830b019d01f695188172506078403e8113266d023e32284cb111e0cd4013822f0cc20cac8798251222e023c19b8df6811f1ecc37a818b0d0a508ca1c943d141e0ad496385f9011d036e06281fd0d1e036c38180d506161f7206dc1fd004e4a8c40a80b90c8a132c9dc832b004e1bd450f8a230b6e50f419b8a2c818b031419d810b0956036c013822f020a024c0f19637102e210419791370961042e06d8027020a04269898092818b036c0138105012603149898332820b031419a84c713b1036e26280b909e6116c0bd932e818b031401386d701b614240eb8027045e58dc40b928302fa116c2588117266d036e06d83190a12131406280270b72075c11796371036211439e881525121bd413a92a903da21843b192bf0bca51bc2bc855f0ef503160eb8027045e1424b1b88210f96031408287cd012503160628105866e036c0be845b0262075c013822f0a1258dc40b87e72506149c04d8105145a0cac0c381671775041604d85ad07d211e47f040db898e1282062c2d7098a02e428480270126036c06286fb006e19dc9898653029d036e0139313085d031604981d7004e08bc284963710421f2c989809305ae12ac0a78be3273a06c2034c527080d01960328068804f08bc0138093066e036c06240f78136068a06dc10906560cd40958bcd025d009e07b8211004e131c0704027899602e41a88027134e4e6c06281f12a4d009e1a8802709ee036c12b81f1051e000206dc4cb01720d4400c81792a7a07c4a7240cf836a1682066c00704bd01de3c99655070a070c21881c9081101ce164800880c7116c0a6404d8cf619e43268c10807f000c350403b8032000a01ac25502fd00961c4802480430084623822901ea00d4566803b17ce2dfa01dc021188e08a407a8425006a2b345ad88170fce143c0a480cd00a2026c1f38c0f00a60e9434b911500be07144dc8327277100d607a8021188e1b8464c88171082142c1979137181d00be08e8c9e80430cec566833101ea1bd411488a1181d005612681a505ba2fb455c400780c60134806856d00420054017845b00e64e34471800718a100be01a802f009a162401f900d0042018c187810b07be05144ee4035809a4034010856d002a042c01a402f809a4034010856d002a042c0179161006b180431d848710b500be031804d201a00841878f2b005e45ac2c49019007e43c452794430442117c4548373228e1f441cc882f026a521a00ac04d006e00fc01d8063201a0084187856d0c22042c01a94430b1201dc93580cf259a02f4a4e826501b604140bc833511fe075416d82111ada04d48fc80b10029036ea4e826501b60ada082c287032a036e19a88ff1ada54542e880b10a49033e789815721e102f60b98328807f00ec010804d0ada403408580350b1247dca3985f1052a033c935832f007d00ee026900d0042042c01d8603288616249ce94af019e02f4118926a817b0dbc0d981c30a3635c419785f124d600fe0bc825d022a)))) (q (q (ReplayFast.packedGroup 6 0x2dfa04bc4cb1419023604682ab012d023603e833504a501f603e8a9f0996275a03ec1e108421d6c40b884100fa023450c8099915e0042046c5ad0a1e036a03ec09701d50036110800d0066026419b807d00fe023441c8335154101f604e807d023d027611080330132019c155800d00661bac21080a1066a030a03ec22100f902660438221001a0cdc21680dd006629d4360826e812f132c08f408d885a019c50d408783c20774013400d8042021400682ed00210036043808d0842008401991790aae0034061408d806600242d6808d004200cc043808504da0b9404b82f91435025e136800906820f8416a40958996286a03cc42500f2290c064408d8066008404381df084602349a087c9103a59c403c85050191023604384230042021401982fb05c20d02043c021010a00cc06e80090b5a10b419d8445083e025a042c9ef221e03245608085066a021419b8b03090a00cc5638a7e810b00cc0048021090a0a8c21280790b5a2c0a03cc50308c501de12f85f102ba19fc013406b8df60cc43974065816213a202cc027146209f4079402d8022001c01682f505be0bdc013805922f628ec053939d04ea286a02cc011066e26d4032823e805b00b419b80d3136900b60088059058e29f413a82dd005a2e7c9ce8c0480cb0b5c2ef92d0805f000c935400d81c2019415180210df200340ed802705a2070417c833b24c6037c3e487bf1c0210441b08ae700ee10f4022400d854600840178021054609dc03286f903c6132c17c806724c603343e4881d00d60c549cd95db067600340c0406b80420a8c13b82f900ce0cec21083411c0202cc27b808701e20252032c2a3004205dc00c833b004600bc26082f9278e0232017c33b014e218c0084023804e130408c402180420424010802f014a039a010c02f0046402407180cf03c2068401080190172093c6f080f70eb6206c39e806500d6019c260921101ae30d405589070132021404f80a30b5a213c5bc83a501e901ae0108019005e008c80482ab015d008e07180cf03c200bc01080190172093c6f080f700f2295c057806b0046184409d4079819e07840178de10342093c299881b108a1cf440a880b10321e9401080190172019c90880d7035206b4051809d086201e462080ed16f6576c53a8bf30d860b9c0a082ba813b2b9c010407984ce135c26a8079013903de12781e11bc20684299881b0e7a019440a87ef00be09fc07b8067242207e404c8c231852240404240f794a202bc3c88a4a81e319440e940e3819e02e40108019005e038c28c828281c7068494780e3158e026c07840e383c24a3c0808acf0b5a29d43608772819f033c017c021067603dc14f8331002211940b3802f01c6093c08886f50e1e0454013402f82221bd44d3824f005e0f0a07bc0210676006407b810301da269c084c0e1098e02ba081c1031592269c56284c713bd040e21286f5020503de010833b003202e412795970662004407b8109020205a427d809b0eea019c05741098dea05ec44184f3254620543b187b30fde1e444028abb15322b0c93085cf1f7a2aca07bc4cf2b2e483407b8ac501c205a437a8cf7116d03de00884c7015e4a8c40b928327d6277a078d21114ad0216a0f881510161a0c1e383df09a64d4c539808508d6360a067c20302220296067802198ae03c405c80210b1602940848027037e292c07b8ae28213132c01040a58042132c01086f101e202e42c582c5049e009c07b967118b61d8c0528a0c81ef143428589df0676295a052c1bf004e008437880f10172162c162824f00d6066caed8385118a0c54881833b074a277c28680f701364b5c0d48f270d820914a554021858a03c412780b9038208a452a8067004230fc37a8229189a13dc40a8763046e202c5bf809f0352029461380f5074a4d4c9b48c470662303a07ac5cf0816440c12583990d6502860f080a081e303d408880b903d202bc03383170199036e3538010819f006415540b98546033c06d832f06622a1c00880b91661036e58f82a308fe078406d833b003e2cc206dcb1f0546036c23f40cf88fe27dc0ec82a301e22cc4067801f163d03c60678b1f08fe0a8c19d80db8dea228454340cf819e0cc459840cf83820aac15140c5823a0bca049c2a70ddd023e2a3854f0afe160c47f853880e735b4489402d802204e438b4027811e0fe40a386f5005a058c03980271322102c20a85b702d60cc42294027812603140134097879e0042039c093018a025c013c147083e009c14481d700e60d7c0b88876818b023c1fc80270512075c03981472ce2205c9418815101600b40b1833108a638cc5694093811e0cdc1fc408f828e009c14481d7005a0c840b14073805a058c01384fb051100b60a3841f00e60fe401680270512023c049832b08a502e630b889a8127535c008408f804e0a241168171113d00b601683f900e70cc422980270512075c0a3841f0a1a59c4039881709920044941851080e7009c14489a7066e08b429594e2805b051c20f8027051201cc44f802d045901ce0168073045900b6013828916b6205c94188150f66143c16d82510656114c3848997141e4cdca118df30f02023ca6b802d01e21d2a047c1470dd2009c14488ab002101ce013828906a2148c04781be804f051c19d83f9066a0b14197801f08a5004600880c50956) (q (ReplayFast.packedGroup 6 0x22c0218491020616b402883a1004604bc19e81a1115e50a42fe804480a3007424880430022022c00d803700760c2463c80f70006036c069800705ae10441ca80a1025e051408a8fc31fbe38e40b78fd8803b006c63c80f70006034c008803b0612036c09f803d000e0b5ca3d801d0742008c0978057022a0a1403581330552040c3cf879d0eba1f1402888570221008e05083610842107c1c2802280af001c1d0801b2bc203dc0698011025e04540998091025e0d1c081958501b205148c7816507121e5402b401d8036004401d830918f203dc00180db01a600f416b8411072a0284097801d022a0a145ea82a901ae4edc3cc40a181a604fc19d832f0206051c162850b050e1a1418f898a803b578400e80918402018626080d6803b001cac2806101b1006e00d801d012204240084091800e000c02dc095074500be16b804900520a9c32f401d80360b5c0108011230202848fe401b805e048400e813700365234678885a80b34a6495d8547292d007601781370042033400e8149003e4aec119956280430414010401d803600e407e80c300222d64086800700b20cec09480e3032e032c0c8805b0db216cc36980b3264a00740a984fd012207d4256837b1e620b1401880bb074a183c30882af0f3e1e743fb87c507de0d5461384cb1495016600d803901fa030c0178b59000e40f409680f9003a07d40558691067a238415884b30d921c44138401da5761d7a00dc137005e17c400e801b01a5007609b802f0022033404f8027037e29c4063810503ea07cc0a4801d1e523cac0e880ab00b217642448f13050e049c0af80bc826f00bc090802f062e258c18881370f7a0ac20abccfd0c2e563c30c81e4805f00bc0018007062e054668d8095812a00fa0a7d37f07be30520a6c23b01be017a04cc0c300bd003604c800c811b02340064025804a0032037c25100dd052e4c8800c806b094401a401784a2005a019c251006505269ce800c828f094415b414584a207fa0a1c759001905060cc800c8277094454d4139ac42003209bc6dd0019007600e800c826b098c006412f84a20972095c969001902d605a800c824709a4006412184a2094a08fc8bb0019047612891088233353c0064113888e0032087d14f0019042e12882408213094411f410384a208e2080c251046103de6c3800c81eb299400640f384a20a72078c1af001903be2ac800c81db200c00640eb8d1e0032073c2511131038e484800c81bf4ee400640dd84a2067a06dc2510329035e128817481a709440b840d190a20032067c8ad0019032e479800c819323bc00640c3a732003205fd291001902e6132800c8167172400640b184a202fa057c20b001902ae106800c814b094410b40a3a4760032050c2090019027e00d85f0813b4d0c0604099800a4ee41b0404b830a237c02540978cf201cc247921b24bd025641e805e8117022c01b8cd0810f001c99d4021844a007e00f8021010e002c5604087810e006415182ab0131021e04b80950042021c0088335150502660438021012a0cd45484095810e025404b8b2702ce0b2c15186f50285025e1958020812b008400f81fb01320a8c2d6899706561152010c01103f6007c04381ab00420bbc1a0950704b5021e00f81fb00220cdc19d802105de0a8c0d5813700420a8c25c8340803f0a8c37a8095003e275419589f502ce050c013401f812a0a8c043832b067627d400f8a04812b06fc01082a3004e10940d5873a8107088419b8703065649ec11281b3036a025491d857f0b922be42b694410026020c6d8821c812b1c0c9ab8675122a43fa046d39d0559021617b814a804b440c7418024806310441d08031070a0d8203fc6b904e609e40d3829a80f30cdc0138079014e108403ec32b066a049c00894d701dd01e60138275001216b436b833513d9014604d85150319006e0ae80cc801b006c0068079170210a4028832f153200444578a0c80f3006c006842902421bd419d83311532228403c400d8656003200dc01b012e01f200dc07f0192006c042931309e6141c263817b1435021603f80c9098e009a03fc07f00a20214197801b262609f428588971541021603f8051003610b4285832f083e1114a72889b05ae11c203fc01b06a2118c9b784f305ae0b1446d955e80370374042807f0df2023406480950676269c061880500350256042809700fd0236263811e810b1a6c0288085065e030a042c11f01ba1bb4008405180a2003411c8b81010a2a8403f842d00fa4c8c3e4881d14362e542638651019231345cc94051ab634641c586931225021603f842d084a2242028c0790d0a014406e808704dd014600681e100a20484210875b10421f2c08f93ff002101460f0801f00f1003603c800d00a101f604a809c80a30cdc50d811f004e0cd402889d6801b003404680970139003600680850616088c006808503aa2e5404f81e7001a0214a0b807c813f01e404f868505b609ba04fc0dd066a030c2108bcc80f32dcc04f8b7500f20cec54b4079866e0adc5b580d100f212d204fc4b5013e2dac15b8ce6813f282c0068085098207545b7409d80fa2e7a04bc09d013e023404b409f813a0cdc5bf409d813e0cec54f8351013a03aa04fc33b0996047c1a889d7013b209c60c409580fa0252046c07d066e025203ec0cb00fa0cd4046815b19ce) (ReplayFast.packedGroup 6 0x3fc6fa8395037a005c16994070202431a001c0010072007c096822501fe086463c8087073e317c0bb85b504f600fa000c00d066a001c00080210032004c00081f5001a0cdc008832b000601e4004801b10aa23fa00dc1d50e0618443ee808f1856366c04f8db700164b3416e811d07b21aec045804d01020194037400980020034009800300f20cac00c81f303ea0cdc00882472b02565404f82f71856006c107904303060e9492f82470f7207346cd85b515e6026c14840038026003400c81f303ea0cdc0019417036a03bc06480d50c0216a403440038002004c0618019001a0cac07880d1066e004415f8637003a0564001801505ee0b7c8928a3b01ca28ba001c0090006008c150865e80473bf41ef9084803b000400680d1066e0cac00880c3057e18dc04c867e8033000433c800d003201e400083370022007401a80270052008c0ab85f0804f09d439a82f7036e00b200ec0130002004400683370656006403c802703e607d400e849f20d20e7c1d192970672060a013c0e70036055200ec00d003201e4000832b002201246cd809f1b6e0bdc01683d90b5a02a40928bcd01d1006e00d82f10be100660008013001a0cac0fa83370022034405780c31162006400e82bf073e37740158027052e0a642aa82fe8057189404f811a803b0004008800d066e004c0fa81f30656034405780c31162006400e40278c6e0554049801503122baa00ec0c3093e3774220843f023d006615f804900be00aa009c0190002003419b832b003e020c95d9441048e004c10d80f11aea0e7a00cc011000200341958019006635f4004802902aa012411384dd005e4a5c06685f11dfe425c824909d26523244023857703de01d200cc00d06560004008801f0106030c15f801d0032579c6284019801a000406192bb06560062011c02f0011007600f832b066e12f410a863702aa033403380268033127c1cf9297013900060068335003a003400c8011000200cc185830506560cdc01b863904ea00d2000c00d00460c2c18280090022006400e832b066e0d6c1ae86390052055c764800101e60f7c6788c148047006400f804f044a35f46eb40198022008c006801d066e006411d81f503e60de401e4019803218e400f803504f6045c69484f5036e0b1a01bc07f0b3a031435c403580c60382011c00d066e008c006801d0616004411d8007001218e401481571d9238bc7c88f6b1baa09247bb4023801a001c95d802300760e7a011c00d066e007400892bb001218e426e80292a4a089402e933d006900760068335001a0cdc00e8007001a0e8c1cf803b006e008c63f80dd06ba1dc2011c00d000e00741cf803b006e04ec112801f060a004424f92590656008c0a7800880770c2c183801f114a089201bc007003a0e7c01b823b03ea07cc09a80eb028200ec12380ce8077044c24f4037800e00741cf8313006e31fc2b68e7d025500de0088007001a007400f822506260af422d8c3b006a0e7c1ae90ed01864e6c01b4027804e09ec03e80a6806f02d41b683e509d6198c538403580124ca460a937f00520dcc3e787791be615147bb401d801a0cdc00e402b80a618dc29b809b0111007600e800d2576001c008832b0006008e03c830b060a00c431b8275011222bc036401b8036045413a807e803b31e41ba83770286003495d830b060a043c08980ad00e214940fb401b84c20454044400d8036003400e8039004600841118679259a4d0ca25802b19b2380c418800724be3574083402b8036007401186790c52360400680212686527401c8007073e16140158097023900ae09c80c90d6202fa011c01d001a006c011802b000e08ec68d839f006e00d404a4037801e578466c878d106251ec06f82eb024500ae011801d001e003401580071a360e7c01b80d30d9e0e140304037801a008c0a68d1a80570034011800702a1008e00d801d001e51ec01c800d003e013c00c830d044a0e7c16193430b9603fc05b802b0326348200ec043004600d400e801b007600dc021961b027a4ab4011801903e60084a4e804480870074006801b000e0e8c011803b0c52360402f83ff107a03243ed80d28077006c33c801d801a006c00e80230032001c11d81f3007619c401b92ad10aa586c68d839f0c021b8c06e81188077006c01180190476007401d403d81be04d4075805f2315008e003800d00b50076006801d000e0e8a00ec01b004600dc3378671000e007400c823b0612104416b80f701b6034c006839f002202841f2833d021620f492e87e48047006c00e80190476006c006947b000e02e4069839f07ca3a2441e82eb2c2614ea00ec00d000e0252006c01b003a0d24678801b00060064184801d001e578416b801106ea00f4003833f0742124c0bd803906e22d6407e800d2b0a008c06d403d80360074249817b000600441ba80190612003ca3d95e105ae104419f803916b203f405c95850142036a00ec01b003a19e42b5949d259a088c01080030032010c9d5863d007a00d4022c0af0196028c06c816d038648f2021c01b0006007433c808b293a4b3411180210922231c003804300ee0e8435d858501a601cc09c80ec80870e54234805f01860184069403ba8f600d405c401d803a33c2000c00100f6002200ecc79000e006c008803b06120b5c07b800301a6036c00e8611006e))) (q (ReplayFast.packedGroup 3 0x4c46fa80fb002600141cf85852c8a16048218293107a4ae453b8b0c800b003403c80010262124c1b88015000a02140254015800204c424b8049259e0e541698100802700440018009002602641d14013801a034408280ab0656000496780ff01f604c40fa8337092e012424984670296501c02081cb011a0052004c0030042000c000800d1e9e04c46fa8009007237f495d8059259e48a44cf8055073e44ec82186d10182317c19b8024801337d40988f4f1afa029410d839f0cb60ddc18d91f08007003419b8003047607d40008039001a04b46fa8f4f001e0d6c2be80f501620ffc1b8800900620012004c1310926) (q (ReplayFast.packedGroup 1 0x19e4a4e8e0f0dc6586c7a7878724be01ca002c00b0e06003c18595e1003e3d3c3b68224800700040068011000600240828337007207d46fe92cf1e9e) (ReplayFast.packedGroup 0 0xd066a001c000800d00061c0c19b800519aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37150 : (runProg 6 (evenMask 217) (s37150,get4 s37150 0) p37150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h48 h76 h82 h86 h88 h90 h94 h100 h102 h108 h112 h116 h118
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u86 (R u82 Z1107 82) 86) 94)
  have u70 := (R u94 (R u86 (R u82 Z1119 82) 86) 94)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s37150 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3704,(R (R Z7317 u88 88) u116 116),(R u1 Z3 1)⟩,⟨Z937,(R Z4934 u76 76),Z937,Z937⟩,⟨Z2013,Z5650,Z2013,Z2013⟩,⟨(R u113 Z2946 113),(R Z6696 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z188 u76 76),Z4008,(R (R Z7488 u85 85) u118 118),(R Z188 u76 76)⟩,⟨(R Z1205 u22 22),(R Z5059 u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2155,Z5960,Z2155,Z2155⟩,⟨(R u63 Z3126 63),Z6811,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4521,Z7597,(R u65 Z446 65)⟩,⟨Z1418,Z5220,Z1418,Z1418⟩,⟨(R u38 Z2357 38),(R Z6160 u116 116),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3295 127),(R (R Z6949 u70 70) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z682,(R Z4813 u90 90),Z7747,Z682⟩,⟨(R Z1788 u36 36),Z5463,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2634 113),Z6436,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3524,(R Z7082 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3764,(R Z7359 u116 116),(R u65 Z28 65)⟩,⟨Z970,(R (R Z4968 u76 76) u90 90),Z970,Z970⟩,⟨(R u48 (R u38 Z2045 38) 48),Z5725,(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,⟨Z2989,(R Z6724 u70 70),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z305 15),(R Z4092 u76 76),(R (R Z7509 u88 88) u116 116),(R u15 Z305 15)⟩,⟨Z1291,Z5101,Z1291,Z1291⟩,⟨Z2187,Z6014,Z2187,Z2187⟩,⟨Z3198,Z6844,Z3198,Z3198⟩⟩,⟨⟨Z481,Z4692,Z7619,Z481⟩,⟨(R Z1470 u30 30),Z5251,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6264,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3351,(R Z6974 u70 70),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z726 15),Z4843,Z7778,(R u15 Z726 15)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z5509 u90 90),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u113 Z2743 113),(R Z6486 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3572,(R Z7104 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R (R Z7395 u116 116) u118 118),(R u1 Z89 1)⟩,⟨(R u82 Z1010 82),(R Z4995 u76 76),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2113,Z5746,Z2113,Z2113⟩,⟨Z3018,(R Z6765 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z353,Z4184,(R Z7538 u88 88),Z353⟩,⟨Z1371,Z5136,Z1371,Z1371⟩,⟨(R u48 (R u44 Z2249 44) 48),(R (R Z6048 u70 70) u88 88),(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨(R u63 Z3238 63),(R (R Z6881 u116 116) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4751,Z7653,(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5300,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),(R Z6304 u85 85),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3399,(R (R Z7006 u70 70) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z750 79),Z4887,(R Z7817 u118 118),(R u79 Z750 79)⟩,⟨(R u38 Z1928 38),(R Z5536 u90 90),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2837 127),Z6572,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3614,Z7137,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z139,Z3874,(R (R Z7431 u85 85) u116 116),Z139⟩,⟨Z1174,(R Z5035 u76 76),Z1174,Z1174⟩,⟨(R u44 Z2139 44),Z5850,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3071,(R (R Z6791 u85 85) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z401 u70 70),(R Z4396 u90 90),(R Z7563 u88 88),(R Z401 u70 70)⟩,⟨Z1399,Z5177,Z1399,Z1399⟩,⟨Z2329,(R Z6100 u70 70),Z2329,Z2329⟩,⟨(R u127 Z3261 127),(R Z6922 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4773,(R Z7676 u118 118),(R u44 Z585 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5436,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),(R Z6378 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,(R (R Z7031 u70 70) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4913 u76 76),(R Z7851 u118 118),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u38 Z1944 38),(R Z5579 u90 90),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2882,Z6628,Z2882,Z2882⟩,⟨Z3651,(R Z7168 u118 118),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3730,Z7322,(R u1 Z9 1)⟩,⟨Z948,(R Z4953 u76 76),Z948,Z948⟩,⟨Z2025,Z5657,Z2025,Z2025⟩,⟨(R u113 Z2955 113),(R Z6706 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4052 u76 76),(R Z7493 u88 88),(R u1 Z201 1)⟩,⟨Z1238,Z5066,Z1238,Z1238⟩,⟨Z2169,(R Z5976 u88 88),Z2169,Z2169⟩,⟨(R u127 Z3151 127),Z6817,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4532,(R Z7602 u116 116),(R u65 Z452 65)⟩,⟨Z1429,(R Z5224 u90 90),Z1429,Z1429⟩,⟨(R u48 Z2361 48),(R Z6234 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3317,(R (R Z6953 u70 70) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z694 u30 30),(R Z4823 u90 90),Z7755,(R Z694 u30 30)⟩,⟨(R u100 Z1798 100),Z5489,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2656,Z6448,Z2656,Z2656⟩,⟨Z3542,(R Z7087 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R Z7367 u116 116),(R u1 Z37 1)⟩,⟨Z978,(R (R Z4976 u76 76) u90 90),Z978,Z978⟩,⟨(R u100 Z2063 100),Z5731,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2994,(R (R Z6729 u70 70) u118 118),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z318 15),(R Z4097 u76 76),(R Z7524 u88 88),(R u15 Z318 15)⟩,⟨(R (R Z1309 u18 18) u30 30),(R Z5109 u90 90),(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,⟨(R u44 Z2193 44),(R Z6021 u118 118),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3209,(R Z6853 u116 116),Z3209,Z3209⟩⟩,⟨⟨Z492,(R Z4736 u76 76),(R Z7628 u118 118),Z492⟩,⟨(R Z1499 u85 85),Z5261,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6278,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3357,(R (R Z6979 u70 70) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z732 15),Z4852,(R Z7791 u116 116),(R u15 Z732 15)⟩,⟨Z1885,(R Z5515 u90 90),Z1885,Z1885⟩,⟨Z2764,Z6534,Z2764,Z2764⟩,⟨Z3579,Z7111,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3831,(R (R Z7399 u85 85) u88 88),(R u1 Z100 1)⟩,⟨(R Z1044 u22 22),(R Z5000 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2121,Z5817,Z2121,Z2121⟩,⟨(R u63 Z3036 63),Z6773,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z366,(R Z4313 u90 90),(R (R Z7544 u88 88) u118 118),Z366⟩,⟨Z1382,Z5143,Z1382,Z1382⟩,⟨(R u44 Z2258 44),(R Z6062 u70 70),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3249 127),(R (R Z6887 u70 70) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4756,Z7659,(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5310,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),(R (R Z6338 u85 85) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3417,(R Z7012 u70 70),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z754 79),Z4895,(R Z7828 u118 118),(R u79 Z754 79)⟩,⟨(R u38 Z1932 38),(R Z5541 u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2847 127),(R Z6590 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3618,Z7144,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3879,(R (R Z7451 u85 85) u118 118),(R Z163 u36 36)⟩,⟨(R Z1180 u88 88),(R Z5040 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2143,Z5860,Z2143,Z2143⟩,⟨(R u44 Z3088 44),(R Z6796 u88 88),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4424,Z7568,(R (R Z405 u70 70) u88 88)⟩,⟨Z1403,Z5182,Z1403,Z1403⟩,⟨Z2342,Z6118,Z2342,Z2342⟩,⟨(R u63 Z3266 63),(R (R Z6929 u70 70) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4782,Z7684,(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5442,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),(R (R Z6390 u88 88) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3467,(R (R Z7036 u70 70) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z792 79),(R Z4918 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1950 38),Z5591,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6642 u116 116),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,⟨Z3674,(R Z7172 u118 118),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,Z7333,(R u1 Z18 1)⟩,⟨Z952,(R Z4959 u76 76),Z952,Z952⟩,⟨Z2030,Z5685,Z2030,Z2030⟩,⟨Z2965,(R Z6713 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z4068 u76 76) u90 90),(R (R Z7498 u88 88) u116 116),(R (R Z244 u70 70) u85 85)⟩,⟨Z1274,Z5072,Z1274,Z1274⟩,⟨Z2179,Z5984,Z2179,Z2179⟩,⟨(R u127 Z3163 127),Z6823,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z465,Z4552,Z7606,Z465⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5233 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u38 Z2366 38),Z6242,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3323,(R (R Z6958 u70 70) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u94 Z703 94),Z4831,(R Z7763 u116 116),(R u94 Z703 94)⟩,⟨Z1808,Z5496,Z1808,Z1808⟩,⟨(R Z2670 u36 36),Z6462,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3551,(R (R Z7092 u88 88) u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,Z7379,(R u1 Z44 1)⟩,⟨Z988,(R Z4980 u76 76),Z988,Z988⟩,⟨Z2083,Z5736,Z2083,Z2083⟩,⟨Z3005,Z6738,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z334 79),(R Z4116 u76 76),(R (R Z7529 u88 88) u118 118),(R u79 Z334 79)⟩,⟨Z1341,(R Z5114 u90 90),Z1341,Z1341⟩,⟨(R Z2237 u108 108),Z6028,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u94 Z3216 94),Z6865,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4740 u76 76),Z7643,(R (R Z508 u76 76) u90 90)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5267,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u48 (R u44 Z2466 44) 48),(R Z6285 u118 118),(R u48 (R u44 Z2466 44) 48),(R u48 (R u44 Z2466 44) 48)⟩,⟨Z3375,(R Z6993 u70 70),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z742 79),Z4857,Z7799,(R u79 Z742 79)⟩,⟨Z1917,(R Z5521 u90 90),Z1917,Z1917⟩,⟨(R Z2775 u22 22),Z6548,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3587,(R Z7116 u118 118),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,(R (R (R Z7409 u85 85) u88 88) u118 118),(R u65 Z116 65)⟩,⟨Z1129,(R Z5007 u76 76),Z1129,Z1129⟩,⟨Z2130,Z5826,Z2130,Z2130⟩,⟨(R u127 Z3050 127),(R (R Z6779 u85 85) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z375,(R Z4369 u90 90),(R (R Z7550 u88 88) u118 118),Z375⟩,⟨Z1390,Z5165,Z1390,Z1390⟩,⟨Z2300,(R Z6072 u70 70),Z2300,Z2300⟩,⟨(R u127 Z3253 127),(R Z6894 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4762,(R Z7665 u118 118),(R u79 Z557 79)⟩,⟨Z1606,(R Z5419 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2531 113),(R Z6352 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3434,(R Z7016 u70 70),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z759 15),Z4902,(R Z7832 u118 118),(R u15 Z759 15)⟩,⟨(R u38 Z1936 38),(R Z5567 u90 90),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2855,Z6600,Z2855,Z2855⟩,⟨Z3633,Z7151,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3886,(R Z7470 u85 85),(R Z167 u36 36)⟩,⟨Z1190,(R Z5045 u76 76),Z1190,Z1190⟩,⟨(R u44 Z2147 44),Z5867,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3110,(R Z6800 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z414 1),Z4448,(R Z7576 u118 118),(R u1 Z414 1)⟩,⟨Z1407,Z5191,Z1407,Z1407⟩,⟨Z2347,Z6136,Z2347,Z2347⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z6936 u70 70) u85 85),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4801,Z7733,(R u79 Z648 79)⟩,⟨Z1712,Z5451,Z1712,Z1712⟩,⟨Z2594,(R Z6398 u88 88),Z2594,Z2594⟩,⟨Z3505,(R Z7065 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4923 u76 76) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1999 u47 47),Z5601,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6660,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3682,(R Z7307 u88 88),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R Z7341 u118 118),(R u65 Z23 65)⟩,⟨(R Z965 u81 81),(R Z4964 u76 76),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u48 Z2038 48),Z5696,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2981,(R Z6719 u70 70),Z2981,Z2981⟩⟩,⟨⟨(R u38 Z260 38),(R Z4075 u76 76),(R Z7504 u88 88),(R u38 Z260 38)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5091,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2183 u108 108),Z5996,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3175,Z6828,Z3175,Z3175⟩⟩,⟨⟨Z475,Z4672,Z7612,Z475⟩,⟨Z1447,Z5244,Z1447,Z1447⟩,⟨Z2381,Z6254,Z2381,Z2381⟩,⟨Z3327,(R (R Z6969 u70 70) u118 118),Z3327,Z3327⟩⟩,⟨⟨Z710,Z4836,(R Z7767 u116 116),Z710⟩,⟨(R u100 Z1851 100),Z5502,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2700,Z6472,Z2700,Z2700⟩,⟨Z3563,Z7098,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3810,(R Z7385 u116 116),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z994 u18 18),(R Z4989 u76 76),(R Z994 u18 18),(R Z994 u18 18)⟩,⟨Z2107,Z5741,Z2107,Z2107⟩,⟨(R Z3014 u90 90),Z6744,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z343 79),Z4148,(R Z7533 u88 88),(R u79 Z343 79)⟩,⟨Z1364,Z5125,Z1364,Z1364⟩,⟨(R u48 (R u44 Z2243 44) 48),(R Z6040 u70 70),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨(R u63 Z3232 63),(R Z6871 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z512,(R Z4746 u76 76),Z7648,Z512⟩,⟨(R u94 Z1542 94),Z5292,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2514 49),Z6292,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3392,(R (R Z6998 u70 70) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z746 79),Z4881,(R Z7806 u118 118),(R u79 Z746 79)⟩,⟨(R Z1922 u102 102),(R Z5530 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2815 63),(R Z6562 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3594,Z7133,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R Z7414 u85 85),(R u65 Z127 65)⟩,⟨Z1141,(R Z5029 u76 76),Z1141,Z1141⟩,⟨Z2135,Z5840,Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R Z6786 u85 85),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z379,(R Z4379 u90 90),(R (R Z7555 u88 88) u118 118),Z379⟩,⟨Z1395,Z5172,Z1395,Z1395⟩,⟨(R Z2319 u47 47),(R (R Z6092 u70 70) u116 116),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3257 127),(R Z6900 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u44 Z574 44),Z4767,(R Z7670 u116 116),(R u44 Z574 44)⟩,⟨Z1631,(R Z5428 u90 90),Z1631,Z1631⟩,⟨(R u113 Z2537 113),(R Z6366 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3454,(R Z7021 u70 70),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4907 u76 76) u90 90),(R (R Z7840 u116 116) u118 118),(R u15 Z763 15)⟩,⟨(R u38 Z1940 38),(R Z5574 u90 90),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2872,Z6608,Z2872,Z2872⟩,⟨Z3642,Z7159,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z179,Z3991,(R (R Z7477 u85 85) u118 118),Z179⟩,⟨Z1200,(R Z5054 u76 76),Z1200,Z1200⟩,⟨(R u44 Z2151 44),Z5918,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6805 u88 88),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z4488,Z7591,(R u65 Z434 65)⟩,⟨Z1411,Z5211,Z1411,Z1411⟩,⟨(R u48 Z2351 48),Z6148,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R (R Z6943 u70 70) u85 85) u116 116),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4808,Z7742,(R u79 Z659 79)⟩,⟨(R Z1763 u102 102),Z5458,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2598 49),Z6409,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3517,(R Z7075 u85 85),Z3517,Z3517⟩⟩,⟨⟨(R u86 (R u82 Z909 82) 86),(R Z4929 u76 76),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨Z2006,Z5632,Z2006,Z2006⟩,⟨(R u49 Z2921 49),Z6670,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3688,(R Z7312 u88 88),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3706,(R (R Z7318 u88 88) u118 118),(R u1 Z5 1)⟩,⟨Z939,(R Z4935 u76 76),Z939,Z939⟩,⟨Z2015,Z5651,Z2015,Z2015⟩,⟨(R u113 Z2947 113),Z6700,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z194,Z4020,(R Z7489 u88 88),Z194⟩,⟨(R Z1208 u22 22),Z5060,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2156,Z5966,Z2156,Z2156⟩,⟨(R u63 Z3127 63),Z6812,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4524,Z7598,(R u65 Z447 65)⟩,⟨Z1419,Z5221,Z1419,Z1419⟩,⟨Z2358,(R Z6164 u118 118),Z2358,Z2358⟩,⟨(R u127 Z3297 127),(R (R Z6950 u70 70) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z689,(R Z4814 u90 90),Z7750,Z689⟩,⟨(R Z1789 u36 36),Z5481,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2635 113),(R Z6438 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3525,(R Z7083 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,(R Z7360 u118 118),(R u65 Z32 65)⟩,⟨Z975,(R (R Z4971 u76 76) u90 90),Z975,Z975⟩,⟨(R u38 Z2046 38),Z5727,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2990,(R Z6725 u70 70),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z308 15),(R Z4093 u76 76),(R (R Z7510 u88 88) u118 118),(R u15 Z308 15)⟩,⟨Z1292,(R Z5102 u90 90),Z1292,Z1292⟩,⟨(R Z2188 u108 108),Z6016,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3200 u30 30),(R Z6845 u116 116),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z483,Z4732,(R Z7620 u116 116),Z483⟩,⟨(R Z1471 u30 30),Z5255,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2397 u112 112),Z6266,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3352,(R Z6975 u70 70),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z727 15),Z4846,(R Z7779 u116 116),(R u15 Z727 15)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z5510 u90 90),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6488 u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3574,Z7106,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3826,(R Z7396 u116 116),(R u1 Z90 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4996 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2115,Z5750,Z2115,Z2115⟩,⟨(R u63 Z3024 63),Z6767,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z356,Z4188,(R Z7539 u88 88),Z356⟩,⟨Z1375,Z5140,Z1375,Z1375⟩,⟨(R u44 Z2252 44),(R Z6052 u70 70),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3241 63),(R Z6883 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4753,Z7656,(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5301,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2522 49),(R Z6310 u85 85),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3412,(R (R Z7007 u70 70) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z751 79),Z4888,(R Z7820 u116 116),(R u79 Z751 79)⟩,⟨(R u38 Z1929 38),(R Z5537 u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2840 127),Z6580,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3615,Z7141,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R (R Z7432 u85 85) u118 118),Z141⟩,⟨(R (R Z1176 u85 85) u88 88),(R Z5036 u76 76),(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨(R u44 Z2140 44),Z5851,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u44 Z3085 44),(R Z6792 u85 85),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4400 u90 90),(R (R (R Z7564 u88 88) u116 116) u118 118),(R (R Z402 u70 70) u88 88)⟩,⟨Z1400,Z5178,Z1400,Z1400⟩,⟨Z2330,Z6106,Z2330,Z2330⟩,⟨(R u127 Z3263 127),(R Z6923 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z586,Z4777,Z7677,Z586⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5438,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6380 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3462,(R (R Z7032 u70 70) u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4914 u76 76),(R (R Z7852 u116 116) u118 118),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u38 Z1945 38),(R Z5584 u90 90),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2883,Z6632,Z2883,Z2883⟩,⟨Z3661,Z7169,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3733,Z7323,(R u1 Z10 1)⟩,⟨Z949,(R Z4954 u76 76),Z949,Z949⟩,⟨Z2027,Z5658,Z2027,Z2027⟩,⟨(R u113 Z2956 113),(R Z6708 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4056 u76 76),(R Z7494 u88 88),(R u1 Z213 1)⟩,⟨Z1248,Z5068,Z1248,Z1248⟩,⟨Z2170,Z5978,Z2170,Z2170⟩,⟨(R u127 Z3152 127),Z6819,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z455,Z4536,(R Z7603 u118 118),Z455⟩,⟨Z1438,(R Z5228 u90 90),Z1438,Z1438⟩,⟨(R u48 (R u38 Z2362 38) 48),(R Z6236 u85 85),(R u48 (R u38 Z2362 38) 48),(R u48 (R u38 Z2362 38) 48)⟩,⟨Z3318,(R (R Z6955 u70 70) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z695 u30 30),(R Z4824 u90 90),(R Z7756 u116 116),(R Z695 u30 30)⟩,⟨(R u100 Z1799 100),Z5491,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2665,Z6456,Z2665,Z2665⟩,⟨Z3545,(R Z7088 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R Z7368 u118 118),(R u1 Z39 1)⟩,⟨Z979,(R (R Z4977 u76 76) u90 90),Z979,Z979⟩,⟨Z2066,Z5732,Z2066,Z2066⟩,⟨Z2997,(R Z6730 u70 70),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z320 15),(R Z4100 u76 76),(R Z7525 u88 88),(R u15 Z320 15)⟩,⟨(R (R Z1310 u18 18) u30 30),(R Z5110 u90 90),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨Z2229,(R Z6022 u118 118),Z2229,Z2229⟩,⟨(R u94 Z3210 94),(R Z6854 u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z503,(R (R Z4737 u76 76) u90 90),Z7629,Z503⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5262,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6280,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3359,(R (R Z6980 u70 70) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z733 15),Z4853,(R (R Z7794 u116 116) u118 118),(R u15 Z733 15)⟩,⟨Z1897,(R Z5518 u90 90),Z1897,Z1897⟩,⟨(R u38 Z2765 38),Z6536,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3581,Z7112,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3832,(R (R Z7402 u85 85) u88 88),(R u1 Z102 1)⟩,⟨(R Z1045 u22 22),(R Z5004 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2122,Z5820,Z2122,Z2122⟩,⟨(R u63 Z3037 63),(R Z6776 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z369,(R Z4315 u90 90),(R Z7546 u88 88),Z369⟩,⟨Z1387,Z5145,Z1387,Z1387⟩,⟨(R u48 (R u44 Z2261 44) 48),(R Z6064 u70 70),(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨(R u127 Z3250 127),(R Z6889 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4757,Z7660,(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5311,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),(R (R Z6342 u85 85) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3418,(R (R Z7013 u70 70) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z755 79),Z4896,Z7829,(R u79 Z755 79)⟩,⟨(R u38 Z1933 38),(R Z5563 u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2849 127),(R Z6592 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3619,Z7146,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3880,(R (R Z7458 u85 85) u116 116),(R Z164 u36 36)⟩,⟨Z1187,(R Z5041 u76 76),Z1187,Z1187⟩,⟨Z2144,Z5861,Z2144,Z2144⟩,⟨(R u44 Z3091 44),(R Z6797 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z406,Z4428,Z7569,Z406⟩,⟨Z1404,Z5185,Z1404,Z1404⟩,⟨Z2343,Z6122,Z2343,Z2343⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z6930 u70 70) u118 118),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4783,(R (R Z7685 u116 116) u118 118),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5443,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),(R (R Z6392 u88 88) u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3498,(R Z7054 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4919 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1977,Z5595,Z1977,Z1977⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z6644 u116 116),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,⟨Z3675,(R (R Z7293 u85 85) u88 88),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,Z7334,(R u65 Z19 65)⟩,⟨Z960,(R Z4960 u76 76),Z960,Z960⟩,⟨(R u48 (R u38 Z2032 38) 48),Z5690,(R u48 (R u38 Z2032 38) 48),(R u48 (R u38 Z2032 38) 48)⟩,⟨Z2976,(R Z6715 u70 70),Z2976,Z2976⟩⟩,⟨⟨Z249,(R Z4069 u76 76),(R (R Z7499 u88 88) u118 118),Z249⟩,⟨Z1277,(R Z5088 u90 90),Z1277,Z1277⟩,⟨Z2180,Z5990,Z2180,Z2180⟩,⟨(R u127 Z3164 127),Z6825,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z470,Z4652,Z7608,Z470⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5234 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2367,Z6244,Z2367,Z2367⟩,⟨Z3324,(R Z6959 u70 70),Z3324,Z3324⟩⟩,⟨⟨Z704,Z4832,(R Z7764 u118 118),Z704⟩,⟨Z1817,Z5497,Z1817,Z1817⟩,⟨(R Z2671 u36 36),Z6466,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3553,(R (R Z7093 u88 88) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3797,(R Z7380 u116 116),(R u65 Z63 65)⟩,⟨Z989,(R Z4984 u76 76),Z989,Z989⟩,⟨Z2095,Z5737,Z2095,Z2095⟩,⟨Z3008,Z6739,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z335 79),(R Z4120 u76 76),(R Z7530 u88 88),(R u79 Z335 79)⟩,⟨Z1343,Z5116,Z1343,Z1343⟩,⟨(R Z2238 u108 108),(R Z6030 u70 70),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u94 Z3219 94),(R Z6866 u116 116),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4743 u76 76),Z7644,(R (R Z509 u76 76) u90 90)⟩,⟨(R u94 Z1536 94),Z5285,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6286 u118 118),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3376,(R Z6994 u70 70),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z743 79),Z4858,(R Z7800 u116 116),(R u79 Z743 79)⟩,⟨(R Z1918 u102 102),(R Z5525 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,Z6556,Z2806,Z2806⟩,⟨Z3589,Z7117,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,(R (R Z7410 u85 85) u88 88),(R u65 Z117 65)⟩,⟨Z1130,(R Z5009 u76 76),Z1130,Z1130⟩,⟨Z2131,Z5835,Z2131,Z2131⟩,⟨(R u127 Z3051 127),(R Z6780 u85 85),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z376,(R Z4371 u90 90),(R Z7551 u88 88),Z376⟩,⟨Z1392,Z5166,Z1392,Z1392⟩,⟨(R Z2316 u47 47),(R Z6080 u70 70),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3254 127),(R Z6897 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4763,Z7666,(R Z562 u76 76)⟩,⟨(R Z1627 u30 30),(R Z5420 u90 90),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2532 113),(R Z6354 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3437,(R Z7018 u70 70),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z760 15),Z4903,(R Z7837 u116 116),(R u15 Z760 15)⟩,⟨(R u38 Z1937 38),(R Z5569 u90 90),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2859,Z6602,Z2859,Z2859⟩,⟨Z3637,(R Z7155 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z173,(R Z3976 u76 76),(R (R Z7471 u85 85) u116 116),Z173⟩,⟨Z1191,(R Z5046 u76 76),Z1191,Z1191⟩,⟨(R u44 Z2148 44),Z5868,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6802 u88 88),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z415 1),Z4464,Z7588,(R u1 Z415 1)⟩,⟨Z1408,Z5192,Z1408,Z1408⟩,⟨Z2348,Z6140,Z2348,Z2348⟩,⟨(R u63 Z3271 63),(R (R Z6937 u70 70) u85 85),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4802,(R Z7739 u118 118),(R u79 Z656 79)⟩,⟨(R Z1736 u36 36),Z5452,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2595 49),(R Z6400 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3508,(R Z7066 u118 118),Z3508,Z3508⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z4924 u76 76),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R Z2001 u47 47),Z5603,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6662 u116 116),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,⟨Z3683,(R Z7308 u88 88),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,Z7342,(R u65 Z24 65)⟩,⟨(R Z966 u81 81),(R Z4965 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u48 Z2039 48),Z5700,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2984,(R Z6721 u70 70),Z2984,Z2984⟩⟩,⟨⟨(R u38 Z262 38),(R Z4076 u76 76),(R Z7505 u88 88),(R u38 Z262 38)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5095,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2184 u108 108),Z5998,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3177,Z6840,Z3177,Z3177⟩⟩,⟨⟨Z476,Z4676,Z7614,Z476⟩,⟨Z1464,Z5245,Z1464,Z1464⟩,⟨Z2384,Z6256,Z2384,Z2384⟩,⟨Z3328,(R Z6970 u70 70),Z3328,Z3328⟩⟩,⟨⟨(R u94 Z713 94),Z4837,(R Z7768 u118 118),(R u94 Z713 94)⟩,⟨(R u100 Z1857 100),Z5506,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2707 49),Z6478,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3564,Z7100,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3811,(R Z7386 u118 118),(R u65 Z70 65)⟩,⟨(R u82 Z998 82),(R Z4990 u76 76),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2108,Z5742,Z2108,Z2108⟩,⟨(R Z3015 u90 90),(R Z6745 u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z344 79),Z4164,(R Z7535 u88 88),(R u79 Z344 79)⟩,⟨Z1366,Z5127,Z1366,Z1366⟩,⟨(R u44 Z2245 44),(R (R Z6042 u70 70) u85 85),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3233 63),Z6873,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4748 u76 76),(R Z7649 u116 116),(R u15 Z513 15)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5295,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2515 49),(R (R Z6296 u85 85) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3393,(R (R Z6999 u70 70) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z747 79),Z4883,(R Z7812 u116 116),(R u79 Z747 79)⟩,⟨Z1923,(R Z5531 u90 90),Z1923,Z1923⟩,⟨(R u63 Z2820 63),(R Z6564 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3595,(R Z7134 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R Z7416 u85 85),(R u65 Z128 65)⟩,⟨Z1153,(R Z5030 u76 76),Z1153,Z1153⟩,⟨Z2136,Z5841,Z2136,Z2136⟩,⟨(R u127 Z3062 127),(R Z6787 u85 85),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z386,(R Z4380 u90 90),(R Z7556 u88 88),Z386⟩,⟨Z1396,Z5173,Z1396,Z1396⟩,⟨Z2326,(R (R Z6094 u70 70) u118 118),Z2326,Z2326⟩,⟨(R u127 Z3258 127),(R (R Z6918 u70 70) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z579,Z4769,(R Z7671 u118 118),Z579⟩,⟨(R u94 Z1644 94),(R Z5429 u90 90),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6368 u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3455,(R Z7023 u70 70),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z764 15),(R Z4908 u76 76),(R Z7841 u116 116),(R u15 Z764 15)⟩,⟨(R u38 Z1941 38),(R Z5575 u90 90),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2875,Z6616,Z2875,Z2875⟩,⟨Z3644,(R Z7160 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3992,(R (R Z7483 u85 85) u116 116),(R u100 Z180 100)⟩,⟨Z1201,(R Z5055 u76 76),Z1201,Z1201⟩,⟨(R u44 Z2152 44),(R Z5954 u70 70),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6808,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z4492,Z7593,(R u65 Z437 65)⟩,⟨Z1412,Z5215,Z1412,Z1412⟩,⟨(R u48 Z2352 48),Z6154,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3291 127),(R (R (R Z6944 u70 70) u85 85) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4810,Z7744,(R u79 Z660 79)⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,⟨(R u49 Z2610 49),Z6410,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3519,(R Z7076 u85 85),Z3519,Z3519⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z4930 u76 76),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2007,Z5635,Z2007,Z2007⟩,⟨(R u49 Z2932 49),Z6672,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3697,(R Z7313 u88 88),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3726,(R Z7319 u88 88),(R u1 Z6 1)⟩,⟨Z940,(R Z4936 u76 76),Z940,Z940⟩,⟨Z2016,Z5652,Z2016,Z2016⟩,⟨(R u113 Z2952 113),(R (R Z6702 u116 116) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z199 1),Z4039,(R Z7491 u88 88),(R u1 Z199 1)⟩,⟨Z1235,Z5061,Z1235,Z1235⟩,⟨Z2167,Z5968,Z2167,Z2167⟩,⟨(R u63 Z3128 63),Z6814,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4528,Z7599,(R u65 Z449 65)⟩,⟨Z1425,(R Z5222 u90 90),Z1425,Z1425⟩,⟨(R u48 (R u38 Z2359 38) 48),Z6166,(R u48 (R u38 Z2359 38) 48),(R u48 (R u38 Z2359 38) 48)⟩,⟨(R u127 Z3299 127),(R (R Z6951 u70 70) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4815 u90 90),(R Z7751 u116 116),(R Z692 u30 30)⟩,⟨(R u100 Z1796 100),Z5486,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2636 113),(R Z6442 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,(R Z7085 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3767,Z7361,(R (R u65 Z34 65) u81 81)⟩,⟨Z976,(R (R Z4972 u76 76) u90 90),Z976,Z976⟩,⟨(R u48 Z2050 48),Z5729,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2991,(R Z6727 u70 70),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z309 15),(R Z4095 u76 76),(R Z7511 u88 88),(R u15 Z309 15)⟩,⟨Z1298,(R Z5104 u90 90),Z1298,Z1298⟩,⟨Z2189,(R Z6018 u116 116),Z2189,Z2189⟩,⟨(R Z3201 u30 30),(R Z6846 u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z484,(R Z4733 u76 76),Z7622,Z484⟩,⟨(R u94 Z1479 94),Z5256,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6268,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3353,(R Z6976 u70 70),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z728 15),Z4847,(R Z7784 u116 116),(R u15 Z728 15)⟩,⟨Z1871,(R Z5513 u90 90),Z1871,Z1871⟩,⟨Z2755,Z6490,Z2755,Z2755⟩,⟨Z3575,Z7108,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R Z7397 u118 118),(R u1 Z91 1)⟩,⟨Z1037,(R Z4997 u76 76),Z1037,Z1037⟩,⟨Z2116,Z5751,Z2116,Z2116⟩,⟨(R u63 Z3025 63),Z6769,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z359,Z4212,(R Z7540 u88 88),Z359⟩,⟨Z1376,Z5141,Z1376,Z1376⟩,⟨(R u48 (R u44 Z2254 44) 48),(R Z6054 u70 70),(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6885 u70 70),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4754 u90 90),(R Z7657 u116 116),(R u15 Z529 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5302,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),(R Z6312 u85 85),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3413,(R Z7009 u70 70),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z752 79),Z4891,(R Z7821 u118 118),(R u79 Z752 79)⟩,⟨(R u38 Z1930 38),(R Z5539 u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2841 127),Z6586,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3616,(R Z7142 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z147,Z3876,(R Z7446 u85 85),Z147⟩,⟨(R (R Z1177 u85 85) u88 88),(R Z5037 u76 76),(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨Z2141,Z5852,Z2141,Z2141⟩,⟨Z3086,(R Z6793 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z4416 u90 90),(R (R Z7565 u88 88) u116 116),(R (R Z403 u70 70) u88 88)⟩,⟨Z1401,Z5180,Z1401,Z1401⟩,⟨Z2338,Z6108,Z2338,Z2338⟩,⟨Z3264,(R Z6925 u70 70),Z3264,Z3264⟩⟩,⟨⟨Z618,Z4778,(R Z7682 u116 116),Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5440,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6386 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3463,(R (R (R Z7034 u70 70) u116 116) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z786 79),(R Z4915 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1946 38),(R Z5585 u90 90),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2884,Z6638,Z2884,Z2884⟩,⟨Z3671,(R (R Z7170 u116 116) u118 118),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,Z7325,(R u1 Z12 1)⟩,⟨Z950,(R Z4955 u76 76),Z950,Z950⟩,⟨Z2028,Z5660,Z2028,Z2028⟩,⟨(R u113 Z2958 113),(R Z6710 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4061 u76 76),(R Z7495 u88 88),(R u65 Z233 65)⟩,⟨Z1259,Z5070,Z1259,Z1259⟩,⟨Z2171,Z5980,Z2171,Z2171⟩,⟨(R u127 Z3153 127),Z6820,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z459,Z4544,Z7604,Z459⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5229 u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u48 (R u38 Z2363 38) 48),(R Z6238 u88 88),(R u48 (R u38 Z2363 38) 48),(R u48 (R u38 Z2363 38) 48)⟩,⟨Z3319,(R (R (R Z6956 u70 70) u88 88) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z696 u30 30),(R Z4825 u90 90),(R Z7757 u118 118),(R Z696 u30 30)⟩,⟨(R u100 Z1800 100),Z5492,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2668 u36 36),Z6458,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3546,(R Z7089 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,Z7369,(R u1 Z40 1)⟩,⟨Z980,(R (R Z4978 u76 76) u90 90),Z980,Z980⟩,⟨(R u100 Z2075 100),Z5733,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3002,Z6732,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z328 79),(R Z4104 u76 76),(R Z7527 u88 88),(R u79 Z328 79)⟩,⟨(R Z1311 u30 30),(R Z5112 u90 90),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2230,(R Z6024 u118 118),Z2230,Z2230⟩,⟨(R u94 Z3213 94),(R Z6860 u116 116),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4738 u76 76),(R (R Z7630 u116 116) u118 118),(R (R Z506 u76 76) u90 90)⟩,⟨(R u94 Z1530 94),Z5265,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6282 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3372,(R Z6981 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z735 15),Z4854,(R Z7795 u116 116),(R u15 Z735 15)⟩,⟨Z1911,(R Z5519 u90 90),Z1911,Z1911⟩,⟨(R u38 Z2767 38),Z6540,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3585,Z7114,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3842,(R (R Z7404 u85 85) u88 88),(R u1 Z104 1)⟩,⟨(R Z1046 u22 22),(R Z5005 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2125,Z5821,Z2125,Z2125⟩,⟨(R u127 Z3045 127),(R Z6777 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z372,Z4328,(R Z7548 u88 88),Z372⟩,⟨Z1388,Z5146,Z1388,Z1388⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6066 u70 70),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3251 127),(R Z6891 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4760,Z7663,(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5312,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),(R (R Z6344 u85 85) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3420,(R (R Z7014 u70 70) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z757 79),Z4897,(R (R Z7830 u116 116) u118 118),(R u79 Z757 79)⟩,⟨(R u38 Z1934 38),(R Z5564 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2850 127),(R Z6596 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3620,(R Z7149 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3881,(R Z7460 u85 85),(R Z165 u36 36)⟩,⟨Z1188,(R Z5042 u76 76),Z1188,Z1188⟩,⟨Z2145,Z5862,Z2145,Z2145⟩,⟨Z3093,(R Z6798 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z408 1),Z4440,Z7571,(R u1 Z408 1)⟩,⟨Z1405,Z5186,Z1405,Z1405⟩,⟨Z2344,Z6132,Z2344,Z2344⟩,⟨(R u63 Z3268 63),(R (R Z6933 u70 70) u85 85),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4799 u90 90),(R Z7686 u116 116),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5447,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z6394 u88 88) u118 118),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3500,Z7058,Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4920 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1989,Z5596,Z1989,Z1989⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6652,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,⟨Z3679,(R Z7298 u85 85),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,Z7336,(R u65 Z20 65)⟩,⟨Z961,(R Z4961 u76 76),Z961,Z961⟩,⟨(R u38 Z2033 38),Z5691,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2977,(R (R Z6716 u70 70) u85 85),Z2977,Z2977⟩⟩,⟨⟨(R u38 Z256 38),(R Z4071 u76 76),(R Z7502 u88 88),(R u38 Z256 38)⟩,⟨Z1280,Z5089,Z1280,Z1280⟩,⟨Z2181,Z5992,Z2181,Z2181⟩,⟨(R u127 Z3165 127),(R Z6826 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z471,Z4665,(R Z7609 u116 116),Z471⟩,⟨(R Z1445 u76 76),Z5236,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u38 Z2368 38),Z6246,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3325,(R Z6961 u70 70),Z3325,Z3325⟩⟩,⟨⟨(R u94 Z707 94),Z4833,Z7765,(R u94 Z707 94)⟩,⟨(R u100 Z1845 100),Z5498,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2672 u36 36),Z6468,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3559,(R Z7094 u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3799,(R Z7381 u118 118),(R u82 (R u65 Z64 65) 82)⟩,⟨Z990,(R Z4985 u76 76),Z990,Z990⟩,⟨Z2104,Z5738,Z2104,Z2104⟩,⟨Z3012,Z6741,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z340 79),(R Z4136 u90 90),(R Z7531 u88 88),(R u79 Z340 79)⟩,⟨Z1362,Z5120,Z1362,Z1362⟩,⟨(R Z2240 u108 108),(R Z6032 u70 70),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u94 Z3222 94),(R Z6867 u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4744 u76 76),Z7645,(R Z510 u90 90)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5289,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u49 Z2509 49),(R Z6288 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3378,(R Z6995 u70 70),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z744 79),Z4877,(R Z7801 u118 118),(R u79 Z744 79)⟩,⟨(R Z1919 u102 102),(R Z5527 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2811 63),(R Z6558 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3591,Z7129,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R Z7411 u85 85),(R u65 Z118 65)⟩,⟨Z1132,(R Z5010 u76 76),Z1132,Z1132⟩,⟨Z2133,Z5836,Z2133,Z2133⟩,⟨(R u127 Z3056 127),(R Z6784 u85 85),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z377,(R Z4372 u90 90),(R Z7553 u88 88),Z377⟩,⟨Z1393,Z5169,Z1393,Z1393⟩,⟨(R Z2317 u47 47),(R Z6088 u70 70),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3255 127),(R (R Z6898 u70 70) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z568,Z4765,Z7667,Z568⟩,⟨(R Z1629 u30 30),(R Z5424 u90 90),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2534 113),(R Z6362 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3451,(R (R Z7019 u70 70) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z761 15),(R Z4904 u76 76),(R Z7838 u118 118),(R u15 Z761 15)⟩,⟨(R u38 Z1938 38),(R Z5570 u90 90),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2860,Z6604,Z2860,Z2860⟩,⟨Z3639,(R Z7156 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3979,(R Z7473 u85 85),(R u100 Z174 100)⟩,⟨Z1192,(R Z5049 u76 76),Z1192,Z1192⟩,⟨(R u44 Z2149 44),Z5872,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z3119 u116 116),(R (R Z6803 u88 88) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z424 1),Z4468,Z7589,(R u1 Z424 1)⟩,⟨Z1409,(R Z5208 u90 90),Z1409,Z1409⟩,⟨(R u48 Z2349 48),Z6142,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z6939 u70 70) u85 85),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4806,Z7740,(R u79 Z657 79)⟩,⟨(R u100 Z1752 100),Z5453,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2596 49),Z6402,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3509,Z7067,Z3509,Z3509⟩⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R Z4925 u76 76),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R Z2002 u47 47),Z5605,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2912,(R Z6664 u116 116),Z2912,Z2912⟩,⟨Z3684,(R Z7310 u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,Z7355,(R u65 Z25 65)⟩,⟨(R Z967 u81 81),(R (R Z4966 u76 76) u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2040,Z5705,Z2040,Z2040⟩,⟨Z2986,(R Z6722 u70 70),Z2986,Z2986⟩⟩,⟨⟨(R Z268 u22 22),(R Z4077 u76 76),(R Z7506 u88 88),(R Z268 u22 22)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5099,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2185 u108 108),Z6006,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3182,Z6841,Z3182,Z3182⟩⟩,⟨⟨Z478,Z4685,(R Z7615 u116 116),Z478⟩,⟨Z1465,Z5246,Z1465,Z1465⟩,⟨Z2393,Z6258,Z2393,Z2393⟩,⟨Z3335,(R Z6972 u70 70),Z3335,Z3335⟩⟩,⟨⟨(R u94 Z716 94),Z4838,(R Z7773 u116 116),(R u94 Z716 94)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z5507,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R u49 Z2719 49),(R Z6482 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3566,Z7101,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3813,Z7387,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z999 82),(R Z4991 u76 76),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2110,Z5744,Z2110,Z2110⟩,⟨(R Z3016 u90 90),(R Z6746 u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z346 79),Z4168,(R (R Z7536 u88 88) u116 116),(R u79 Z346 79)⟩,⟨Z1369,Z5131,Z1369,Z1369⟩,⟨(R u44 Z2246 44),(R (R Z6044 u70 70) u85 85),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3234 63),(R Z6878 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4749 u76 76),(R Z7650 u118 118),(R u15 Z517 15)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5296,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u49 Z2516 49),(R Z6298 u85 85),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3395,(R Z7000 u70 70),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z748 79),Z4884,(R Z7813 u118 118),(R u79 Z748 79)⟩,⟨(R u38 Z1925 38),(R Z5534 u90 90),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u63 Z2826 63),Z6566,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3596,(R Z7135 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R Z7424 u85 85),(R u65 Z129 65)⟩,⟨Z1154,(R Z5033 u76 76),Z1154,Z1154⟩,⟨(R u44 Z2137 44),Z5845,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3063 127),(R Z6789 u85 85),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z397,(R Z4392 u90 90),(R (R Z7561 u88 88) u116 116),Z397⟩,⟨Z1397,Z5175,Z1397,Z1397⟩,⟨Z2327,(R (R Z6096 u70 70) u118 118),Z2327,Z2327⟩,⟨(R u127 Z3259 127),(R Z6919 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4770 u90 90),Z7672,(R u44 Z580 44)⟩,⟨(R u94 Z1645 94),(R Z5430 u90 90),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2541,(R Z6374 u88 88),Z2541,Z2541⟩,⟨Z3456,(R (R Z7024 u70 70) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4909 u76 76),(R (R Z7849 u116 116) u118 118),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u38 Z1942 38),(R Z5576 u90 90),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2877,(R Z6620 u116 116),Z2877,Z2877⟩,⟨Z3647,Z7162,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z3996 u90 90),(R (R Z7484 u85 85) u118 118),(R u100 Z183 100)⟩,⟨Z1202,(R Z5056 u76 76),Z1202,Z1202⟩,⟨Z2153,(R Z5956 u70 70),Z2153,Z2153⟩,⟨(R (R Z3123 u108 108) u116 116),Z6809,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z440 65),Z4508,(R Z7594 u116 116),(R u65 Z440 65)⟩,⟨Z1413,Z5216,Z1413,Z1413⟩,⟨Z2355,Z6156,Z2355,Z2355⟩,⟨(R u127 Z3292 127),(R (R Z6946 u70 70) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z671,Z4811,(R Z7745 u116 116),Z671⟩,⟨(R Z1786 u36 36),Z5461,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2632 113),Z6412,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3521,(R (R Z7080 u85 85) u118 118),Z3521,Z3521⟩⟩,⟨⟨Z917,(R Z4931 u76 76),Z917,Z917⟩,⟨Z2009,Z5636,Z2009,Z2009⟩,⟨(R u113 Z2940 113),(R Z6690 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3699,(R Z7314 u88 88),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3729,Z7320,(R u1 Z8 1)⟩,⟨Z941,(R (R Z4952 u76 76) u90 90),Z941,Z941⟩,⟨Z2024,Z5656,Z2024,Z2024⟩,⟨(R u113 Z2953 113),(R (R Z6704 u116 116) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4040,(R Z7492 u88 88),(R u1 Z200 1)⟩,⟨Z1236,Z5062,Z1236,Z1236⟩,⟨Z2168,(R Z5972 u85 85),Z2168,Z2168⟩,⟨(R u63 Z3140 63),(R Z6815 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4529,Z7601,(R u65 Z450 65)⟩,⟨Z1427,(R Z5223 u90 90),Z1427,Z1427⟩,⟨(R u48 Z2360 48),Z6168,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3316 u112 112),(R (R Z6952 u70 70) u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z693,(R Z4819 u90 90),(R Z7752 u118 118),Z693⟩,⟨(R u100 Z1797 100),Z5488,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2645 u116 116),(R Z6444 u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3540,(R Z7086 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3771,Z7364,(R u1 Z36 1)⟩,⟨Z977,(R (R Z4973 u76 76) u90 90),Z977,Z977⟩,⟨(R u100 Z2062 100),Z5730,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2992,(R (R Z6728 u70 70) u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z315 15),(R Z4096 u76 76),(R Z7523 u88 88),(R u15 Z315 15)⟩,⟨Z1304,(R Z5108 u90 90),Z1304,Z1304⟩,⟨(R u44 Z2191 44),(R Z6020 u116 116),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3203 u30 30),Z6847,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z485,(R Z4734 u76 76),(R Z7627 u116 116),Z485⟩,⟨(R u94 Z1480 94),Z5257,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6272,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3355,(R Z6978 u70 70),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z731 15),Z4851,(R Z7785 u118 118),(R u15 Z731 15)⟩,⟨(R u38 Z1873 38),(R Z5514 u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2761 38),Z6492,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3578,Z7109,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R (R Z7398 u85 85) u88 88),(R u1 Z92 1)⟩,⟨Z1038,(R Z4999 u76 76),Z1038,Z1038⟩,⟨Z2119,Z5752,Z2119,Z2119⟩,⟨(R u63 Z3031 63),Z6771,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z365,Z4248,(R Z7542 u88 88),Z365⟩,⟨Z1381,Z5142,Z1381,Z1381⟩,⟨(R u48 (R u44 Z2255 44) 48),(R Z6056 u70 70),(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨(R u127 Z3248 127),(R (R Z6886 u70 70) u85 85),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4755,(R Z7658 u118 118),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5306,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),(R Z6336 u85 85),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3415,(R Z7010 u70 70),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z753 79),Z4892,(R Z7827 u116 116),(R u79 Z753 79)⟩,⟨(R u38 Z1931 38),(R Z5540 u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2846 127),Z6588,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3617,(R Z7143 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z158,Z3878,(R (R Z7450 u85 85) u116 116),Z158⟩,⟨(R (R Z1179 u85 85) u88 88),(R Z5039 u76 76),(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨Z2142,Z5855,Z2142,Z2142⟩,⟨(R u44 Z3087 44),(R Z6794 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4420 u90 90),(R (R Z7566 u88 88) u118 118),(R Z404 u88 88)⟩,⟨Z1402,Z5181,Z1402,Z1402⟩,⟨Z2341,(R Z6112 u85 85),Z2341,Z2341⟩,⟨(R u63 Z3265 63),(R Z6928 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4781,(R Z7683 u118 118),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5441,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),(R Z6388 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,(R (R Z7035 u70 70) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z787 79),(R Z4916 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1948 38),(R Z5586 u90 90),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2885,Z6640,Z2885,Z2885⟩,⟨Z3672,(R Z7171 u116 116),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3738,(R Z7329 u116 116),(R u1 Z15 1)⟩,⟨Z951,(R Z4958 u76 76),Z951,Z951⟩,⟨Z2029,Z5661,Z2029,Z2029⟩,⟨Z2961,(R Z6712 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4067 u76 76) u90 90),(R Z7497 u88 88),(R u65 Z238 65)⟩,⟨Z1273,Z5071,Z1273,Z1273⟩,⟨Z2172,Z5982,Z2172,Z2172⟩,⟨(R u127 Z3162 127),Z6822,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z460,Z4548,Z7605,Z460⟩,⟨(R Z1442 u90 90),(R Z5232 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u48 Z2364 48),(R Z6240 u88 88),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3320,(R (R (R Z6957 u70 70) u88 88) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R Z697 u30 30),Z4827,Z7758,(R Z697 u30 30)⟩,⟨(R u100 Z1801 100),Z5493,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2669,Z6460,Z2669,Z2669⟩,⟨Z3547,(R Z7091 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,Z7377,(R u1 Z42 1)⟩,⟨Z987,(R Z4979 u76 76),Z987,Z987⟩,⟨(R (R Z2080 u102 102) u112 112),Z5735,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3003,(R Z6734 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z331 79),(R Z4115 u76 76),(R (R Z7528 u88 88) u116 116),(R u79 Z331 79)⟩,⟨(R (R Z1314 u18 18) u30 30),(R Z5113 u90 90),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨(R Z2236 u108 108),Z6026,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3215,(R Z6861 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R Z507 u76 76),(R Z4739 u76 76),(R Z7632 u118 118),(R Z507 u76 76)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5266,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u48 (R u44 Z2465 44) 48),(R Z6284 u116 116),(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,⟨Z3373,(R Z6992 u70 70),Z3373,Z3373⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4856,(R Z7796 u118 118),(R (R u15 Z741 15) u47 47)⟩,⟨Z1913,(R Z5520 u90 90),Z1913,Z1913⟩,⟨(R u38 Z2770 38),Z6542,(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3586,(R Z7115 u116 116),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3843,(R (R Z7405 u85 85) u88 88),(R u65 Z115 65)⟩,⟨(R Z1048 u22 22),(R Z5006 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2128,Z5825,Z2128,Z2128⟩,⟨(R u127 Z3049 127),Z6778,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z374,Z4360,(R (R Z7549 u88 88) u116 116),Z374⟩,⟨Z1389,Z5147,Z1389,Z1389⟩,⟨Z2295,(R Z6068 u70 70),Z2295,Z2295⟩,⟨(R u127 Z3252 127),(R Z6893 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4761,(R Z7664 u116 116),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5418 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6348 u85 85),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3433,(R Z7015 u70 70),Z3433,Z3433⟩⟩,⟨⟨Z758,Z4901,(R Z7831 u116 116),Z758⟩,⟨(R u38 Z1935 38),(R Z5566 u90 90),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2852 127),Z6598,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3632,(R Z7150 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3882,(R (R Z7466 u85 85) u118 118),(R Z166 u36 36)⟩,⟨Z1189,(R Z5044 u76 76),Z1189,Z1189⟩,⟨Z2146,Z5866,Z2146,Z2146⟩,⟨Z3101,(R Z6799 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z411 1),Z4444,(R Z7575 u116 116),(R u1 Z411 1)⟩,⟨Z1406,Z5190,Z1406,Z1406⟩,⟨Z2345,Z6134,Z2345,Z2345⟩,⟨(R u63 Z3269 63),(R (R Z6934 u70 70) u85 85),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4800,(R Z7687 u118 118),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5448,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6396 u88 88) u118 118),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3501,Z7059,Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4922 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1998 u47 47),Z5600,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6658,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3680,(R (R Z7305 u85 85) u118 118),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R Z7340 u116 116),(R u65 Z21 65)⟩,⟨(R Z964 u81 81),(R Z4963 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u38 Z2034 38),Z5692,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2978,(R (R Z6717 u70 70) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z258,(R Z4072 u76 76),(R Z7503 u88 88),Z258⟩,⟨(R (R Z1282 u81 81) u90 90),Z5090,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2182,Z5994,Z2182,Z2182⟩,⟨(R u127 Z3166 127),(R Z6827 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z472,Z4668,Z7611,Z472⟩,⟨(R (R Z1446 u76 76) u90 90),Z5240,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2380,Z6248,Z2380,Z2380⟩,⟨Z3326,(R (R Z6968 u70 70) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u94 Z709 94),Z4835,(R (R Z7766 u116 116) u118 118),(R u94 Z709 94)⟩,⟨(R u100 Z1848 100),Z5500,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2673 u36 36),Z6470,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3560,Z7097,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,Z7382,(R u65 Z65 65)⟩,⟨(R Z991 u18 18),(R Z4988 u76 76),(R Z991 u18 18),(R Z991 u18 18)⟩,⟨Z2105,Z5740,Z2105,Z2105⟩,⟨(R Z3013 u90 90),Z6742,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z341 79),Z4140,(R Z7532 u88 88),(R u79 Z341 79)⟩,⟨Z1363,Z5124,Z1363,Z1363⟩,⟨Z2241,(R Z6038 u70 70),Z2241,Z2241⟩,⟨(R Z3224 u118 118),Z6868,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4745 u76 76),Z7646,(R (R Z511 u76 76) u90 90)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5290,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u49 Z2511 49),Z6290,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3380,(R Z6997 u70 70),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z745 79),Z4880,(R Z7805 u116 116),(R u79 Z745 79)⟩,⟨(R Z1920 u102 102),(R Z5529 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6560 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3593,Z7131,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R Z7413 u85 85),(R u65 Z126 65)⟩,⟨Z1133,(R Z5011 u76 76),Z1133,Z1133⟩,⟨Z2134,Z5837,Z2134,Z2134⟩,⟨(R u127 Z3057 127),(R Z6785 u85 85),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z378,(R Z4376 u90 90),(R (R Z7554 u88 88) u116 116),Z378⟩,⟨Z1394,Z5170,Z1394,Z1394⟩,⟨(R Z2318 u47 47),(R (R Z6090 u70 70) u116 116),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3256 127),(R (R Z6899 u70 70) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u44 Z569 44),Z4766,Z7669,(R u44 Z569 44)⟩,⟨(R Z1630 u30 30),(R Z5425 u90 90),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2535 113),(R Z6364 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3452,(R (R Z7020 u70 70) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4906 u76 76),Z7839,(R u48 (R u15 Z762 15) 48)⟩,⟨(R u38 Z1939 38),(R Z5571 u90 90),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2871,Z6606,Z2871,Z2871⟩,⟨Z3641,Z7157,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3980,(R (R Z7476 u85 85) u116 116),(R u100 Z177 100)⟩,⟨Z1199,(R Z5050 u76 76),Z1199,Z1199⟩,⟨(R u44 Z2150 44),Z5890,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3120 u108 108),(R (R Z6804 u88 88) u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),Z4472,Z7590,(R u1 Z426 1)⟩,⟨Z1410,Z5210,Z1410,Z1410⟩,⟨(R u48 (R u38 Z2350 38) 48),Z6146,(R u48 (R u38 Z2350 38) 48),(R u48 (R u38 Z2350 38) 48)⟩,⟨(R u63 Z3273 63),(R (R Z6942 u70 70) u85 85),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4807,Z7741,(R u79 Z658 79)⟩,⟨(R u100 Z1753 100),Z5457,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2597 49),Z6404,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3510,(R (R Z7068 u85 85) u88 88),Z3510,Z3510⟩⟩,⟨⟨(R u82 Z906 82),(R Z4926 u76 76),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2004,Z5606,Z2004,Z2004⟩,⟨(R u49 Z2920 49),(R Z6668 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3686,(R Z7311 u88 88),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,Z7356,(R u65 Z27 65)⟩,⟨(R Z969 u81 81),(R (R Z4967 u76 76) u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u48 (R u38 Z2044 38) 48),Z5707,(R u48 (R u38 Z2044 38) 48),(R u48 (R u38 Z2044 38) 48)⟩,⟨Z2988,(R Z6723 u70 70),Z2988,Z2988⟩⟩,⟨⟨Z300,(R Z4080 u76 76),(R Z7508 u88 88),Z300⟩,⟨(R Z1287 u81 81),Z5100,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2186 u108 108),Z6008,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3194,Z6842,Z3194,Z3194⟩⟩,⟨⟨Z480,Z4688,Z7617,Z480⟩,⟨(R Z1469 u30 30),Z5247,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6260,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3341,(R Z6973 u70 70),Z3341,Z3341⟩⟩,⟨⟨(R Z719 u70 70),Z4842,(R Z7774 u118 118),(R Z719 u70 70)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5508,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u113 Z2738 113),(R Z6484 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3569,Z7103,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z88,Z3817,(R Z7393 u118 118),Z88⟩,⟨Z1004,(R Z4994 u76 76),Z1004,Z1004⟩,⟨Z2112,Z5745,Z2112,Z2112⟩,⟨(R Z3017 u90 90),Z6747,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z349,Z4180,(R (R Z7537 u88 88) u118 118),Z349⟩,⟨Z1370,Z5135,Z1370,Z1370⟩,⟨(R u48 (R u44 Z2248 44) 48),(R (R Z6046 u70 70) u88 88),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨(R u63 Z3237 63),(R Z6879 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4750 u76 76),Z7651,(R u15 Z518 15)⟩,⟨Z1553,Z5297,Z1553,Z1553⟩,⟨(R u49 Z2517 49),(R Z6302 u85 85),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3397,(R Z7001 u70 70),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z749 79),Z4886,(R (R Z7815 u116 116) u118 118),(R u79 Z749 79)⟩,⟨(R u38 Z1927 38),(R Z5535 u90 90),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2834 127),Z6568,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3613,Z7136,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R Z7427 u85 85),(R u65 Z130 65)⟩,⟨Z1155,(R Z5034 u76 76),Z1155,Z1155⟩,⟨(R u44 Z2138 44),Z5846,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3068,(R (R Z6790 u85 85) u116 116),Z3068,Z3068⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4395 u90 90),(R (R Z7562 u88 88) u118 118),(R (R Z400 u70 70) u88 88)⟩,⟨Z1398,Z5176,Z1398,Z1398⟩,⟨Z2328,(R Z6098 u70 70),Z2328,Z2328⟩,⟨(R u127 Z3260 127),(R Z6920 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4772,(R Z7675 u116 116),(R u44 Z581 44)⟩,⟨(R Z1657 u88 88),Z5432,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2542 49),(R Z6376 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3458,(R (R Z7025 u70 70) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z766 15),(R Z4910 u76 76),(R Z7850 u116 116),(R u15 Z766 15)⟩,⟨(R u38 Z1943 38),(R Z5578 u90 90),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2878,(R Z6624 u118 118),Z2878,Z2878⟩,⟨Z3649,(R Z7167 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4004,(R (R (R Z7486 u85 85) u116 116) u118 118),(R u100 Z186 100)⟩,⟨(R Z1204 u22 22),Z5058,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2154,Z5958,Z2154,Z2154⟩,⟨(R u63 Z3125 63),Z6810,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4512,Z7596,(R u65 Z441 65)⟩,⟨Z1414,Z5219,Z1414,Z1414⟩,⟨(R u38 Z2356 38),(R Z6158 u116 116),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3294 127),(R (R Z6947 u70 70) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z676,Z4812,(R Z7746 u118 118),Z676⟩,⟨(R Z1787 u36 36),Z5462,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2633 113),Z6416,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3522,(R Z7081 u85 85),Z3522,Z3522⟩⟩,⟨⟨Z922,(R Z4932 u76 76),Z922,Z922⟩,⟨Z2010,Z5640,Z2010,Z2010⟩,⟨(R u113 Z2943 113),(R Z6692 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3703,(R Z7316 u88 88),Z3703,Z3703⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37150 ok37150)
