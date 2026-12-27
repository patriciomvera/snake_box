import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s13369 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 120958627545096) (lf 57349) (lf 57349)) (lf 516143) (lf 114852675792889672658419772) (lf 136352529055840)) (node (node (lf 5838921751) (lf 9002812838871671652388) (lf 5838921751) (lf 5838921751)) (lf 14430134423) (lf 3309861) (lf 1116991671687872552)) (node (node (lf 100066766635142) (lf 129755526299708) (lf 100066766635142) (lf 100066766635142)) (lf 16443613413) (lf 3441021) (lf 1116991671688233012)) (node (lf 134702591025317) (lf 16577896691) (lf 138551552344110) (lf 860278799299035172))) (node (node (node (lf 1409359877) (lf 828753594659684364) (lf 1409359877) (lf 1409359877)) (lf 1728707) (lf 1056887) (lf 1134992876326158364)) (node (node (lf 12550643867) (lf 9002902910864219226148) (lf 12550643867) (lf 12550643867)) (lf 138003407790235) (lf 3350935) (lf 117653516058664)) (node (node (lf 32438747488267) (lf 1062977068562481256) (lf 32438747488267) (lf 32438747488267)) (lf 1908841) (lf 107212853608476) (lf 102262098100282)) (node (lf 135801968418983) (lf 139104933028083) (lf 100066497790006) (lf 122610311905330))) (node (node (node (lf 9740205152082650513412) (lf 107763145670676) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1646789) (lf 8658067553) (lf 837755300114546716)) (node (node (lf 270351) (lf 990907377883168806) (lf 270351) (lf 270351)) (lf 1827031) (lf 3359067) (lf 136347495694376)) (node (lf 92487031319405306755432466) (lf 15906726091) (lf 113262784528424) (lf 136347495694400)) (node (lf 66524816023593) (lf 16577880279) (lf 109964249595968) (lf 127558114336872))) (node (node (node (lf 3422724115) (lf 111063828348948) (lf 3422724115) (lf 3422724115)) (lf 13893198023) (lf 3260681) (lf 1134992876326748188)) (node (node (lf 1351843) (lf 9003056040948131495986) (lf 1351843) (lf 1351843)) (lf 1990887) (lf 3441009) (lf 819754093865517108)) (node (lf 33538661834773) (lf 16040943823) (lf 10939269166) (lf 138546787516500)) (node (lf 1126004372998013082) (lf 16712114409) (lf 113262784675918) (lf 828752495148040200)))) (node (node (node (node (lf 1138821) (lf 127550328635400) (lf 1138821) (lf 1138821)) (lf 70922862567481) (lf 139105067245789) (lf 1135043458626453624)) (node (node (lf 1761431) (lf 8560118002699601379364) (lf 1761431) (lf 1761431)) (lf 1761481) (lf 3260715) (lf 100062001020968)) (node (node (lf 1035927981061849222) (lf 120959568216134) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 15369543845) (lf 3506559) (lf 927841584031465526)) (node (lf 134152566751396) (lf 16577880275) (lf 981891933230809140) (lf 860280998456541222))) (node (node (node (lf 2483200005) (lf 107764488011788) (lf 2483200005) (lf 2483200005)) (lf 125357547602052) (lf 2105591) (lf 6715425576528734748700)) (node (node (lf 12550627467) (lf 6789203551122010554406) (lf 12550627467) (lf 12550627467)) (lf 9224371956933029609626) (lf 3473729) (lf 138546787123240)) (node (lf 1053944578863022218) (lf 66527500509225) (lf 13086605352) (lf 1116994970223116346)) (node (lf 9076653869361651826838) (lf 139104664461493) (lf 107214866481210) (lf 108864806051910))) (node (node (node (lf 1138699) (lf 91263491948564) (lf 1138699) (lf 1138699)) (lf 1663051) (lf 8658034753) (lf 85767544635420)) (node (node (lf 1564827) (lf 891820489767960618) (lf 1564827) (lf 1564827)) (lf 1585337444088922144) (lf 3375457) (lf 98960341893166)) (node (lf 133603213615283) (lf 16846250155) (lf 10939531304) (lf 1135043453861691456)) (node (lf 136351858475188) (lf 16577650871) (lf 119859854393408) (lf 91262015340552))) (node (node (node (lf 5570256915) (lf 134153572876308) (lf 5570256915) (lf 5570256915)) (lf 1695945) (lf 3293453) (lf 4295344168)) (node (node (lf 1351717) (lf 891820490707484728) (lf 1351717) (lf 1351717)) (lf 1925315) (lf 3539313) (lf 927840484519837748)) (node (lf 64324987412501) (lf 13577380161132323242088) (lf 13086916654) (lf 13154902111)) (node (lf 68723839311931) (lf 16712016057) (lf 13087014996) (lf 1044925280483049480)))) (node (node (node (node (lf 1138823) (lf 127556503011336) (lf 1138823) (lf 1138823)) (lf 11806492703664705601568) (lf 141304224653533) (lf 837755296490520604)) (node (node (lf 1515671) (lf 120957285400612) (lf 1515671) (lf 1515671)) (lf 67626072694859) (lf 3162419) (lf 102258876825640)) (node (node (lf 31338833174537) (lf 1044946177378549834) (lf 31338833174537) (lf 31338833174537)) (lf 16040927463) (lf 878304192388087836) (lf 900819986669961270)) (node (lf 31339772698647) (lf 16309182643) (lf 107214598045750) (lf 107764958674982))) (node (node (node (lf 2617319431) (lf 127550328635404) (lf 2617319431) (lf 2617319431)) (lf 118211393151111) (lf 2056431) (lf 810733702350274588)) (node (node (lf 1286173) (lf 107763280085030) (lf 1286173) (lf 1286173)) (lf 14832844956) (lf 3293511) (lf 1135017065582231592)) (node (lf 15839084708) (lf 136355080093896) (lf 107214597963816) (lf 109958679560256)) (node (lf 31339772813353) (lf 1135043461982748852) (lf 981891933633462330) (lf 14765555807))) (node (node (node (lf 5033517067) (lf 107764085309460) (lf 5033517067) (lf 5033517067)) (lf 981897982089117834) (lf 17249050873) (lf 1134992876326354972)) (node (node (lf 4362346525) (lf 9002839868166017318962) (lf 4362346525) (lf 4362346525)) (lf 942187) (lf 3490145) (lf 1116992771199516718)) (node (lf 8929061900174174208146) (lf 8389533805) (lf 136350381572136) (lf 109958679756872)) (node (lf 67624059232299) (lf 13872528070710259515448) (lf 13087146048) (lf 127550328242184))) (node (node (node (lf 12013756563) (lf 747687702123823140) (lf 12013756563) (lf 12013756563)) (lf 981902380672499858) (lf 3490077) (lf 819754091852234792)) (node (node (lf 10773348927598900822020) (lf 1044942878038360120) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 8929278100447367282850) (lf 3252619) (lf 1116991671687970868)) (node (lf 64325255864357) (lf 1657395039200723048) (lf 119859854393390) (lf 13154902024)) (node (lf 68723839311925) (lf 8389615675) (lf 117660831187030) (lf 120957419438088)))) (node (node (node (node (lf 1597579) (lf 120960372588552) (lf 1597579) (lf 1597579)) (lf 680003) (lf 1153060609606910172) (lf 963856087935942684)) (node (node (lf 6107144219) (lf 945863684893851684) (lf 6107144219) (lf 6107144219)) (lf 121510733439131) (lf 3424567) (lf 1135009369000722472)) (node (node (lf 57728185999397) (lf 1062964973934575698) (lf 57728185999397) (lf 57728185999397)) (lf 16040911015) (lf 107212853379100) (lf 963870383332311094)) (node (lf 93696104730989123407757334) (lf 66528305913909) (lf 981884785264377910) (lf 1062954526560845862))) (node (node (node (lf 13356032135) (lf 127556503011340) (lf 13356032135) (lf 13356032135)) (lf 1646665) (lf 1958111) (lf 9150404801462079504412)) (node (node (lf 1286298) (lf 945863685028069414) (lf 1286298) (lf 1286298)) (lf 778331) (lf 3490127) (lf 7516880936)) (node (lf 11142328850567594819598) (lf 8255266859) (lf 4496818216) (lf 7516880960)) (node (lf 66524279136297) (lf 7986667575) (lf 107214866874426) (lf 134153573490804))) (node (node (node (lf 111062084173963) (lf 107764488011796) (lf 111062084173963) (lf 111062084173963)) (lf 7315480589) (lf 3285391) (lf 85769423945756)) (node (node (lf 303139) (lf 945863685833375794) (lf 303139) (lf 303139)) (lf 1990885) (lf 3342691) (lf 6443139118)) (node (lf 31339638579237) (lf 1957999) (lf 100066497314862) (lf 119853210615892)) (node (lf 138001260044443) (lf 16712130805) (lf 109964249792584) (lf 14764113928))) (node (node (node (lf 10182836931262867980292) (lf 801730897652367396) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 64327135158293) (lf 3178789) (lf 98961684070440)) (node (node (lf 30239724216359) (lf 108864805060668) (lf 30239724216359) (lf 30239724216359)) (lf 7852630117) (lf 3187075) (lf 9150512901047276126260)) (node (lf 64324987297813) (lf 7852679219) (lf 13087146030) (lf 14967078924)) (node (lf 1564735) (lf 16846119099) (lf 1117012567442522202) (lf 828760191729549320))))) (node (node (node (node (node (lf 155659) (lf 1044936275599491080) (lf 155659) (lf 155659)) (lf 1564859) (lf 14020102025499227619388) (lf 138551552344160)) (node (node (lf 1237139) (lf 828752495416639524) (lf 1237139) (lf 1237139)) (lf 16577650887) (lf 3162407) (lf 837769590141796392)) (node (node (lf 126456052375714) (lf 1044950569250865212) (lf 126456052375714) (lf 126456052375714)) (lf 15906676933) (lf 3359103) (lf 1135006070466150452)) (node (lf 101167217918116) (lf 16846332147) (lf 819754099167117364) (lf 860288694903832612))) (node (node (node (lf 2483101701) (lf 91263491948556) (lf 2483101701) (lf 2483101701)) (lf 125357748953282) (lf 1056879) (lf 837755296490569756)) (node (node (lf 14698127515) (lf 1044956070835716132) (lf 14698127515) (lf 14698127515)) (lf 9224371956933029675210) (lf 3375425) (lf 6442975272)) (node (node (lf 10994520702000933650442) (lf 1099005865581510760) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 66528037642313) (lf 1116999920441557020) (lf 1116994970222854202)) (node (lf 7010591510958326464662) (lf 139104664576181) (lf 107214598438966) (lf 107764958822456))) (node (node (node (lf 9740205152082650513412) (lf 891802890870751252) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 15638012101) (lf 8658067521) (lf 9150422815860589019164)) (node (node (lf 778273) (lf 1044956070969933862) (lf 778273) (lf 778273)) (lf 1827023) (lf 3391835) (lf 136347495825448)) (node (lf 102816619602099) (lf 16040943819) (lf 117658683621416) (lf 138546787385408)) (node (lf 12416639157) (lf 16577880247) (lf 113262784528448) (lf 127558315901032))) (node (node (node (lf 5570207763) (lf 14765555732) (lf 5570207763) (lf 5570207763)) (lf 16040714443) (lf 3293449) (lf 9298275991627431346204)) (node (node (lf 1368227) (lf 107764488044600) (lf 1368227) (lf 1368227)) (lf 1892547) (lf 3457393) (lf 837768493180338228)) (node (lf 64325524299827) (lf 16040911055) (lf 13086752814) (lf 1135043453861691476)) (node (lf 9224227823600260169882) (lf 136905641238713) (lf 113262784806990) (lf 90163980304392)))) (node (node (node (node (lf 1204357) (lf 111063828348936) (lf 1204357) (lf 1204357)) (lf 70922862567457) (lf 139105067180253) (lf 85764994301980)) (node (node (lf 12282159251) (lf 9002839860469435924516) (lf 12282159251) (lf 12282159251)) (lf 2040023) (lf 3326251) (lf 100063074762792)) (node (node (lf 31338833174565) (lf 1062958376864809030) (lf 31338833174565) (lf 31338833174565)) (lf 1892455) (lf 107212853018652) (lf 100061195796534)) (node (lf 134152768102564) (lf 16577880243) (lf 98966986162228) (lf 860285396503117862))) (node (node (node (lf 13221798021) (lf 120958627545100) (lf 13221798021) (lf 13221798021)) (lf 47834058006599) (lf 2105583) (lf 6862999529118679597084)) (node (node (lf 14698111115) (lf 801731997163995174) (lf 14698111115) (lf 14698111115)) (lf 9224371956382669815962) (lf 3506497) (lf 109956800512040)) (node (lf 1400997) (lf 108807751456828358694338600) (lf 98966985670696) (lf 1135009369001164858)) (node (lf 9076653868811560468630) (lf 1135043461982863588) (lf 900822190994817082) (lf 111063829307466))) (node (node (node (lf 1812045835) (lf 107763279904788) (lf 1812045835) (lf 1812045835)) (lf 6107553867) (lf 8657969249) (lf 85768349941788)) (node (node (lf 1826971) (lf 945863685296504874) (lf 1826971) (lf 1826971)) (lf 1585337444088922144) (lf 3408225) (lf 1116991671687872558)) (node (lf 6863008549520194945170) (lf 15772246187) (lf 13087014952) (lf 109957605916744)) (node (lf 1531963) (lf 9150697582724241866934) (lf 10939531328) (lf 101158827950088))) (node (node (node (lf 5570453523) (lf 1098987168514752532) (lf 5570453523) (lf 5570453523)) (lf 1687752) (lf 3277077) (lf 109955994992680)) (node (node (lf 10773132748219717271556) (lf 909834889216999480) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 1925283) (lf 3178869) (lf 98961684168756)) (node (lf 33538930286629) (lf 13577380161132323242088) (lf 117658683621422) (lf 105014366601224)) (node (lf 33539064504349) (lf 9445854497302812360888) (lf 13087146068) (lf 1098968476816801800)))) (node (node (node (node (lf 1204359) (lf 129755526299656) (lf 1204359) (lf 1204359)) (lf 11806492703664705568800) (lf 139104664527069) (lf 85766202261532)) (node (node (lf 1507478) (lf 1044925280483246116) (lf 1507478) (lf 1507478)) (lf 12765696389844703002650) (lf 3227955) (lf 102261024309288)) (node (node (lf 57728185999399) (lf 1098989372907094090) (lf 57728185999399) (lf 57728185999399)) (lf 16577798375) (lf 89620667170844) (lf 9150512902146787754038)) (node (lf 65424767508519) (lf 2007157) (lf 900827140072210486) (lf 945860936248999974))) (node (node (node (lf 4764803079) (lf 108864805060620) (lf 4764803079) (lf 4764803079)) (lf 7896134315035445444742) (lf 2056383) (lf 6863008536317934354460)) (node (node (lf 33537319477261) (lf 945847186716327974) (lf 33537319477261) (lf 33537319477261)) (lf 138553297944732) (lf 3359055) (lf 113256140750888)) (node (lf 25841409253391) (lf 136355080077512) (lf 102265520603176) (lf 1117002666804314176)) (node (lf 66524279136309) (lf 2023543) (lf 102265520914490) (lf 14967079108))) (node (node (node (lf 11476885643) (lf 891810587452260372) (lf 11476885643) (lf 11476885643)) (lf 1053955576127045770) (lf 17249042680) (lf 85768350105628)) (node (node (lf 6509830173) (lf 1044932977064640562) (lf 6509830173) (lf 6509830173)) (lf 106994141370981130044981282) (lf 3514795) (lf 102258876825646)) (node (lf 8929061901273685835922) (lf 16980484331) (lf 136352529055784) (lf 1117002666804510792)) (node (lf 94905178124558541550665754) (lf 13872496543863466164280) (lf 136350381572160) (lf 90162369560584))) (node (node (node (lf 14161240211) (lf 990883188492779556) (lf 14161240211) (lf 14161240211)) (lf 1089988771729391762) (lf 3359007) (lf 837768490630152232)) (node (node (lf 12148056197) (lf 1062957276547874872) (lf 12148056197) (lf 12148056197)) (lf 7315726437) (lf 3424633) (lf 900818887963639860)) (node (lf 33538661720085) (lf 1657395039200706664) (lf 10939531310) (lf 14967078920)) (node (lf 68723839311901) (lf 8255135803) (lf 1135024766928781398) (lf 1044926379994693640)))) (node (node (node (node (lf 1335443) (lf 127558113624072) (lf 1335443) (lf 1335443)) (lf 1614019) (lf 1139548161054703836) (lf 85768349745180)) (node (node (lf 6107389979) (lf 120959433736228) (lf 6107389979) (lf 6107389979)) (lf 121510733373595) (lf 3506487) (lf 109955995140136)) (node (node (lf 57727112224777) (lf 127558114377832) (lf 57727112224777) (lf 57727112224777)) (lf 16577781927) (lf 89620667432988) (lf 1116992771199860790)) (node (lf 101717107957927) (lf 68727329169461) (lf 981891933365026870) (lf 1098983323579875366))) (node (node (node (lf 108862792450183) (lf 134153572876300) (lf 108862792450183) (lf 108862792450183)) (lf 57729259986953) (lf 1958079) (lf 9297978754052024352796)) (node (node (lf 14765236378) (lf 120959433752614) (lf 14765236378) (lf 14765236378)) (lf 778327) (lf 3539279) (lf 136347495596072)) (node (lf 92484965266054652776169490) (lf 7181262891) (lf 13086752808) (lf 136347495596096)) (node (lf 35737953542185) (lf 16712130803) (lf 1116999922454822970) (lf 122610312069190))) (node (node (node (lf 1206980094170578948) (lf 120958627545108) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1695823) (lf 3293443) (lf 1116978477548699676)) (node (node (lf 319523) (lf 1044942877635706930) (lf 319523) (lf 319523)) (lf 1876163) (lf 3309929) (lf 136347495694382)) (node (lf 31339638579221) (lf 7584211023) (lf 107214597963822) (lf 7516979284)) (node (lf 855786745484361882) (lf 16712130793) (lf 113262784577614) (lf 134148203380744))) (node (node (node (lf 10182981059645083369476) (lf 882803394505752612) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 12618104422856248672278) (lf 3195173) (lf 963869282075574312)) (node (node (lf 25841275035655) (lf 111063828348988) (lf 25841275035655) (lf 25841275035655)) (lf 7852564517) (lf 3219847) (lf 98962489638964)) (node (lf 101716973740197) (lf 7986896947) (lf 136350381572142) (lf 105014500835348)) (node (lf 532543) (lf 2072701) (lf 1135026965952036954) (lf 120958224842760))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13153828872) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1564855) (lf 14020102025499227553852) (lf 136352529055856)) (node (node (lf 1237127) (lf 882806693040685092) (lf 1237127) (lf 1237127)) (lf 14430036119) (lf 3162411) (lf 100059853537320)) (node (node (lf 126455045701766) (lf 127558113624124) (lf 126455045701766) (lf 126455045701766)) (lf 16443547845) (lf 3383707) (lf 1116991671688364084)) (node (lf 1098979476296319140) (lf 16443662547) (lf 98966985769012) (lf 107764958658596))) (node (node (node (lf 1409392645) (lf 120957419438092) (lf 1409392645) (lf 1409392645)) (lf 109964384813188) (lf 115457138689183988937637950) (lf 85766202310684)) (node (node (lf 12550627475) (lf 9003056033251550101540) (lf 12550627475) (lf 12550627475)) (lf 8191345281055680184474) (lf 3408193) (lf 7516717096)) (node (node (lf 10994736881380117200906) (lf 1099008064604766316) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 66528037642281) (lf 1135014318951071772) (lf 102261024522298)) (node (lf 9076653869361651925158) (lf 139104933028069) (lf 1135014320695902262) (lf 13154902076))) (node (node (node (lf 1188989886728839174) (lf 1044925280483049492) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 15638012101) (lf 8658034801) (lf 9297996768450533867548)) (node (node (lf 86441664369572614215221262) (lf 1062970469479448614) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 193522637217886) (lf 3473755) (lf 1135043453861691432)) (node (lf 133602945179827) (lf 16040943787) (lf 117660831105064) (lf 136347495825472)) (node (lf 16711622839) (lf 16577781975) (lf 13086916672) (lf 1342275592))) (node (node (node (lf 3422740499) (lf 127556503011348) (lf 3422740499) (lf 3422740499)) (lf 16040714439) (lf 3178765) (lf 98959536537640)) (node (node (lf 1400995) (lf 120958627577912) (lf 1400995) (lf 1400995)) (lf 1892515) (lf 3482023) (lf 837768494254080052)) (node (lf 29140480991253) (lf 131407344877774) (lf 113262784528430) (lf 1117010363385905238)) (node (lf 35738222026805) (lf 16712114361) (lf 1117005970372755534) (lf 107763145670664)))) (node (node (node (node (lf 1335429) (lf 115461874925576) (lf 1335429) (lf 1335429)) (lf 11806492703664705601592) (lf 141304224719085) (lf 810733698323644444)) (node (node (lf 12282159239) (lf 107763145867300) (lf 12282159239) (lf 12282159239)) (lf 2040009) (lf 3359023) (lf 1116992771199516712)) (node (node (lf 22542605918217) (lf 1098987173883838534) (lf 22542605918217) (lf 22542605918217)) (lf 7047274567) (lf 89620667023388) (lf 100062001102902)) (node (lf 1499191) (lf 16846315731) (lf 878304194132918326) (lf 860288695038050342))) (node (node (node (lf 13154680965) (lf 1044936275599491084) (lf 13154680965) (lf 13154680965)) (lf 98531217785703672605851654) (lf 2105535) (lf 810733699129049116)) (node (node (lf 14698373275) (lf 882806693174902822) (lf 14698373275) (lf 14698373275)) (lf 139103053766813) (lf 3522881) (lf 109957605818408)) (node (lf 1941675) (lf 136355080093924) (lf 107214463729704) (lf 9298276008120105762874)) (node (lf 1515577) (lf 1135043461982863540) (lf 107214866645050) (lf 115461875818578))) (node (node (node (lf 2885787659) (lf 120957419438100) (lf 2885787659) (lf 2885787659)) (lf 120410416439435) (lf 8657969217) (lf 85769423683612)) (node (node (lf 1564823) (lf 1044942877098836010) (lf 1564823) (lf 1564823)) (lf 1585337444088922144) (lf 3440993) (lf 837769590141796398)) (node (lf 8929061901273753084066) (lf 1941613) (lf 10939662376) (lf 109958679658568)) (node (lf 33539064487979) (lf 2039929) (lf 13087014976) (lf 13153435656))) (node (node (node (lf 12013723795) (lf 1099005860212703252) (lf 12013723795) (lf 12013723795)) (lf 50033618231379) (lf 3293461) (lf 6442827816)) (node (node (lf 10773348921001831055364) (lf 945863686236028984) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1990851) (lf 3277173) (lf 98962489475124)) (node (lf 64325524332597) (lf 1657386792662171752) (lf 117660831105070) (lf 105014500835336)) (node (lf 68723570860061) (lf 2056315) (lf 138551552344148) (lf 828753594659684360)))) (node (node (node (node (lf 1597575) (lf 134153572876296) (lf 1597575) (lf 1597575)) (lf 581699) (lf 1153060609606975724) (lf 900805692213231644)) (node (node (lf 1269787) (lf 1098968476816998436) (lf 1269787) (lf 1269787)) (lf 12765696389844702937114) (lf 3277107) (lf 102262098051112)) (node (node (lf 57727112241161) (lf 120960373522514) (lf 57727112241161) (lf 57727112241161)) (lf 15638257831) (lf 107212853215260) (lf 100062001266742)) (node (lf 65424633258023) (lf 68727597867093) (lf 927841589735833654) (lf 122610311807014))) (node (node (node (lf 11208417415) (lf 115461874925580) (lf 11208417415) (lf 11208417415)) (lf 8486466154191170060422) (lf 2023663) (lf 819740898383806492)) (node (node (lf 33537050976269) (lf 120957419618342) (lf 33537050976269) (lf 33537050976269)) (lf 16913244316) (lf 3408207) (lf 1117005965339246632)) (node (lf 61026049810471) (lf 7315742763) (lf 107214866432040) (lf 1117005965339246656)) (node (lf 35737953558569) (lf 8121147479) (lf 107214866743354) (lf 127556503724136))) (node (node (node (lf 13624369291) (lf 1044932977064558612) (lf 13624369291) (lf 13624369291)) (lf 1053962173196812426) (lf 3162371) (lf 85769423847452)) (node (node (lf 6510092321) (lf 1098976173398392882) (lf 6510092321) (lf 6510092321)) (lf 1892581) (lf 3539297) (lf 5637668910)) (node (lf 1482805) (lf 16980484325) (lf 138551552344104) (lf 113256140800078)) (node (lf 102816351084699) (lf 13872528070710259417144) (lf 138551552344128) (lf 97859890479112))) (node (node (node (lf 14161436819) (lf 8560036937906308562980) (lf 14161436819) (lf 14161436819)) (lf 1089990970752647314) (lf 3490079) (lf 98960341893160)) (node (node (lf 1026919682161262724) (lf 1098986073566904376) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 7852597349) (lf 3449251) (lf 900818889037381684)) (node (lf 64325524299813) (lf 1990771) (lf 13087014958) (lf 105014500835340)) (node (lf 68723570810909) (lf 16980599003) (lf 119859854442586) (lf 107763548373000)))) (node (node (node (node (lf 7158066364012550996100) (lf 90162369560588) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1630403) (lf 1153060609204256988) (lf 85769423487004)) (node (node (lf 10537361555) (lf 1044942876696182820) (lf 10537361555) (lf 10537361555)) (lf 138003542139035) (lf 3359035) (lf 113254932676648)) (node (node (lf 57728185999369) (lf 129757137633388) (lf 57728185999369) (lf 57728185999369)) (lf 15503777959) (lf 107212853477404) (lf 102260219052090)) (node (lf 135802102669491) (lf 112434528969722038816768052) (lf 100066497658934) (lf 107764958707754))) (node (node (node (lf 1188972292462395396) (lf 801730896981164052) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 13490512069) (lf 9445859000902036996286) (lf 837755296893321244)) (node (node (lf 1802397) (lf 1098986072358944806) (lf 1802397) (lf 1802397)) (lf 778319) (lf 3408215) (lf 138546787287080)) (node (lf 92487031319406406334308386) (lf 16040960235) (lf 109962102112296) (lf 117655261069376)) (node (lf 66524816023605) (lf 16712130791) (lf 1135014320964337722) (lf 122610312101962))) (node (node (node (lf 5301985295) (lf 134148203708436) (lf 5301985295) (lf 5301985295)) (lf 12322920488879339945998) (lf 3178761) (lf 1134992876326617116)) (node (node (lf 352291) (lf 1098986073164251186) (lf 352291) (lf 352291)) (lf 1876131) (lf 3285391) (lf 6863008549512073887796)) (node (lf 64325255864371) (lf 7584210991) (lf 102265520603182) (lf 136347495694420)) (node (lf 1126004372998078634) (lf 16712130745) (lf 963883583041880142) (lf 747687700647411720))) (node (node (node (lf 83418980840616371454885892) (lf 7305712384087305895972) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12618104422856248573974) (lf 3227941) (lf 98962489376808)) (node (node (lf 30239724199943) (lf 14765555772) (lf 30239724199943) (lf 30239724199943)) (lf 15906709733) (lf 3391869) (lf 98963563380788)) (node (lf 134702591025331) (lf 8255332403) (lf 136352529055790) (lf 13154902036)) (node (lf 516155) (lf 70926889558077) (lf 10939662432) (lf 1098976173398310920))))) (node (node (node (node (node (lf 1106053) (lf 14764441608) (lf 1106053) (lf 1106053)) (lf 35738222010401) (lf 139105067245805) (lf 138551552344176)) (node (node (lf 1499287) (lf 990893084097576996) (lf 1499287) (lf 1499287)) (lf 9076798001593970114710) (lf 3244331) (lf 100061195714600)) (node (node (lf 1035927981061849222) (lf 909835989533933638) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 16443547813) (lf 3408255) (lf 837769590544482358)) (node (lf 134152768102578) (lf 16443662515) (lf 107214463828020) (lf 122610311790628))) (node (node (node (lf 2483134469) (lf 1044926379994693644) (lf 2483134469) (lf 2483134469)) (lf 1026930679425286276) (lf 2105595) (lf 85767544487964)) (node (node (lf 14698111123) (lf 765703200144965670) (lf 14698111123) (lf 14698111123)) (lf 9224371956933029675162) (lf 3440961) (lf 136347495432232)) (node (lf 12550758539) (lf 62129453998121) (lf 10939121704) (lf 1116994970223018042)) (node (lf 9076653869361651925142) (lf 139104933028021) (lf 102265520652346) (lf 14765514812))) (node (node (node (lf 1188989886728839172) (lf 1098968476816801812) (lf 1188989886728839172) (lf 1188989886728839172)) (lf 1908937) (lf 8658034785) (lf 927827290380304412)) (node (node (lf 1269911) (lf 1044928579018129450) (lf 1269911) (lf 1269911)) (lf 193520556818464) (lf 3318163) (lf 837768490630152238)) (node (lf 102816485367955) (lf 16846250187) (lf 119857706909736) (lf 138546787516480)) (node (lf 16711622837) (lf 16577781943) (lf 117660831105088) (lf 90162369495048))) (node (node (node (lf 3422773267) (lf 129755526299668) (lf 3422773267) (lf 3422773267)) (lf 1071978770998051014) (lf 3244301) (lf 102258474074152)) (node (node (lf 1466531) (lf 1098979471933276216) (lf 1466531) (lf 1466531)) (lf 1990891) (lf 3506545) (lf 900818886352961588)) (node (lf 64324987412517) (lf 62129856946281) (lf 10939433006) (lf 136347495825504)) (node (lf 35738222026781) (lf 17249018041) (lf 119859854393428) (lf 120957285203976)))) (node (node (node (node (lf 1597573) (lf 14765555720) (lf 1597573) (lf 1597573)) (lf 96718788228421268288241696) (lf 141304224719069) (lf 819740897712603164)) (node (node (lf 14429905047) (lf 909817289648865316) (lf 14429905047) (lf 14429905047)) (lf 16644751560) (lf 3506479) (lf 1135007169977434152)) (node (node (lf 57727112241189) (lf 120959836651594) (lf 57727112241189) (lf 57727112241189)) (lf 7047274535) (lf 107212853067804) (lf 1116992771199598646)) (node (lf 31339772796967) (lf 16846315699) (lf 100066497396790) (lf 105014501015590))) (node (node (node (lf 1105927) (lf 13153828876) (lf 1105927) (lf 1105927)) (lf 127008023109831) (lf 2056439) (lf 810733701276532764)) (node (node (lf 8043618171440365453450) (lf 8560118003799113007142) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 16913244378) (lf 3547567) (lf 109958679560232)) (node (lf 1941669) (lf 128108541542600) (lf 100066497314856) (lf 109956800512064)) (node (lf 35737953558581) (lf 1117027414004498612) (lf 963877535123947578) (lf 14765555775))) (node (node (node (lf 5033271307) (lf 97860561813524) (lf 5033271307) (lf 5033271307)) (lf 1053962173398212802) (lf 8657838145) (lf 1116978477548437532)) (node (node (lf 122058542629014) (lf 828760191998033970) (lf 122058542629014) (lf 122058542629014)) (lf 942181) (lf 3473761) (lf 100059853537326)) (node (lf 8929043885775664726162) (lf 7584194667) (lf 13087146024) (lf 1117002666804412488)) (node (lf 33539064422427) (lf 113643749955258445950943288) (lf 10939662400) (lf 14764048392))) (node (node (node (lf 14161207443) (lf 6789149506826970382372) (lf 14161207443) (lf 14161207443)) (lf 1089990970954113218) (lf 3391773) (lf 136347495284776)) (node (node (lf 88255274414891845003001860) (lf 120959433900088) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1990819) (lf 3309941) (lf 98963563216948)) (node (lf 31339638464533) (lf 1657395039200723052) (lf 119857706909742) (lf 105015708942344)) (node (lf 35738221977629) (lf 8389615707) (lf 981902379597906006) (lf 91263491948552)))) (node (node (node (node (lf 1335435) (lf 120959835652104) (lf 1335435) (lf 1335435)) (lf 614467) (lf 1153060609606975708) (lf 85767544438812)) (node (node (lf 3959660571) (lf 891820489365307428) (lf 3959660571) (lf 3959660571)) (lf 121510733439179) (lf 3309875) (lf 1116994970222805032)) (node (node (lf 31338833158153) (lf 1044950575425060946) (lf 31338833158153) (lf 31338833158153)) (lf 16040911047) (lf 900809546141335580) (lf 1116992771199762486)) (node (lf 93696104730989123407855638) (lf 68727597867061) (lf 927848737836482614) (lf 1044940128051331110))) (node (node (node (lf 13355901063) (lf 14765555724) (lf 13355901063) (lf 13355901063)) (lf 8486466157489704943750) (lf 2023615) (lf 819740899725983772)) (node (node (lf 10478020867438799962132) (lf 1044926379994873894) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 794719) (lf 3457359) (lf 6443139112)) (node (lf 11142328850567594852366) (lf 7449960491) (lf 10939269160) (lf 6443139136)) (node (lf 66524816023607) (lf 8121147447) (lf 102265521045562) (lf 129755526979692))) (node (node (node (lf 13624500363) (lf 1098976173398310932) (lf 13624500363) (lf 13624500363)) (lf 8634058124478159274122) (lf 3195139) (lf 1116978477548601372)) (node (node (lf 1335331) (lf 891820490304831538) (lf 1335331) (lf 1335331)) (lf 1925349) (lf 3162467) (lf 136347495432238)) (node (lf 33538930286643) (lf 138554371817700) (lf 98966985670702) (lf 1117005965339394126)) (node (lf 138001260109979) (lf 13872528070710125199416) (lf 109962102308936) (lf 13153501192))) (node (node (node (lf 46732801187861) (lf 6789203550022498926628) (lf 46732801187861) (lf 46732801187861)) (lf 8929206034056095482002) (lf 3522847) (lf 900818886352863272)) (node (node (lf 1368103) (lf 1044956072177893432) (lf 1368103) (lf 1368103)) (lf 7047258149) (lf 3539321) (lf 9150485879449511854132)) (node (lf 64325524299797) (lf 7852679251) (lf 10939662382) (lf 13154902028)) (node (lf 11658900736126696767540) (lf 16980598971) (lf 119859854573658) (lf 120957687906312)))) (node (node (node (node (lf 872488965) (lf 13153501196) (lf 872488965) (lf 872488965)) (lf 1663171) (lf 1056891) (lf 1116978477548240924)) (node (node (lf 10537361547) (lf 1098986072224727076) (lf 10537361547) (lf 10537361547)) (lf 120410684874907) (lf 3277117) (lf 5637668904)) (node (node (lf 1400875) (lf 134155184144500) (lf 1400875) (lf 1400875)) (lf 9076870068535266164902) (lf 89620667564060) (lf 102261024358458)) (node (lf 135802102669479) (lf 112434676543674628493180980) (lf 107214598307894) (lf 107764958773298))) (node (node (node (lf 1188989884648439812) (lf 90163980304404) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 1646791) (lf 8658067577) (lf 837755299040804892)) (node (node (lf 270359) (lf 990900780813303846) (lf 270359) (lf 270359)) (lf 1827035) (lf 3490135) (lf 7516979240)) (node (lf 92487031301390908245950482) (lf 16846266603) (lf 109964249595944) (lf 7516979264)) (node (lf 66524279119913) (lf 16712130743) (lf 109962102112320) (lf 122610312167506))) (node (node (node (lf 1204243) (lf 108864805060628) (lf 1204243) (lf 1204243)) (lf 12322920488879339913230) (lf 3211529) (lf 1116978477548830748)) (node (node (lf 417827) (lf 9002902918560800620594) (lf 417827) (lf 417827)) (lf 1925351) (lf 3375473) (lf 819754092523339828)) (node (lf 33538661834789) (lf 7449731119) (lf 107214866432046) (lf 136347495825492)) (node (lf 1126004372998078618) (lf 17249018101) (lf 981897981551394894) (lf 801730896981164040))) (node (node (node (lf 1237015) (lf 8560090981101837107236) (lf 1237015) (lf 1237015)) (lf 14430134471) (lf 3260709) (lf 98963563118632)) (node (node (lf 88859811084653856798556166) (lf 127556503011388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15638241477) (lf 3416479) (lf 98963563479092)) (node (lf 134702322573477) (lf 7718199347) (lf 138549404860462) (lf 14967078932)) (node (lf 516151) (lf 68727329366077) (lf 13087146080) (lf 107764488011784))))))
set_option maxRecDepth 524288 in
private def p13369 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xcca380c3ef08091be625b84ce89770b342458402832f0ee40cb447388e612ea37bc0ad03bd1bc626184ca8d97022414345058e02141406a86f089cf0dbc27384d105891a061ae8931091a0dba282c7050a0a1c0204fc09d013e0072282c6f108960b3427884c9099e24ec27186cb0d020d74282893302261bdc09c826900ba1be24aec4c30969256e26f836e92af02844a5494f885210bc20c43c1878210f24a6c24b128b0d7c12e438b871610f24a0c35f0249125616084948a1314241b74423889a108a49ac3f304960a5212fc05d04bd24be1fc82aa9253021c0d34927857a017422d442384220dce274836e86070c0c11142a981460aa21b6c37308460db2108c0d1089a0842467c4ab09a20b32441c4e306e113a625684e88a130b34283c4d109cd141638286cb064e24ca245c4dd099511d624584748a07031426b431585fa0c5227fc0750722054205fc3b5017d13f6102894c861b08ec18644f9804624a2278c1fb125d0a4e15c829289db096448e44e583f6250203dc0d900f5134e15c8934898f00a4441421385f6233a09dc0df027503ae06c80ea826f07ec1094125840204da06ec0dd024906660ff819881ff036c07f4139840204e2077c0d901dd048e06e812281e30364078414181be050209ec0df027912be0fd8926841f07ec107420d83f60832116c21504590a5615c829484bb0af412e4473895e11ca256c4af0959031626980c488e3134c23844b989a612e2002c4c7000911a6263846889c7139427144b789ca12da26ec4ff09f9130e27f84c288ef141423b445b8a0a116a260c505098112ce28284b2893b141424e44d989ba13b224fc4dd093d119e278846685a713e4169445589f21152212c5070849135e284842488ef140c21242d389ae0b4a23ac4d905a5031623a80c488e711dc062445b88e60312002c45b0009115e22b800488ab115400241d383fa074a13ec2bb04f9097e15e825e858b0adc16242c7856e0b1a164c0d5059124fe10189568453086c11444db8406136a495c44f125524f619d894490ef087c49e44f5872224fa1d6c2ad075903d607080f484cf0b0c13342a3857e0a8a111c21b0445095e10f825684a3087c128424f843e093a0d2c205034906a610281a8835708140d5426f844209ba0f1c20303c5077610181dc83b7080c0ed410381c6040a084c0e30211052e073814a829f039c0a74277844209da138c22104e104060718100846b087411a428785820a1a0d3c205034d054e0738152829b039c0a6415181ce0542094c0e5025108ce10e823284a7087c1294255843e095213ac22104e90aae15f82aa854f0afc15342a5857e0a92154c2bf055105c610f81708073087401c44bf8442253a18ec0e110ed041618e81048937126c26984be893313d424c48bd814202e245cc1010206001c16a80f4846f22e445e403980720c7411b401585c6005449b42c9856e113c164495983ce22d2139c22104e522e645c82791095245e06881e7012e02da25ec279122909ee13c8916817f111c15d829304da1304261850509fe132425e82c9017e09ea45ac0d511690a4e04d83f304da0a4a4abc3f703b90b3615b82cc8347081404381a292ab1334279c4f509e5254e15b80d305911f66285853b0a9614d40f388b48f9f201c3ec80b50f9d0c5618a832c84e70e441394951813e02e2139c07504e522d615b844f059224b4108484d909a209405a88b483bf080c0ef44a1818e024a245c4a1091508a60158228929f0afc160826e86370c6c18c843c827f037c09f47278cae1c9c0f3873a89b70fdc0ef432b844209ca186c30d00660cac02184db08c7131c231494d810e06a2342c0e3062a040a246c6850919078610181e09297080c1fb81e0872f10fc1cb8402928f013419a805b128e252606e804d0249251e2428464928b0374028812490ef0c2401580f480f7018c014817904f2220c43b807a88db131c2364107863a041a4a1c077016d2506221820e85970adc22582ca892313e4248493f80ea09da0cbc1ff032d24ae0fd892a820b038c01c8104927b028c04f825092771414246446f89fe11ba49cc685096524de0718104820f038c083493581320a52499c35d06e124c61ae80f9027124be15b80d512560b2c496c4ab09a3134c268492b81aa084a494c10d01da010602084fb88f6117e27d845e91e700cc02148eb805e010a473c11b01d9234606c802701e1233e06c817501e1222e1ff839e80fb09e4031807c91070bec0bc80f090ef11fc235c4dd08d5207610f834b00ae094a20ec2f106ca0e0c21e42258436089220dc41b084e1072346c0870386024a258c4c709611a1628284de890b13e424244958112033a22cc4590929089e10d82268927086c114448389f2120a243c49309e2121a045c08d011600721d8c085010600721d6c3f501460a9a083c039020d08460fd8210837f0ec416c83ac836706cc0de81af03761a320d9c1b30e1e06c435341b3836606fc3424171813e028c12a416d91d60964479416b91f6096448040ed81b203b20aec16b103a057444a815911a905ae43b816d02ae05ac440415d82ba05c443c481d903a21de441816302ea21da441c88b02be234240ec883119e059c47347c7806a033a3e2c7c70f8a007c011881c8f8b1f1c3e980270f891f1e010802500521f1a493c0d5041d) (q (ReplayFast.packedGroup 6 0xd823c9c43f072a0f42257c181082910860d784ae87af039c110839105e105160a281a687a70f5c21083d287ab07a41f8839508050e66223839907a91e4619582aa8c531e644ae879a87ab18a416242a9855a0aa21a5c08f03550a161a583d504760a121a5c7910f2620a4452428586960a12270c32309c120a60b4817910fd1ff60f983ac86d311141b444bf8646035425f47eb88960b123c9c79110890f563c983d48fbf08ec44b44bf889612fc16647db80e2033a0b6c16d105112be0f783ac890702b405282748083008c02084ae81ff120c07f47d580de09d23e9c3e906610d2e074834b0fb605943fe43a9886210ac1d4468b8d4a06dc34543d59142210c0b4887c850b0d2c3f5420f841e0f8c1ea4037806e0a1411a47b58d7e1ed435244e1888a13823e1c23b12150eb6164892d07591ed622788cf07591ea64aa82cc89c30edc1b4c36907aa13cc27044bf899e138c1b4403d804600f222ac4bf08a900a60b08028845b0be4116479586221e5203ec02500f91e6e02e894c8f33026c49a477b81c222e2257c0230ef5074e0f681d2875b113c25742bf857e0eb2189c311062610f23cbc38702fa0eba119c03704651e5619e82fd05e11e4e3c9816702ca21aa3c9c85302f2237a3c8c79111c205e442a479182ce0594436403d821a00f23b2c2c3019d0aee15b82bb0ec91e3e0f281e70c5d0d861b082f08f1b015414d82548f17111c4b04789860e1e22370c96b0dc1119e183818108cd1e260c080f48f03066c0e44229861208a2241c48308b9010e018804289f300c427c40ff861e00c408a80fe8ef70bdc473447388e6097201cc79500721eea3bac44b0a111db617b88d08e2f1f0c322c0cb057e191236ec38702a1093e15f82c304a2093c00482d7092513d616082bf09e91b1e02e89408d0b034c166850706e119ee226820c8953220c2544651800e0b5411344bf870a12fa322c0b9056113d611084f486830d04127463d87f202b40f0462992aa0f4222ac06f065509f60a0848704f90d2e1a5816702d21f4a1a5c7d502f21f7a03ec177016a01f2151c3f5054501a61a5825480970864034804b08a913be04880ce89b30abc05182b481db028c155403d81da1204231803c845b05dc11680b509de11b403e43a98752105224dc3c912c50b3e09380a903b500a601481cd00c20374244848508b211e40a082cf01e1125e001814088eb1204236807888cf0f941d743e3895a13da1bbc6c70dba03e4339430b840608141c3817f0299002e0bd800a85eb080c102838702fa0532116c27906ee222a0acc1cd0f3903360ac83e301990856173812881bf0134027879d09b21eaa066c49b02b218a43b88203040a040c16f8101002204a407188b902aa0c2c017834f0c7a1ed406684670f521e8c3cf879d042a08ec17a80df0efa1ee43d2806106f2073423a81410f5608b424b4475867611d449e463d835a25a2066c0cd0f690bd60718205030222e2066c0e3019a081417a87b9117206040494629893618a43da82f70f09073e0e881cf0a0518a60ac849b0c5118ee18083ab05ce0d5a319c1b50e2d12c60aa863b0f0a18cc3cf425388aa119402d422d896208b4129434f8406081431e810085a70d3c169463d8026054c17081028c77080c102814d02960b840098108863b080c10287b9063a1e7a314c6290f6908b612d822c8c531dc4314811b0f0918a623387a90c521e12319c15f0f4918a601180ed008308ec019804089b3080c263c34b00ae04a224dc159040a126c16a81028937126c0ac44bb889e13c224dc2050926001c0804467840a041a1f1c2050d0905660ac877a848b090411141598936119c3c0802902b20554122848108da136403c424588ce1e0406c84c70f361e443b684670f0200a40ac81550c520bdc3cb84bb022e1e341f18245066118a6233878102b2055407844d98f1e02d43ba449b80c601843c9849b0f150bfe17f82228937080c102847d80ea0e440a944678ef61dd40ac8433040610b4064812f02561e643c780b90f1202d423e84670f1a06040bd879b082a1e2c1ff81cd0c8911f63c7879902b210cc101842d0c7a07343c5817f0f3610541ff865088cf1e3c0ac8433040610b423381b50c2207340f4878b073a1882233c78f02b210cc101842d040a18cc0e681e90f1618ec1cec17f08290c761c3814c861b073413ec33512910666233847c82b703c41ce84d908fd056618e878102b2056c3c782050dbe080c36e80c903ce02e4314400b840608140a6814b05b2002c07a415b92d206b418e8781128a0f340ad83e905161dec3cb876d00520bdc08d830d0cf60ee40408199093609f24b5c679036a1baa4b4c0cd01250c7618e8790928b056c102850503921e340db81b90ce905664a2878b040a05640b3878d12d21e6a0adc9450f16056c3cd81690ef5056e4a2878b040a1dec0ad878d12d30f940e44945840608140a6814b05b20e1c005877b01ea1e6c0bc878087170e3c1c5440587e2101225dc02901d503be02e89448087010c27d80ee854f02b41fc82a68883110425d41d3812e0fc40e94967878e06aa0ccc3b9010206624b2c3230d7d258e047828692c30ed41e8495f813a02e2276c83709da243a037c07300de033a4adc2030142033a498c0a103c1065e04081968e0b028426d433388ee256a198c33105aa) (ReplayFast.packedGroup 6 0x10541d3882907460e4c0288359086a09a4323828904821c8403a84fd024e03cc1ce812b076224fc049895100fe01641248317012e04de38681b503821c6a04bc1a503f604dc32d86db0e521d5c15d80d1012d04de224831901a204dc1f184a7064a13cc1e843198cb20c944784317862e0c6431280d3058e1324259870f03721b3c077870886330b240da81c109921c4c45c86d0862f12ec31280d3058e133426484f30e1e1e2c1e983250e79051601484af026210c4215841502fa1064048886d09b61c1405682b08053014421d8431087210ac19e8029028a09a432383650dee1c843ca812f06361f720a2c02906aa014417e812f04d61f7400a814480530c64096812f06aa071c414833d00a210d4439826b06c6098c18b8431085610d420b80bd074605f436182230a2e0884014836110361f3c193851e8633070c0bf8355038e20a40288319082606040d3431984d21bdc0e1812d025e06243f088bd0cc50b3e22584e6834f1fa42df811b021a230a03ac431085610541d183a9101a05fc01a8074828b10d4071880d02fe0d8401a8144834b23c43a083250e7d05fe18c810280eb10ec21c842b086a06940d381a906c205fc18c841d02610146218842b00a201d40978415095e0e9c04441e1825e105203ac05101e60384218842b06b210d413482cf082a12bc1ce83a7012624a425080b9025601fc0f087d900b2092423987ed058e125426484b3097e01d4270c66901de1a7203ac8b5036e01d225fc6b501de19ba239c6a30c361acc349866d03f6034415e809780ba025c23944958fda0b1c25d83d7899219a445c869c859f04bc02840758d06079c3074051886210ac02882cf082a106409883a3074e0d141eb886f087610d4361828f00ea0a6424a43d7859e04c41a280e500a2191c3268889024f10d427e82410262039401683b1024e2382167c05106b20d3419e835507ae0bf446782cf04d60d8c0c583a305e214f42d5855087af0144134818b07460cf421d8431087210ac21a812d06ca0c6c27e83d70cc6060a1ebc4a103c1050e3f988de80a306b40288143026203941eb864d04d50f5e29d84bb0a95050e0e3805104d60d8c439812d06aa0cf40d684350386050c05e8317882606241eb86c282870d641a682cf028624fc44188d0859f14fc2a9854f0a7612fc2a5414386b21f443da87ed09c102960a1893e80a310c421580510752105409883a302fa03941a286470c9a0bc4444831701ca0244436803b059e136c05288930039014609682690dee090402888bd017a104c0e1872c80a30d3411c815506b2225c209889b00a21f3c30d88030c39225e0e187e08f6b1ed442a877509761a92449c2410059222618c836490eb22d435647d18d3612ec35647c98fa2044c3e4439d886210ac1ce44af886210ac257487384ca09aa437c31704ca0d92401c7ed0ee91c363a081b90e191a263518689036e1b023f6c0d501a6184a3dac7ed0f691d7e19483270ebd1fce27485068fc310c4215841703121f8415847ed8fda1dd430d47ed8eea108c35147e98fe21f9c087881a8b7f228c08a887289f708dc08685be87630ec404940518046014427d80ea8fb31f642a580d50a751f8631e86628fbb21bc3f687e90fba044c3f047ed8fda046408587f28fdb1fb4401486f90de0474088811710e921be449886f022a2222449c11b021a22ba422c5530a6206dc29d480d863224da3f6c10f0fd91f8e47a827911d91f563eb881504f220322ebc5d710121f8c08787ee8baf175c449811510e1175e086811b116d16fe11b8115114a09ec42243119132210413c889e85fb0c4417e832e8b57152429b84bf0a99145e21d8435051e1b0c24a82210faa02b41b085ab0bae16fc4ac851686770bdc27c4029867608ec48388d710be23e444b802911910cee47f889d10ca244446d88cd00530cec014403d806200f2361c6cb051d1a2e34586c290ab1a8c30d81e70d251c6634d83ad0d59138634486c109c21afa03ac07503051be61c8807480a3008c023402980a200a2326c431085610541d483a306c1191e13488548953113425482108c4b191c32586250c9a1fac37c80ee8113024c044828e87a3112438c83d091c310c4215841503060e8c33143e388920f8c09b427180de09c23eac43b08721f5246fc44d026d141e226836e86db1fac283836c91a3039c1b046478a260d84323436b889a0daa467c42b086a1f6e1d383ea8e5b0624331c7db02a5190e33181e903e6190a331c66303ce1cb245cc4b301dd1ea622387a90f1522860a782ed076101660638059076111061ca844087c70f8c1e9488b87460622441c43108560e8c20b8149056121fe19e83568e6b0d54178407580ea09d220ec34508391c3e38786d70e461cd40ff8097124d1f6e21d843900da1f6a43ec12700b121b621d8439019e014c435472185ca0bac1b246318c621bbc39081eb0c99083e224820e8e330ed41db871890d70d14094408d811a00ea372c2d50dc91d1e3a3864d03da1c82372c2d706c901de03b88628c6321ac31881e70dc921ae0f781e50c812156171885484bf050c26d80c7034d08ae11582cd0df2097a37bc2e105ce0d92212c2bd0f320fcc212414982921bda42ac2e906c9214e04b81eb1285069607180e70349210e218842b08291096261842490530c44196436186c6))) (q (ReplayFast.packedGroup 6 0x65610e8221076a0edc0ca4233843a08842cb849b0bb901de1db8076842f0874110855b093615b2109c5ef0936166a0a0c37f028108461ae857484130d742f141cd87de110c20140cb819610f20a0c06b039a0504243893c840f02840ed41f9802a011204ac35d0af902061a8855480ef169424d85f280bb1734040851501a607e42ea85630436087410f82c7099212cc02e85c90f36170c13380290b0e1714158807680bb173402e80810a2a034c16384cb08de08e40fc85d5043a087c11083610b52171442985870052099c135408183f2175404085c30586087410f8267005200642d4829f0b9217342e8844b058a132426084350442171414986cb0b8d006600c800f0e0a0ea44ad408180ba08e412d826a80bb170413485cd056e07e42ea85630402087c11085c300ba08242e48361057e081c2d485150b8a025406982c70992132c22d846f10a6161c14485c701021a342c842098b8617340fc85d50ac6092c3cd8629096a12cc2d484c30992082428a8957023f047c1b9420989a6107c4a94207843e088423941f983f20d442e841f98ba217342b1835d059d07de005815e83330c9c1b840ab8156027a0c8c191017106562cf849b0be1064e0c98601089618120c9c445088e17fa0c8c0a102a5063e10f8221054505e61a8836e82eb02f428c4161843a087c1ac835b04ce176a0afc21b043e13b20acc1e90881055e0ab8175013d055e0ab884702c620f20abc16102ee220209fc411081610f2054c0a910f904f60f48404809f1074027413b867a0cfc21e41358caa1ce43ad87fd0ec1048e3a381230c8207cc395412383ce0aea07ec3a1074a0bc206ec1cd092e0372078c1b90dbd037e1e4834a809f013c44f40c580de0a5c13880c505020b9c06f40e984c208ca06fc78d019d03660ef84c6818b0a5c13a40b3815a09d2055c16702ea05e4427409f813e05940b988d4813f21740af8856808b0efc022409b83ce0842020c11b008101f616083c080f70b641ab406584960fcc04d879900ca131406084b704b9019e2e1854103821792032c2cd0de20a52031c9390f3501863f1885880bf01ac09f404f81d2107446e816510d1012e01380f10332016a01cc2e505ba0cb2005c2e905b60d5a002c09f0171000e3d28203009e00e40aa800b0f0a03341018205000607343cf847d0eee1eb401380050f720bd43d1877d021602d4031847501d500160058003039a1e7c3bb8785004e0814101847d0f5a084c240846d00fa1df2001c00b0f0a080c10280030f3e11f43bb87ad004e001417a80610efa1ee4240846d00f90016102820300061e7c23e87ad0432002c3c28777004e037c01c8155019a036c3b481f90f46042c0758479090211fc2428469093e048c06e813502660ce403280fd03260644002804b00be054c1c387b900b602cc06284d704120ff40fb406580161e1406687a30216080c10286828007000c005878500c2009c3bb4061807205540058785019a03ac0868770800700e40aa80cd08f21214248806500c20b440a0813d000603e4091406188f20184032c48512921dda030c479092200e40aa80cd05a20cdc19c8335027a065410186910ed207e434a844d066500e60058785019a080c102803900c21e940af837680c300e410187a5039a013e3ce84c7025a1eac02787b68073002c3c28203040a1e7c18e847d0f5a01ec3be400b81561e7c0058769019a080c0fc820500721e8c0c78777025e04ac0ac87a50f6e1e743838157061a081c10481350266122422c813b027a019c032837d06f6140a01cc0ab0f3e1df4030803902aa06043dc837901561e7c097812b02b21edc3ce827d0eed00e63be80ab0f3e080c06481590f4a02e43bb8161016a18aa005c0d90072002c3cf40398f4a1df410180c902b200e43bb40d981b202ac3cf8159825605643d240ab8eee04bc3db80ab0f4903663d18203040a1b3436981b50ccd02ae101820508fa0c2c3d687b9045a1df2027c2590eed00e605c80b50c4500ce01987b2805700ac1844033806608a43c340338ee6013c16082c3006200cc01c404f8ef2009c06c82c3049e1ef410b804f0f661dfc13580ab0472090c11e8457092a1eec22f88f2849f093c3d940ab80c6018405544958e2e046c3b940ab8f4213d43df40a78156029a247c4f30f25123605683f903bd0c161828222814f029c00e4017802e0bc2239c3f505550d86056892e827f0dfc09f406987420e941b0405780ae01a2224c7c70211107620e817902ce214221dc8c9119a08ec3fa44398fca1f7c44e441d908205a443d4419871605320adc2fb02b50e261c6838908790e0e1c1838108790ef622684f087770ef41dd82f0808f0d4c39a4045838a13f200bc01704a90006023800100890e761ce86aa86130c24113427b924609ec43243e3864619fa09cc35d06de123409c43d3810e024a1e8c35b04190ea60738083010e22821cec6bb06461ae21b9c6c701de12e4247420d889a0dcc106436988961a121b1c06300c223621a2c1e90c210c6626c80b905690c5e30986a903da1a4215dc1e90cc108b6012822c85530d14444414987f2052214fc3f5055107ee1008680834b104c0c5414580aa0a7c05741278c6e03e4313409784f220d203ac1b70d0d01461928368805310c42158029082a0e9c0a28089028a00a41d484310856) (q (ReplayFast.packedGroup 6 0x113c098834d02ea058428f417580ca079c09e85b682c301941ae834d0a11056e0ad834d02c1034e06a80d30a25059e24988b082cb039403280e102ca172c28d85fd06ba04c41a6842282cb056c1a688b502c3019428985cf01a604f20adc0e101ca04c20acc0d3059504f61ae8774823f038416e82eb01ca0d5c09840ed810e06aa068c165109102fe29581b50b0502de28d81e70b65027e1b584e90cf502660d581c880cb039c070811f00ca02fc2ae80990312155a04cc0990ac207941d685728133039c07080ec80cb047c2b0857f02b2143406881f3027a155c0ad84ab094611c424e80990ade01942ae81d302ce05a404f40998ac203440ad84a509ba12ac23884a7093205840f980e301320fbc0e68397016e15ec0b48045051615640cb856a82cf245c2b04159823e039c070815901db06b407681618ac2038c0de81af0af601142ac41598afe15dc09e85570ac205642ae81e90cf60d440ac855d07e215840f4844d094a1374200839b0acd04f608f80e701c2062208fc561023e15fc09e81f303d214340ac855c82bf039c07081ad0305056e2b081f101ce038c27281ad035e068c2ac415981ce0394103411f8aee047c09ec0e105ba038c17285270bae0f84196411f8726158422680e701c2039449f855d03ca155c1d3857b030606b40e185590a4e0edc19283cf09ee12b4495857281eb039c16e82e5065a234a076c1850aad027e07380e1013e2252032c0ad00c902fe07380e5127d02961ec83df0879025637984bb0dcd01de13d87d5022a08da033c16702b5019607380e507f2078a02ec2ab054a0fd415a40158d6e185c34f87fd0d79003e402823b11fd002e02e85e900ca1764007806705b6086c171854b065e0c9c00a88f10016204202ec07700b9020611d88e8801f017403b85fe8017002c16d821b001e08840e383e507d203d427d40778976019e033800b03f20292033c07700ce017406a82cb099e138c226800b002a011404a824306b214241b88327010214c40d780290a59025603b806700ba035416584cf09c6113404a80ed033101de00581f900ed029602e854f036a168a04ac05d001600540228077089e035414580670a521514115854080ef01742a581b50b3d018e1ae80630a0d019e03280670a7e164c0da805c80cf07e40054065851a002a00cc4510fb5002e00580650b7222f400585ff0016088410f80650b720d842fb8521012a111c4a984c9096615e43cd81790bc5002e032821f044201dc00582b106c214442da855f012a01941ae8369064a14d2005c1790016006410f829f00ca017403384bb0b6a17d42ba89570496047a033c05d012a06b40e083d3108900662f0805d00ce12ea005c019012a0bb416d821b0756002c052839506a22492052c07700ca087c11085bd06c20aba03bc1f700ee057c09680a5017e0562052c3f700ba063c00c80950426029420b842902c204f2052c18f05b624fc02e809505da086c1d78797014a166c0db88ee817f01dc0af812d00ba255c1a68019012a09b410e8221017e08442f8851d093603442cf81b7028502fe25d82cf036e02fa0b0c5f5097606b40db825f0b3501de0c780650b6201dc0ac801900ca063c2d8821d044209b42d7894f0d9501de1a6807702b3086c110891480ef006404a844500ca086c10f826d02b207fc1db890f05720a4403b855e827b162409e85f482b3087411085af0936163209ec1bd0731006604a85eb088a04f42f680650b5a05642b485e9058a13242598221043e0d842f3879b0032176a0acc221043e01942d68361043614642f482b101a613b42f5834d02c21dd209ec0650b5a025421f83fb02b2088410f83610bce17a41578175047a132c26e870103e6017203bc35d066501960328095087e01dc0ac85e900ba04f424582c882b30d442f54077812a01940ac805d00ee065421f807707aa167c28081b7091d064e492891304b220ea0acc21d0442126c0328095072a10fc02e807707aa17c428084f312c207042a540ed832608242b2407787e203540ac406580ca072c29280950c06111c15b80ed00ee07f42c082c5099211dc1ae860681db087c11083ed07e603b42fd41cb80ca02c415a81f680cb025410b806500ba03440f381c1116a06542ff8325041d01960328221057e072c3ec421780ca088415f80950a3a142c22382c5099e138c29083251266143a05fc35d042d01960bc80bf00ca064e1ad835f0af1019615e819303fa025403285f50bee15c43f584c909a224ec10984d700ba22d40e886c68427087411083b5076e084a032c06503fa02540ca8424817f064c0fe80950bb617842f185df056e02fc1f98233058a0edc26884d706ba15920bcc21d044209a412184350d8502560bc80950b7505e610f822106c205e4157824e82f3088410f83610bf2180430287eb099212cc12e827d00330b0c12180290031025630086050fd6132426080950326097412d82b7043a087c11081790c120a7c2fc879907e6179423b826907661b0a0bcc6010c0a1fac26784e3012a064c0bc427d8bca1e6c2be425d8c02148c10f822100ba0974158836112b216ea12ec60100ba0b2426784e3089e086c10f84ed069a181404a836e84b708042be424f8c0a086c304800b06a22472121c21d043e099a11ec44712a501de10e8221076a01da115c35f0455) (ReplayFast.packedGroup 6 0x20b43e58115104107b631e8931056105d61ae8368824707dc0918175064a07b2110c6530e6e079c39241ed84421c8c0f68748847b1ccc1928730846725943604227844e1d2a115c0d30321089e25d872e82eb07dc09183250c8504d60ba8135064a0052035c15700d5087e10f88368443190c327421f816a218a10ec40d080e05e2108c065055507fe34f84bb0d6d01b603681fe82c7058c108421b903e219c12c8860843319d425d867c842f0a6415841a9818a099a0a6c32706d901c6038806d0352053210ac505042a19dc19286f4842b0ca41f1416182c2095206ec6f701b905861a1816084271bec37e83bd0dd5017e1aa805e82c70ca40b187448423058c352420f88a2105a0bcc20502f1083603282b0841700a443f420986a6059401480fa83ab075410a8152840f0b7c16b832e83eb09ac133805780ae1234263404385c2010a0b9c69f0d7a07cc30b40c18182197c194861c82c70c9c19186a680f70b9c03d404b82e6012a05dc087017502de0b180b6800b003400241cd870e029a0dcc38f0399034607b80d0817f02fc38581b90e7507c610381f503e207cc31741f58dda07d432542078cba1d0c0f7870284030e4424184fe81df1ba407786c880eb1aec03a869e83ff01c406541fd8c2a1ac40f9869a83f3193c0dc863483ef07e40fb41b78d221a0c0db869683f707ec0fe86ed03d61c7a0fec78f03de1b8a0fdc64b0f1e18fa0fcc31703e6079c34c41f78c420d1430941e980a604a20f2c91f097a218a0efc319017900e601c80ce83b3015412841d783ae202408888b683af047408987ee821703340eb811102161daa0ebc0cd0ede04343c140d1819a03420e9c8ad022a1ffa0e8c891100e046c48241cd83ae01c40a941cb87f21e42022c205008a00740658071035506f613a849a832306440c441b3900223dc08d888682eb05d439d41af878a0c7a0d4c203019502960d980a48017003400584148347187c30781b70c25068602a806504ad066643a869a832f20bc12c88fa81e3040c3288100814b029428281c101e1065634786a9036e1b12069c0dd01a606220c7c16512510636071832a806b00d4080417982ca033a084c0d1021101f6419883904761f3201cc07d078a00e20bac6570eba1ff43b1416980de0caa0b3c8650fae08ec42f4165878e0f0c01c4161868e033a0afc3cb019d056e1ee83e7019d050e1308876827724843e1881280bf017c1f5400f801e23e200cc13b085e006207ec0f7019a034c0d080fd007104fe02e82b082770e9c2288414827310bc21383ea824b0754098412183b204a2057c3f5015d047e1028087019502ae31e86f880d702ac035883e806b00d406540a5836619c428281b70ce900ce01980a4821f00cc20c40fd806604ea07dc033027d03d601984ee818b00cc06240e5806609c2071c03307110376019838281af00cc22440d580660c4a069c033071501be019806e81a300cc18d40cf806610f2065c033019d012e05a804a818f0b8416c832e80870b6419640238046043402140338c8a00ca061c2e1075d030619183270c3d02fe0e08632817706a40d581c302a102de1bc82f907fe0cd41cf84eb090a124406e40a78c7a054a04fc0ad07f20a9c13981de8117128405c406b912a05a443c4069818e02e2033c43508560faa005c00b01f9011e005804680cb002c05340058016001202fc00b0775016e005806880b3002c1d8405180160162022c00b01150076005801c8073002c178402786f2019a00dc0c90195005e1c28454801b030c05b811f00ca080407380e101c6039405f801702620a7c1a6800d0a6e1534297854706ba113406f804505720fcc2a180d30aa1003608f80b7002e0a7c05f80c300a202c403282ef01ce006c07080e301ca003445388ab10e2208c090802700b61194248803901be09dc45980d100bd00e600680e101ca04c41a680bf00ca163c2d0844d0272030405d400d823e02dc00b829f017e014407082dd001a01ac44780390b32092c446859504d2089a01cc0e100a2038c02280390bad01ae03280fb016e03840728131069a047c00b829f017e030c02880b105de039c00d80d701c6042c087809f01be011413b803901ea240c4638831043201ac090802704a5027e032858f0b420d7404f404581c6011205fc06500a20b74071800d017e03e40b340bf81c20394098834d031a014403285370a9a0d7410681af017d034e1da83328187039c072811f127e16cc07380e5023e24fc2d388b500a3039c072811f127e058402880bb0b6e173c0f2858b02be12ec2fe40bb81c20394098834d00ca0d74061815b0175030e032835d069a039c0718143035a06ec06940bb82861dd42e540178016047c05b82ef05ba0bac1728171002e0ab405d405180ca030c2e7835d02c2056c06080e101ca04c41a680e701c6172c22581fb0b1e021c02281ab0ba60ecc02840c380ca03542fe835d041603040b0811f01c20394098834d01ce24fc03281fb0182019428384df1276049410580d50186080407380e30b6616740e8808703560ecc1994161823e03840728131069a039c49f80650a9a14cc29b835d03ca14ac0af814301aa15220adc0e701c2038c0d681a30b1e06c40c1858481a7068c05fc1ad01ce03840c180be816f02dc0ad85ca816f059407380e5023e24fc07080b701a6)))) (q (q (ReplayFast.packedGroup 6 0x34e06981b282f3029410c4165814a23ba0afc1690dee0632089c1131036044446140c385aa030a0a9c2a102c1053e04983d30942061c041894b02a50536016805081bb06fc06e83af08120b54372815e8297090411f802d0076083207fc27b0faa01dc07f8236828b2074276414184320a1438c4137801e23fc04a8718810b0214074823505ca014207dc0fb116a184c33481750d49047614d81d88237065c48041198fa2215425d8162822f248441c82591221043e03681250db903f637784bb0dfd03ee30d866d0d4603f435f4095812a12ec07d40c182c607bc06040fb82c608f204ac10f01f60252087c329064a1d42084c4bb046503fe07f8000820f032c03680be8207080c3d381230f81012e472888711ee216c41582f7009503f61ae84a881f70c9c3a940f980760842076c675116a19f2075c18901cf02fc09840b791fe248c46d88cd016e2482071c813101609643e640ab848602ac0c740d3822e206c08c87e680bf0d4c208805e817f014c0ea40ab81ce03f2005c4510015026609b8688812b1d9c25d8744811f01b40a5408d86060052011c023039101ee3a683250e9d0136192827a8083010448d4047815a0aca022c2cf06da0d7436b83250cd1010e375871d03d61922020c9090082203a011c165004500f6082817f04cd00c64af8190804703b40e44015802a0f9400a830100620ebc1c28381037e0d4c0118239001a072410e886f0d8500c600a8023047200c2011c0150602008c1d7838507021e5c01e86c30122041404c403d802a0c0401183af037e0d4c00683010392087413486f68073104c31d4023802a008c018c14f051e070c31d8301001a104c1d1840d041609ac05e8047015e08bc0d74023802a070c11f814f06021e5c0488289025e00b40aa8301001a04b4134863b04160d4c20983a3081a02f402380af00760c7c21b81690196068444d891b01c60bdc07c401580460c6400a4023807a1f4c0188023002a04b409783530072010c0e483dd10de000c07d4039802a104401e87d30062008c096812f035a089c04a806b028a07dc01c403d851a00c401181c880731f541888237020600f2018c0310fa6008c00a812d025e06b401c81c5051d00e61358205011e0f243b284d906a603ec437849b028a010c03580948063071401c814f002a008c0488289009a04bc0168239035a01ec109806b033a0034096834d047e00c40468951008901ee11b827b0faa0cec188404d840a0034096814512ce06ac214843507860634023895f056900e61028015033e0c6413483530816104407d80d106c9008e011807b0029008e02687d3004600540d6800d025a04bc1a682b503fe0ac41138411007218f405785d7044212ec0a68738809b0054026807b92be00340978319017210440148039019208aa026c023002a071c096834d035a00c201cc20506aa0822018c26903fe0ac431e824b03f1008e0e38015025e008c15a81c312be01ec0c8402380460054006812f06aa0d4c208802d031200c4156828f0df2070c04880b900720a1c4af8191000a032411880d2806304bc011801508221f4c0968031008609ac147826504c202fa021c07d039610ec21c800f02ce0bec026804a8047041c075823902aa04b409787c50312070c05c80ab12be064422980c903721f5404b80430045041e0a780150822102c075823902aa04bc0e1828901721f140c4827301921f54011809681d708e400a82b500630054096812f06aa0d4c20584110061008e188827b0206046c3b68023090208dc23188eb021100c60aa800d005205e43e28189015e02ac3ea8237006200fc22f847b06220434075410385f60bdc49140f989f2010445f40e390321fec40387f70282205a031c63d0df203e200ac12d002a079409780e3028a01ac05e81ad11fa018c25d821f0c5903e60ee81db071a120a031c06303e1038e0e181e70311018e048835506a6018c1f3820f051610c421983f501c5018e03180ab014f06240e44063801a070c0b2814500d624fc0d5867d03f60c540e84015825a04bc1a681ad002a043c0ff81c3017a062405580f9020e0d3c08e8103020210a417080130d86029c1348063049708ec25d836d064a1cea07cc0f9034e12ec19086d50e7205d432440f98e2a194c36c80f91099018e0318736847712ec39c41f98e6e08843ad83d10ea904d609a891a821f071c00ac12f035a0054109806b0f0207fc0a781a6802b04bc0d683e707d2071405e821300d6005420b843108660fdc0874015802a01ac0d381f789620472031c75b0db21d64031875483cf02ac0f24145828a1be20a7c2470fa5051631e84fe823b040c01a81b901a101ce039814481a71bdc0694039885e10d421b803880e301c40a740ab815611f2057c10301a20fdc07b80cd0206040401a80d10022004c0574117822e047445141d78ce618340f3867483972054486823b1245044e089811d0fe107060fb8186812f207c04b883a83470b843c841498382068a05fc28304fe0ac41fa801b055501d605f8074828f18f40a4881d028d045608a81d7038202d43eb81111095051e056848d028e072a0e0c1f9038206d431c416b905e09840b5424382ca13f20fbc27300c1020647880810ffd038e071826e83a70ac40c6805c822b04543e4811d0222209a0e6c1d311e1060e0e68182822b) (q (ReplayFast.packedGroup 6 0x40038241000500060038241000e091c005800100121f741e9801a8013005c0968017000e00040048269048e002c0068289051a024c1e9802d029a016404183410092027c02580110306029200bc0090002001c1348018801300040038269048e003400582b1056a0fd400487dd002e0d54208835301a202bc1b280aa802f001c123800b000200243ee82b1056a0fd413482890262207406640098002001c15882b507ea002c1468009025a00e40f6801187a6023a004c001000e09a4098881d0002001c158800b001a0a2414683d3094200b402c805d0152005c04740018002001c123800b051a0f4c2508035022a0732000c00700160a34000812b001203cc003826900160034146809307a61284028824911de052434580990fd6132426a84b3095a138404d88b503e606dc4a5819480130f4c0b24001801203cc09580070016003414482690562051c15a8247051a024c1e984a100a200d412480c500020e4c00881490d1606dc04c815912b20f5a008c8e310aa1fb425d80108003001c146800b07a601d41448239038208dc07f814f04f61f540a4868b036e026406d830f06ba0dd40008959059e117429c80d705a50026003826900160a24146812f056a0f4c004840f01b90026052800902da0314030400b800e090400540118d421ea4353400b802a06b40038289051a091c13480f5001a002c00880230033051409840118836114c03781e50269002e00680f5000e09a411f801501220a3415882b505320044011840f005a04c40a5800b015d004607a8007056202b414c829b04d2091c00a80910022070c00c8189020e04c200cc00705620a6c14c80ad0022003400a81ad051a08e409580f302f601940178019003e1c9c11081ff016e0c9411d401f8faa025c00f803f0326086c22e8279090a2464465830d11b1006600a811a802300540d68007051a046c0fd80430c6212ec3f58097008a132412c84b30326086c0bb80ee801f0f2c07b400b903a0ac402b80f90552067c07b40098d6e1a7c30b8687084219e2003c009014e09ac003800d001e004415882b507ea006422883e107b6002c0f0810a8017081c22880cf01aa0bf4005401988a200ac20a83d900b625a4067401180120f4c05380070012003c145801900da004406383e112d205a40f240118012006400680d300661dec08080f30022016200cc2ff008d003e356869b0c2a19ac35781990fda07bc1ae813d06d207f433b834d06420062003c00907a6003c0068009014e09ac003828b094225a401a802705620ad41fa8037025e009201bc0930106128401687dd00b2031c1268790804f25a4250803504d6001c1458027025e23bc01980c707c205a40f28055123e218c4588825118a08b4460402792d20a2c1e687c50fba031c1f0816903160794038807b110a01cc01388f48067044c0e6402b8826017a007c009014e09ac003828b012612844b4808300560384097812b006e003c15882b507ea0096228841500b600ca007c009094225a401a809300fe0a2c0078321018e0f840b4841b03ca05cc07d400f801e10ec03e81670276246c05a80250c36183c30c86130c3a182c4a387af11761ec43f6844f07720d9c09981ce806f03a413284ed02ba074a015c009012625a425080a704d6001c145802d005600dc19080c707c2062c038804f0cfa19fc33281750c1900de040807d02ce10e40b78041056a00dc0d28018806f183405a80ec8057021401b80e9025a0b842768169027d001e14582ff00560c141128223008e04e403384a1000e0b5416c82350316099c03880d9050a078c33e867503ae22d2053c009011101b6036822680f71b840dd81b10e1501ce454810d0ff101b638881b50e5d015608887cf024d010e11084bb0085011e01587dd0216006e25080348013011c1f283e707ba0234004826b000603d400d80550862098c20a807280ab0f9c1ee826702b601540a9401b84ca098400d84ed00af0a74158405380a6006c1a481208013023402381c707ca07141f481ad005604c4112822301e2002416b82d9025201c4246806b0562069c10c4047808e0c1402b80910006032a02bc047060a0054147800d04d6008c098801302fa015c036807389b213b2036c057051e0c1401481f5050603dc27640138262014c0e480c300da037c02b8105126e099c24d801310d60e14059402383021e2423383070186001c1738387126e008a036c0c9021d018e0b180950211011e0468047066203d42168433082a0c640814047811a01b40158331035a0a3c135804702f608040e4849b04c201ec08d4047811a01b4135812b005606b406080a709b2011c031807309d9029e0d6808d00da00ac13580c102560cc449f841b014e0ac405b829904f50306198816b026d01ee08b8215012a03043e840478662011c13d80b6808f01ec091804703c9029e04a811880db0324053806d024a070c0734125814e0324036812502a20b9c0f48130814f029c1478189066206b40e480df020a126c0a08217123505061988095042a055c0a040a7844a088c00382d5051e24dc06f80a680df0324037407b873a1d7c03d415d88a20ad207bc40f0812006a037c06f02bd01d603a81fe811f062c047818502ba05e206bc2f305f2248a066c0930942033404181a2819b03dc06683d30942035a0a6c14d0125) (ReplayFast.packedGroup 3 0x2e4006808d0012008c0094009800202e41478009079209ac050895f1086099c08280bb05b2088c0038215022d0026051809d02e2050c17381bc80070a34001808b0001000e12080030512002400088bd0d1a005405e895f026201a405c81df017e07a4436818911160b7c0074003801200b40008289035a22f400a81c9010e047c051823f01ca04c400281e900760b5c173819b075e01ac001400984520384000828904d208e40588015017a02e44af8951023a028c01180e500120554079817b003a00bc10d80e3004200fc230846b06c601e2004c1ad0006001e0c9811b02ee086a001c5050432084c02680fc8003))) (q (ReplayFast.packedGroup 2 0x405c80bd00121a34001808d00160014114824505b200c2005c00103be00a4147800d004605f407b8131050607d2002c001000602344af80b900121a3407580010006023400480bd03be00a413581ad00160a3c0bd812b01e6001405b8231035209ea005c09500c61f42004c003039200040ef826b051e) (q (ReplayFast.packedGroup 1 0xe0008005051602e405180e50116000c04683e507ce0f740e381c5035a25440ef826b02c2210c01e8053026208a4003821300ee0862002c0030112) (ReplayFast.packedGroup 0 0x6032405c80008007000c002833100020fa40454005848e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13369 : (runProg 6 (evenMask 217) (s13369,get4 s13369 0) p13369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h46 h72 h74 h76 h84 h86 h88 h94 h102 h104 h106 h108 h112
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u88 (R u72 Z389 72) 88) 104)
  have u70 := (R u104 (R u88 (R u72 Z395 72) 88) 104)
  have u68 := (R u104 (R u88 (R u72 Z398 72) 88) 104)
  have u80 := (R u104 (R u88 (R u72 Z399 72) 88) 104)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u72 Z1211 72) 86) 88)
  have u96 := (R u88 (R u86 (R u72 Z1222 72) 86) 88)
  have u120 := (R u88 (R u86 (R u72 Z1224 72) 86) 88)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s13369 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6825 u46 46) u68 68),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u63 (R u15 Z1573 15) 63),Z3199,(R Z4716 u112 112)⟩,⟨⟨(R u15 Z531 15),Z7226,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u108 Z2219 108),Z3495,(R Z5233 u84 84)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z7695 u34 34) u94 94),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,(R u113 Z2572 113),Z3876,(R Z5582 u112 112)⟩,⟨Z1329,(R u113 Z2940 113),(R Z4368 u87 87),Z6170⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6920 u70 70),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u113 (R u65 Z1705 65) 113),(R u63 Z3233 63),(R Z5072 u84 84)⟩,⟨⟨(R u79 Z647 79),Z7264,(R u79 Z647 79),(R u79 Z647 79)⟩,Z2341,Z3613,(R (R Z5262 u84 84) u96 96)⟩,⟨⟨Z1037,(R Z7766 u34 34),Z1037,Z1037⟩,Z2647,(R Z4180 u120 120),(R (R Z5660 u96 96) u120 120)⟩,⟨Z1382,Z2992,(R Z4458 u120 120),(R Z6436 u46 46)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z7043 u34 34) u74 74),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u108 (R u104 Z1855 104) 108),(R u63 Z3267 63),(R Z5135 u120 120)⟩,⟨⟨(R u15 Z728 15),(R Z7384 u46 46),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u127 (R u79 Z2446 79) 127),Z3733,(R (R Z5308 u84 84) u112 112)⟩,⟨Z1260,(R u113 Z2732 113),(R Z4224 u84 84),(R (R Z5748 u96 96) u112 112)⟩,⟨Z1412,(R u127 Z3056 127),(R Z4516 u96 96),(R Z6690 u46 46)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z7129 u34 34) u74 74),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u104 Z2004 104),Z3355,(R Z5191 u120 120)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z7631,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R u113 Z2531 113),Z3828,(R Z5514 u106 106)⟩,⟨Z1294,(R u127 Z2846 127),(R (R Z4326 u87 87) u96 96),(R (R Z5851 u106 106) u120 120)⟩,⟨(R Z1497 u94 94),(R u108 Z3111 108),(R Z4636 u112 112),(R Z6752 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6836 u68 68) u94 94),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1619,Z3209,Z4732⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z7235,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u108 (R u76 Z2277 76) 108),Z3522,(R (R Z5243 u84 84) u112 112)⟩,⟨⟨(R Z969 u87 87),(R (R Z7737 u34 34) u46 46),(R Z969 u87 87),(R Z969 u87 87)⟩,(R u113 Z2577 113),Z3885,(R Z5600 u96 96)⟩,⟨(R (R Z1339 u74 74) u94 94),(R u113 Z2952 113),Z4404,Z6234⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6972 u34 34) u70 70),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1763 u102 102) u106 106),(R u127 Z3249 127),Z5102⟩,⟨⟨(R u79 Z658 79),Z7320,(R u79 Z658 79),(R u79 Z658 79)⟩,Z2345,Z3617,(R (R Z5267 u84 84) u96 96)⟩,⟨(R Z1075 u87 87),Z2667,(R (R Z4196 u84 84) u87 87),(R Z5703 u112 112)⟩,⟨Z1392,Z3009,(R Z4472 u96 96),(R Z6534 u34 34)⟩⟩,⟨⟨⟨Z194,(R (R Z7057 u74 74) u94 94),Z194,Z194⟩,Z1871,(R u63 Z3271 63),(R (R Z5141 u96 96) u106 106)⟩,⟨⟨(R u79 Z749 79),(R Z7444 u34 34),(R u79 Z749 79),(R u79 Z749 79)⟩,(R (R Z2477 u44 44) u46 46),Z3758,(R (R Z5420 u87 87) u96 96)⟩,⟨Z1268,(R u113 Z2744 113),(R (R Z4238 u84 84) u112 112),(R Z5752 u96 96)⟩,⟨(R (R Z1442 u84 84) u96 96),(R u127 Z3063 127),(R Z4536 u96 96),(R (R Z6715 u68 68) u70 70)⟩⟩,⟨⟨⟨(R u1 Z424 1),(R (R Z7136 u34 34) u74 74),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u104 (R u72 Z2063 72) 104),Z3378,(R (R (R Z5211 u84 84) u87 87) u96 96)⟩,⟨⟨Z864,(R Z7643 u34 34),Z864,Z864⟩,(R u113 Z2535 113),Z3832,(R Z5534 u96 96)⟩,⟨Z1298,(R Z2880 u40 40),(R (R Z4344 u87 87) u106 106),(R Z5915 u34 34)⟩,⟨Z1504,(R u108 Z3117 108),(R (R Z4660 u106 106) u112 112),(R Z6761 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6845 u34 34) u68 68),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1630 u24 24),Z3217,(R Z5061 u84 84)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z7244 u46 46) u94 94),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,Z2312,Z3553,(R (R Z5247 u84 84) u96 96)⟩,⟨⟨Z978,(R Z7745 u34 34),Z978,Z978⟩,(R u113 Z2621 113),Z4144,(R Z5610 u106 106)⟩,⟨Z1349,(R u113 Z2958 113),(R Z4428 u96 96),(R Z6254 u34 34)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6989 u70 70) u94 94),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1809,(R u127 Z3254 127),(R Z5112 u120 120)⟩,⟨⟨Z671,(R (R Z7343 u34 34) u94 94),Z671,Z671⟩,(R (R (R Z2396 u102 102) u106 106) u112 112),Z3649,(R Z5276 u84 84)⟩,⟨(R (R u86 (R Z1127 u70 70) 86) u94 94),(R (R Z2698 u84 84) u120 120),(R Z4204 u84 84),(R (R Z5714 u96 96) u120 120)⟩,⟨Z1396,(R Z3017 u106 106),Z4496,(R (R Z6555 u34 34) u46 46)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z7097 u34 34) u74 74),(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1919 u102 102),(R u127 Z3291 127),(R Z5147 u96 96)⟩,⟨⟨(R u15 Z761 15),Z7577,(R u15 Z761 15),(R u15 Z761 15)⟩,(R u49 Z2518 49),Z3762,(R Z5441 u87 87)⟩,⟨Z1286,(R u38 Z2767 38),(R Z4246 u84 84),(R (R Z5783 u112 112) u120 120)⟩,⟨Z1456,(R Z3094 u44 44),(R (R Z4544 u96 96) u120 120),(R (R Z6728 u68 68) u70 70)⟩⟩,⟨⟨⟨(R u65 Z449 65),(R Z7177 u94 94),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z2131 u106 106),Z3456,(R Z5222 u84 84)⟩,⟨⟨(R Z889 u22 22),(R Z7649 u34 34),(R Z889 u22 22),(R Z889 u22 22)⟩,(R u113 Z2540 113),Z3854,(R Z5540 u96 96)⟩,⟨Z1303,(R (R Z2884 u24 24) u40 40),(R Z4352 u87 87),(R (R Z5990 u34 34) u68 68)⟩,⟨Z1513,(R u63 Z3128 63),(R Z4680 u112 112),(R (R Z6775 u46 46) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6870 u46 46) u68 68),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u49 (R u1 Z1679 1) 49),(R Z3227 u94 94),(R Z5067 u84 84)⟩,⟨⟨(R u15 Z622 15),(R Z7251 u34 34),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2328,Z3575,(R Z5257 u84 84)⟩,⟨⟨Z985,(R Z7757 u34 34),Z985,Z985⟩,(R u113 Z2633 113),(R Z4164 u106 106),(R Z5640 u120 120)⟩,⟨Z1366,Z2981,Z4450,Z6286⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6998 u34 34) u70 70),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1818,(R u127 Z3260 127),Z5125⟩,⟨⟨(R (R (R (R Z718 u70 70) u74 74) u80 80) u94 94),(R Z7356 u34 34),(R (R (R (R Z718 u70 70) u74 74) u80 80) u94 94),(R (R (R (R Z718 u70 70) u74 74) u80 80) u94 94)⟩,(R u63 (R u15 Z2417 15) 63),Z3686,(R (R (R Z5295 u84 84) u106 106) u120 120)⟩,⟨(R Z1154 u24 24),(R u49 Z2718 49),(R (R Z4211 u84 84) u96 96),(R (R (R Z5735 u96 96) u106 106) u120 120)⟩,⟨Z1403,(R u63 Z3037 63),(R Z4504 u120 120),(R Z6566 u34 34)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R (R Z7108 u34 34) u74 74),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,(R u38 Z1934 38),Z3324,(R (R Z5187 u112 112) u120 120)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7591 u34 34),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u113 Z2527 113),Z3774,(R (R (R Z5490 u87 87) u106 106) u112 112)⟩,⟨Z1290,Z2806,(R Z4318 u87 87),(R (R Z5843 u106 106) u112 112)⟩,⟨Z1493,(R u108 Z3100 108),(R Z4576 u112 112),(R (R (R Z6744 u46 46) u68 68) u74 74)⟩⟩,⟨⟨⟨(R Z480 u12 12),(R Z7216 u94 94),(R Z480 u12 12),(R Z480 u12 12)⟩,Z2146,Z3488,(R (R Z5228 u84 84) u106 106)⟩,⟨⟨Z922,(R (R Z7688 u34 34) u94 94),Z922,Z922⟩,(R u49 Z2546 49),Z3866,Z5564⟩,⟨Z1308,(R u49 Z2921 49),(R (R Z4360 u87 87) u120 120),(R (R Z6088 u46 46) u70 70)⟩,⟨Z1553,(R u127 Z3166 127),Z4704,(R Z6806 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6826 u68 68),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u127 (R u79 Z1595 79) 127),(R Z3200 u46 46),(R Z4720 u112 112)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z7227 u94 94),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R u108 Z2223 108),Z3498,(R Z5235 u84 84)⟩,⟨⟨(R (R Z965 u84 84) u87 87),(R Z7720 u94 94),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,(R u113 Z2573 113),Z3880,(R Z5583 u112 112)⟩,⟨(R (R Z1335 u74 74) u94 94),(R u113 Z2943 113),Z4370,Z6186⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6921 u70 70) u94 94),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1759 u102 102) u106 106),(R u63 Z3234 63),(R Z5090 u87 87)⟩,⟨⟨(R u79 Z648 79),(R Z7287 u46 46),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2342,Z3614,(R (R (R Z5264 u84 84) u96 96) u112 112)⟩,⟨⟨(R Z1044 u22 22),(R Z7767 u34 34),(R Z1044 u22 22),(R Z1044 u22 22)⟩,Z2664,Z4184,(R Z5661 u96 96)⟩,⟨Z1388,Z2998,(R Z4460 u120 120),(R Z6454 u34 34)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z7044 u74 74),(R Z165 u12 12),(R Z165 u12 12)⟩,(R u104 Z1856 104),(R u63 Z3268 63),Z5136⟩,⟨⟨(R u15 Z730 15),(R Z7392 u46 46),(R u15 Z730 15),(R u15 Z730 15)⟩,(R u127 (R u79 Z2447 79) 127),Z3735,(R (R Z5310 u84 84) u120 120)⟩,⟨Z1262,(R u113 Z2738 113),(R Z4230 u84 84),(R (R Z5749 u96 96) u112 112)⟩,⟨(R u76 Z1423 76),(R u127 Z3057 127),(R Z4524 u96 96),(R Z6692 u46 46)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R (R Z7133 u34 34) u46 46) u74 74),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u104 Z2006 104),Z3357,Z5192⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z7633 u34 34) u94 94),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u113 Z2532 113),Z3829,(R Z5528 u112 112)⟩,⟨Z1295,(R u127 Z2849 127),(R (R Z4328 u87 87) u96 96),(R Z5852 u106 106)⟩,⟨Z1499,Z3112,(R Z4640 u120 120),(R (R Z6753 u68 68) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6840 u34 34) u68 68),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1622,Z3211,(R (R Z5058 u84 84) u87 87)⟩,⟨⟨(R u79 Z550 79),Z7237,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u108 (R u76 Z2278 76) 108),Z3525,(R (R Z5244 u84 84) u120 120)⟩,⟨⟨Z972,(R Z7739 u34 34),Z972,Z972⟩,Z2594,(R Z4124 u84 84),(R (R Z5601 u96 96) u106 106)⟩,⟨(R (R Z1340 u74 74) u94 94),(R u113 Z2953 113),(R Z4410 u120 120),Z6242⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6978 u46 46) u70 70),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1770,(R u127 Z3250 127),Z5103⟩,⟨⟨(R u79 Z659 79),(R Z7321 u94 94),(R u79 Z659 79),(R u79 Z659 79)⟩,Z2347,Z3618,(R (R Z5270 u84 84) u106 106)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z2671,(R Z4198 u84 84),(R Z5706 u120 120)⟩,⟨Z1393,(R Z3012 u106 106),Z4474,(R Z6538 u34 34)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z7058 u34 34) u74 74),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u38 Z1873 38),(R u63 Z3272 63),(R (R Z5144 u96 96) u112 112)⟩,⟨⟨(R u79 Z750 79),(R Z7447 u34 34),(R u79 Z750 79),(R u79 Z750 79)⟩,(R (R Z2478 u40 40) u46 46),Z3759,(R Z5429 u87 87)⟩,⟨Z1282,(R u113 Z2745 113),(R (R Z4240 u84 84) u112 112),(R (R Z5770 u106 106) u112 112)⟩,⟨Z1447,Z3068,(R (R Z4538 u96 96) u112 112),(R (R Z6719 u68 68) u70 70)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z7144 u74 74),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120),Z3417,(R (R Z5212 u84 84) u87 87)⟩,⟨⟨(R Z885 u22 22),(R Z7644 u34 34),(R Z885 u22 22),(R Z885 u22 22)⟩,(R u113 Z2536 113),Z3842,(R (R Z5535 u96 96) u106 106)⟩,⟨Z1299,(R Z2881 u24 24),(R Z4346 u87 87),(R Z5962 u68 68)⟩,⟨Z1506,Z3119,(R (R Z4664 u106 106) u120 120),(R Z6763 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6846 u34 34) u68 68),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1631 u24 24),Z3220,(R (R Z5062 u84 84) u96 96)⟩,⟨⟨(R (R u76 (R (R Z612 u68 68) u74 74) 76) u80 80),(R Z7245 u94 94),(R (R u76 (R (R Z612 u68 68) u74 74) 76) u80 80),(R (R u76 (R (R Z612 u68 68) u74 74) 76) u80 80)⟩,(R Z2318 u46 46),Z3557,(R (R Z5254 u84 84) u112 112)⟩,⟨⟨Z979,(R Z7747 u34 34),Z979,Z979⟩,(R u113 Z2622 113),(R Z4146 u96 96),Z5630⟩,⟨Z1350,Z2965,Z4432,Z6270⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6992 u34 34) u70 70),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1813,(R u127 Z3256 127),Z5115⟩,⟨⟨Z685,(R Z7347 u94 94),Z685,Z685⟩,(R (R Z2397 u106 106) u112 112),Z3680,(R (R Z5288 u84 84) u112 112)⟩,⟨Z1141,(R (R Z2699 u84 84) u120 120),(R Z4206 u84 84),(R Z5715 u96 96)⟩,⟨Z1398,Z3018,(R Z4498 u112 112),(R (R Z6556 u34 34) u46 46)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7098 u74 74),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1920 u102 102),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R Z5174 u106 106) u112 112)⟩,⟨⟨(R u15 Z762 15),(R Z7585 u94 94),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u49 Z2524 49),Z3763,(R (R Z5443 u87 87) u96 96)⟩,⟨Z1287,(R u86 Z2788 86),(R Z4248 u84 84),(R Z5784 u112 112)⟩,⟨Z1470,(R Z3095 u44 44),(R Z4546 u96 96),(R (R Z6731 u68 68) u74 74)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z7184 u46 46),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z2133 u106 106),Z3460,(R Z5223 u84 84)⟩,⟨⟨(R u86 Z907 86),(R Z7650 u34 34),(R u86 Z907 86),(R u86 Z907 86)⟩,(R u49 Z2542 49),Z3860,(R Z5547 u112 112)⟩,⟨Z1305,(R (R Z2885 u24 24) u40 40),(R (R Z4354 u87 87) u112 112),(R (R Z6016 u46 46) u68 68)⟩,⟨Z1516,(R u63 Z3140 63),Z4692,(R Z6776 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6878 u46 46) u68 68),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u113 (R u65 Z1695 65) 113),(R Z3228 u94 94),(R (R Z5069 u84 84) u112 112)⟩,⟨⟨(R u15 Z634 15),(R (R Z7253 u34 34) u46 46),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2330,Z3578,(R (R Z5258 u84 84) u96 96)⟩,⟨⟨Z986,(R (R Z7763 u34 34) u46 46),Z986,Z986⟩,(R u113 Z2635 113),(R Z4174 u112 112),(R Z5648 u112 112)⟩,⟨Z1369,Z2984,Z4452,Z6290⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R (R Z7000 u34 34) u70 70),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,Z1828,(R u127 Z3261 127),Z5126⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u94 94),(R (R Z7358 u34 34) u46 46),(R (R (R Z721 u70 70) u80 80) u94 94),(R (R (R Z721 u70 70) u80 80) u94 94)⟩,(R u63 (R u15 Z2420 15) 63),Z3688,(R (R Z5296 u84 84) u106 106)⟩,⟨Z1256,(R u49 Z2719 49),(R (R Z4212 u84 84) u96 96),(R (R Z5736 u96 96) u106 106)⟩,⟨Z1405,(R u127 Z3045 127),Z4508,(R Z6588 u46 46)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u22 22),(R (R Z7114 u46 46) u74 74),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,Z1977,Z3325,(R Z5188 u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7594 u34 34),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u113 Z2528 113),Z3799,(R (R Z5504 u87 87) u112 112)⟩,⟨Z1291,(R u63 Z2814 63),(R Z4320 u87 87),(R (R (R Z5847 u106 106) u112 112) u120 120)⟩,⟨(R Z1494 u94 94),(R u108 Z3105 108),(R Z4624 u106 106),(R (R Z6747 u68 68) u74 74)⟩⟩,⟨⟨⟨(R Z483 u12 12),(R Z7217 u34 34),(R Z483 u12 12),(R Z483 u12 12)⟩,(R Z2212 u44 44),Z3489,(R Z5229 u84 84)⟩,⟨⟨Z923,(R (R Z7689 u34 34) u94 94),Z923,Z923⟩,(R u49 Z2550 49),Z3868,(R (R Z5568 u106 106) u112 112)⟩,⟨Z1316,(R u49 Z2927 49),(R Z4362 u87 87),(R Z6106 u74 74)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3177,Z4708,(R (R Z6814 u46 46) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z6829 u34 34) u68 68) u94 94),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u127 (R u79 Z1598 79) 127),(R Z3201 u46 46),(R Z4724 u120 120)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z7228 u34 34),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u108 Z2224 108),Z3517,(R (R Z5236 u84 84) u96 96)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z7727 u46 46) u94 94),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,(R u113 Z2575 113),Z3881,(R Z5584 u120 120)⟩,⟨(R Z1336 u94 94),(R u113 Z2946 113),(R Z4378 u96 96),(R Z6194 u34 34)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6928 u46 46) u70 70),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1760 u102 102) u106 106),(R u63 Z3247 63),(R (R Z5091 u87 87) u96 96)⟩,⟨⟨(R u79 Z656 79),Z7291,(R u79 Z656 79),(R u79 Z656 79)⟩,Z2343,Z3615,(R (R (R Z5265 u84 84) u96 96) u120 120)⟩,⟨⟨(R Z1048 u22 22),(R Z7768 u34 34),(R Z1048 u22 22),(R Z1048 u22 22)⟩,Z2665,Z4188,(R (R Z5689 u106 106) u112 112)⟩,⟨Z1389,Z3002,Z4468,(R (R Z6494 u34 34) u94 94)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z7050 u74 74),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,(R u108 Z1858 108),(R u63 Z3269 63),Z5137⟩,⟨⟨(R u15 Z741 15),(R Z7393 u46 46),(R u15 Z741 15),(R u15 Z741 15)⟩,(R (R (R Z2475 u40 40) u44 44) u46 46),Z3738,(R Z5312 u84 84)⟩,⟨Z1265,(R u113 Z2739 113),(R Z4232 u84 84),(R (R Z5750 u96 96) u120 120)⟩,⟨(R u76 Z1430 76),(R u127 Z3061 127),(R (R Z4528 u96 96) u106 106),(R (R (R Z6713 u68 68) u70 70) u74 74)⟩⟩,⟨⟨⟨(R u1 Z420 1),(R (R Z7134 u34 34) u74 74),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u104 Z2009 104),Z3372,(R (R Z5208 u84 84) u87 87)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z7639 u46 46) u94 94),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u113 Z2533 113),Z3830,(R Z5529 u120 120)⟩,⟨Z1296,(R (R Z2855 u87 87) u120 120),(R Z4340 u87 87),(R Z5858 u112 112)⟩,⟨Z1501,(R u108 Z3113 108),Z4644,(R (R Z6754 u34 34) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6842 u34 34) u68 68),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1628 u24 24),Z3214,(R Z5059 u84 84)⟩,⟨⟨(R u79 Z555 79),(R (R Z7238 u34 34) u94 94),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u108 (R u76 Z2288 76) 108),Z3536,(R Z5245 u84 84)⟩,⟨⟨Z973,(R Z7740 u34 34),Z973,Z973⟩,(R u49 Z2597 49),(R Z4130 u87 87),(R (R Z5604 u96 96) u112 112)⟩,⟨Z1341,(R u113 Z2955 113),Z4424,Z6246⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u74 74),(R Z6979 u70 70),(R (R (R Z87 u68 68) u70 70) u74 74),(R (R (R Z87 u68 68) u70 70) u74 74)⟩,Z1788,(R u127 Z3252 127),(R Z5104 u96 96)⟩,⟨⟨(R u79 Z660 79),(R Z7333 u34 34),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2384,Z3619,(R (R Z5273 u84 84) u112 112)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z2695 u84 84) u120 120),(R Z4200 u84 84),Z5707⟩,⟨Z1394,(R Z3014 u106 106),(R Z4488 u106 106),(R Z6546 u34 34)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z7064 u46 46) u74 74),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1912,(R u63 Z3273 63),(R (R Z5145 u96 96) u120 120)⟩,⟨⟨(R u79 Z752 79),(R Z7450 u34 34),(R u79 Z752 79),(R u79 Z752 79)⟩,(R (R Z2479 u40 40) u44 44),Z3760,(R Z5431 u87 87)⟩,⟨Z1283,Z2753,(R (R Z4242 u84 84) u120 120),(R (R Z5771 u106 106) u120 120)⟩,⟨Z1452,Z3071,(R (R Z4540 u96 96) u112 112),(R (R (R Z6721 u34 34) u68 68) u70 70)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z7171 u74 74),(R u65 Z446 65),(R u65 Z446 65)⟩,Z2084,Z3418,(R (R (R Z5218 u84 84) u87 87) u112 112)⟩,⟨⟨(R Z887 u22 22),(R Z7646 u34 34),(R Z887 u22 22),(R Z887 u22 22)⟩,(R u113 Z2537 113),Z3847,(R (R Z5538 u96 96) u112 112)⟩,⟨Z1301,(R (R Z2882 u24 24) u40 40),(R Z4348 u87 87),(R Z5966 u68 68)⟩,⟨Z1510,Z3124,(R Z4672 u106 106),(R Z6767 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6847 u34 34) u68 68),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u49 (R u1 Z1675 1) 49),(R Z3225 u94 94),(R Z5063 u84 84)⟩,⟨⟨Z618,(R Z7247 u94 94),Z618,Z618⟩,(R Z2319 u46 46),Z3559,(R (R Z5255 u84 84) u120 120)⟩,⟨⟨Z980,(R (R Z7755 u34 34) u46 46),Z980,Z980⟩,(R u113 Z2624 113),(R Z4148 u96 96),(R (R Z5634 u106 106) u112 112)⟩,⟨Z1356,Z2977,Z4438,(R Z6280 u46 46)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6995 u34 34) u70 70),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1815,(R u127 Z3257 127),(R Z5116 u96 96)⟩,⟨⟨Z688,(R (R Z7349 u46 46) u94 94),Z688,Z688⟩,(R (R (R Z2400 u102 102) u106 106) u112 112),Z3682,(R Z5290 u84 84)⟩,⟨Z1142,(R u49 Z2707 49),(R Z4208 u84 84),(R Z5730 u96 96)⟩,⟨Z1399,(R u63 Z3024 63),(R Z4500 u112 112),(R Z6558 u34 34)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7104 u74 74),(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1922 u102 102),Z3317,(R (R Z5175 u106 106) u120 120)⟩,⟨⟨(R u15 Z768 15),(R Z7587 u94 94),(R u15 Z768 15),(R u15 Z768 15)⟩,(R u113 Z2525 113),Z3764,(R (R (R Z5457 u87 87) u96 96) u106 106)⟩,⟨Z1288,(R u86 Z2797 86),(R Z4252 u84 84),(R (R Z5819 u106 106) u112 112)⟩,⟨Z1490,(R Z3096 u44 44),(R Z4552 u96 96),(R (R Z6735 u68 68) u74 74)⟩⟩,⟨⟨⟨(R u65 Z452 65),Z7185,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z2134 u106 106),Z3465,(R (R Z5224 u84 84) u96 96)⟩,⟨⟨(R Z914 u84 84),(R Z7651 u34 34),(R Z914 u84 84),(R Z914 u84 84)⟩,(R u49 Z2543 49),Z3861,(R Z5548 u120 120)⟩,⟨Z1306,Z2912,(R (R Z4356 u87 87) u112 112),(R Z6038 u70 70)⟩,⟨Z1519,(R u127 Z3153 127),(R Z4696 u112 112),(R (R Z6783 u34 34) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z6884 u70 70) u74 74),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u113 (R u65 Z1701 65) 113),(R Z3229 u94 94),(R (R Z5070 u84 84) u120 120)⟩,⟨⟨(R u79 Z645 79),(R Z7254 u34 34),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2331,Z3589,(R (R Z5260 u84 84) u96 96)⟩,⟨⟨Z990,(R (R Z7764 u34 34) u46 46),Z990,Z990⟩,(R u113 Z2636 113),(R Z4176 u112 112),(R (R Z5656 u96 96) u106 106)⟩,⟨Z1371,Z2989,(R Z4454 u112 112),(R Z6310 u34 34)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z7040 u74 74),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,(R u104 Z1845 104),(R u127 Z3263 127),(R Z5127 u96 96)⟩,⟨⟨(R (R (R (R Z723 u70 70) u74 74) u80 80) u94 94),(R Z7361 u34 34),(R (R (R (R Z723 u70 70) u74 74) u80 80) u94 94),(R (R (R (R Z723 u70 70) u74 74) u80 80) u94 94)⟩,(R u63 (R u15 Z2421 15) 63),Z3718,(R (R Z5297 u84 84) u106 106)⟩,⟨Z1257,(R u113 Z2727 113),(R Z4214 u84 84),(R (R Z5740 u96 96) u120 120)⟩,⟨Z1407,(R u127 Z3049 127),Z4512,(R Z6616 u46 46)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z7127 u74 74) u94 94),(R u15 Z320 15),(R u15 Z320 15)⟩,(R Z2001 u40 40),Z3351,(R Z5189 u112 112)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z7596 u34 34),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u113 Z2529 113),Z3823,Z5509⟩,⟨Z1292,(R u63 Z2815 63),(R Z4322 u87 87),(R (R Z5848 u106 106) u112 112)⟩,⟨(R Z1495 u94 94),(R u108 Z3107 108),Z4628,(R Z6748 u68 68)⟩⟩,⟨⟨⟨Z484,Z7218,Z484,Z484⟩,(R Z2214 u44 44),Z3491,(R (R Z5231 u84 84) u112 112)⟩,⟨⟨Z934,(R (R (R Z7693 u34 34) u46 46) u94 94),Z934,Z934⟩,(R u113 Z2568 113),Z3874,(R (R Z5569 u106 106) u120 120)⟩,⟨Z1318,(R u49 Z2930 49),(R Z4364 u87 87),(R (R Z6130 u34 34) u74 74)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3190,(R (R Z4710 u112 112) u120 120),(R Z6817 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z6835 u46 46) u68 68) u94 94),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1618,Z3208,(R Z4728 u120 120)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z7234 u46 46),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z2241,Z3521,(R (R Z5240 u84 84) u106 106)⟩,⟨⟨(R Z967 u84 84),(R Z7733 u34 34),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u113 Z2576 113),Z3882,(R Z5587 u96 96)⟩,⟨(R (R Z1337 u74 74) u94 94),(R u113 Z2947 113),(R Z4380 u96 96),(R Z6220 u46 46)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6929 u70 70),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1762 u106 106),(R u127 Z3248 127),(R (R Z5095 u87 87) u106 106)⟩,⟨⟨(R u79 Z657 79),(R Z7296 u94 94),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2344,Z3616,(R (R Z5266 u84 84) u96 96)⟩,⟨(R u86 Z1057 86),Z2666,(R (R Z4194 u84 84) u87 87),(R Z5691 u106 106)⟩,⟨Z1390,Z3004,(R Z4470 u96 96),(R (R Z6518 u46 46) u94 94)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R Z7052 u74 74),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,(R u108 (R u104 Z1861 104) 108),(R u63 Z3270 63),(R Z5140 u96 96)⟩,⟨⟨(R u79 Z747 79),(R Z7441 u94 94),(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R (R Z2476 u40 40) u44 44) u46 46),Z3756,(R Z5419 u87 87)⟩,⟨Z1267,(R u113 Z2743 113),(R Z4234 u84 84),(R (R Z5751 u96 96) u120 120)⟩,⟨(R u76 Z1436 76),(R u127 Z3062 127),(R Z4532 u96 96),(R (R Z6714 u68 68) u70 70)⟩⟩,⟨⟨⟨(R u1 Z423 1),(R (R Z7135 u34 34) u74 74),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z2029 u71 71),Z3375,(R (R Z5210 u84 84) u87 87)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z7642 u94 94),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u113 Z2534 113),Z3831,(R Z5532 u96 96)⟩,⟨Z1297,Z2860,(R (R Z4342 u87 87) u106 106),(R (R Z5869 u112 112) u120 120)⟩,⟨Z1503,(R u108 Z3116 108),(R Z4656 u106 106),(R (R Z6760 u46 46) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z6844 u34 34) u46 46) u68 68),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1629,Z3215,(R Z5060 u84 84)⟩,⟨⟨(R u79 Z557 79),(R Z7240 u94 94),(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R u108 (R Z2289 u106 106) 108) u112 112),Z3542,(R Z5246 u84 84)⟩,⟨⟨Z974,(R (R Z7744 u34 34) u46 46),Z974,Z974⟩,(R u49 Z2598 49),(R Z4132 u87 87),(R Z5606 u96 96)⟩,⟨Z1343,(R u113 Z2956 113),(R Z4426 u96 96),(R Z6250 u94 94)⟩⟩,⟨⟨⟨Z88,(R (R (R Z6982 u34 34) u70 70) u94 94),Z88,Z88⟩,Z1808,(R u127 Z3253 127),(R Z5111 u112 112)⟩,⟨⟨Z669,Z7340,Z669,Z669⟩,(R (R (R Z2395 u102 102) u106 106) u112 112),Z3620,(R (R Z5274 u84 84) u120 120)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R (R Z2696 u84 84) u120 120),(R Z4202 u84 84),(R (R Z5710 u96 96) u106 106)⟩,⟨Z1395,(R Z3015 u106 106),Z4492,(R (R Z6553 u34 34) u46 46)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z7096 u74 74) u94 94),(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z1918 u102 102),(R u63 Z3274 63),(R Z5146 u96 96)⟩,⟨⟨(R (R u79 (R Z757 u71 71) 79) u80 80),(R Z7567 u94 94),(R (R u79 (R Z757 u71 71) 79) u80 80),(R (R u79 (R Z757 u71 71) 79) u80 80)⟩,(R u49 Z2511 49),Z3761,(R (R Z5432 u87 87) u96 96)⟩,⟨Z1285,(R u38 Z2756 38),(R (R Z4244 u84 84) u120 120),(R Z5772 u106 106)⟩,⟨Z1455,Z3093,(R (R Z4542 u96 96) u120 120),(R (R (R Z6727 u46 46) u68 68) u70 70)⟩⟩,⟨⟨⟨(R u65 Z447 65),Z7176,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z2130 u106 106),Z3452,(R (R Z5220 u84 84) u87 87)⟩,⟨⟨Z888,(R (R Z7648 u34 34) u46 46),Z888,Z888⟩,(R u113 Z2538 113),Z3848,(R (R Z5539 u96 96) u120 120)⟩,⟨Z1302,(R (R Z2883 u24 24) u40 40),(R Z4350 u87 87),(R Z5982 u68 68)⟩,⟨Z1512,(R u63 Z3127 63),Z4676,(R (R Z6768 u68 68) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6859 u46 46) u68 68),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u49 (R u1 Z1678 1) 49),(R Z3226 u94 94),(R (R Z5066 u84 84) u106 106)⟩,⟨⟨(R u15 Z621 15),(R Z7248 u34 34),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2326,Z3560,(R Z5256 u84 84)⟩,⟨⟨Z984,(R Z7756 u34 34),Z984,Z984⟩,(R u113 Z2632 113),Z4150,(R Z5636 u106 106)⟩,⟨Z1364,Z2978,Z4440,Z6282⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z6997 u34 34) u46 46) u70 70),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1817,(R u127 Z3259 127),(R Z5120 u106 106)⟩,⟨⟨(R Z694 u46 46),(R Z7350 u94 94),(R Z694 u46 46),(R Z694 u46 46)⟩,(R u63 (R u15 Z2411 15) 63),Z3684,(R (R (R Z5294 u84 84) u106 106) u112 112)⟩,⟨(R Z1153 u24 24),(R u49 Z2713 49),(R (R Z4210 u84 84) u96 96),(R (R (R Z5734 u96 96) u106 106) u112 112)⟩,⟨Z1401,(R u63 Z3025 63),(R Z4502 u120 120),(R Z6562 u34 34)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7106 u74 74),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1923,Z3319,(R Z5176 u106 106)⟩,⟨⟨Z811,(R Z7588 u34 34),Z811,Z811⟩,(R u113 Z2526 113),Z3765,(R (R Z5462 u87 87) u96 96)⟩,⟨Z1289,(R (R Z2800 u102 102) u120 120),(R Z4314 u87 87),(R Z5833 u112 112)⟩,⟨Z1492,(R Z3097 u44 44),(R Z4574 u112 112),(R (R (R Z6738 u34 34) u68 68) u74 74)⟩⟩,⟨⟨⟨Z478,Z7215,Z478,Z478⟩,Z2135,Z3467,(R Z5225 u84 84)⟩,⟨⟨Z917,(R Z7682 u46 46),Z917,Z917⟩,(R u49 Z2545 49),Z3864,Z5549⟩,⟨Z1307,(R u49 Z2920 49),(R (R Z4358 u87 87) u120 120),(R (R Z6062 u34 34) u70 70)⟩,⟨(R Z1522 u22 22),(R u127 Z3154 127),(R Z4700 u120 120),(R (R Z6789 u46 46) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z6891 u34 34) u70 70) u74 74),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u113 (R u65 Z1704 65) 113),(R u63 Z3232 63),(R Z5071 u84 84)⟩,⟨⟨(R u79 Z646 79),(R Z7256 u34 34),(R u79 Z646 79),(R u79 Z646 79)⟩,Z2339,Z3602,(R (R (R Z5261 u84 84) u96 96) u106 106)⟩,⟨⟨Z1023,(R (R Z7765 u34 34) u46 46),Z1023,Z1023⟩,Z2645,(R Z4178 u120 120),(R (R Z5659 u96 96) u112 112)⟩,⟨Z1376,Z2990,(R Z4456 u112 112),(R Z6410 u34 34)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z7042 u74 74) u94 94),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,(R u108 (R u104 Z1849 104) 108),(R u63 Z3265 63),(R Z5134 u112 112)⟩,⟨⟨(R u15 Z727 15),(R Z7366 u46 46),(R u15 Z727 15),(R u15 Z727 15)⟩,(R u127 (R u79 Z2443 79) 127),Z3722,(R (R (R Z5307 u84 84) u112 112) u120 120)⟩,⟨Z1259,(R u113 Z2731 113),(R Z4216 u84 84),(R (R (R Z5747 u96 96) u112 112) u120 120)⟩,⟨Z1409,(R u127 Z3051 127),(R Z4514 u96 96),(R Z6660 u46 46)⟩⟩,⟨⟨⟨Z406,(R (R Z7128 u34 34) u74 74),Z406,Z406⟩,(R Z2002 u40 40),Z3352,(R Z5190 u120 120)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z7604,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u113 Z2530 113),Z3826,(R Z5510 u96 96)⟩,⟨Z1293,(R u63 Z2826 63),(R Z4324 u87 87),(R (R Z5850 u106 106) u120 120)⟩,⟨(R Z1496 u94 94),(R u108 Z3109 108),Z4632,(R Z6751 u68 68)⟩⟩,⟨⟨⟨Z512,Z7224,Z512,Z512⟩,(R u108 Z2217 108),Z3493,(R (R Z5232 u84 84) u120 120)⟩,⟨⟨Z940,(R (R Z7694 u34 34) u94 94),Z940,Z940⟩,(R u113 Z2570 113),Z3875,(R (R Z5581 u112 112) u120 120)⟩,⟨Z1323,(R u49 Z2932 49),(R Z4366 u87 87),(R (R Z6156 u46 46) u74 74)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3195,(R (R Z4712 u112 112) u120 120),(R (R Z6819 u34 34) u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13369 ok13369)
