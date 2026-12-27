import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s30436 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 9002902902068126203924) (lf 57349)) (node (lf 352291) (lf 119857706909772) (lf 8560226107782356140102) (lf 352291)) (node (lf 581701) (lf 9298140890235679752232) (lf 581701) (lf 581701)) (node (lf 942183) (lf 882810541734133802) (lf 942183) (lf 942183))) (node (node (lf 11476770955) (lf 3522871) (lf 990906273405468708) (lf 11476770955)) (node (lf 12617859212) (lf 954842291477512208) (lf 12617859212) (lf 12617859212)) (node (lf 8781650092566125265038) (lf 9298113878533520130106) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943787) (lf 891820484734795844) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013723795) (lf 3260771) (lf 936846584397054000) (lf 12013723795)) (node (lf 134153036513428) (lf 1080969471201902616) (lf 134153036513428) (lf 134153036513428)) (node (lf 7852499029) (lf 9298167939321234718810) (lf 7852499029) (lf 7852499029)) (node (lf 9224480056519836713138) (lf 1098992671106433104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85837127663780156267462668) (lf 116561319460888) (lf 8560235103986494619698) (lf 85837127663780156267462668)) (node (lf 12685107357) (lf 8265069172313467502620) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029609626) (lf 945860935041040404) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732019261) (lf 7674755338759085572108) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1204363) (lf 3178773) (lf 909818389160312868) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 1080981571400237142) (lf 1044946171472969802) (lf 88859811120685952419553314)) (node (lf 99740291233316286277107722) (lf 7896071250339426730030) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1990819) (lf 111057050353712) (lf 1990819) (lf 1990819))) (node (node (lf 9731940491) (lf 3547567) (lf 801732000385220646) (lf 9731940491)) (node (lf 855780147877691534) (lf 8855401004873196158992) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62128917192781) (lf 9298113881832055013440) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449731119) (lf 107764958199876) (lf 7449731119) (lf 7449731119))) (node (node (lf 14295408787) (lf 3309941) (lf 945863679390810160) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 1008923970718318616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206549) (lf 860288693293219852) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443547861) (lf 1098999268176199772) (lf 16443547861) (lf 16443547861))) (node (node (lf 121508719730829) (lf 1008895937198424092) (lf 7453376419664914595896) (lf 121508719730829)) (node (lf 516155) (lf 7084333443002902364200) (lf 516155) (lf 516155)) (node (lf 68725987057741) (lf 105015306240036) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609606975676) (lf 81367081975828) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 10000375941) (lf 3473695) (lf 891810587452260388) (lf 10000375941)) (node (lf 31338833174565) (lf 954842291477086224) (lf 1099005860212736104) (lf 31338833174565)) (node (lf 42336231399437) (lf 9298113871936450363438) (lf 42336231399437) (lf 42336231399437)) (node (lf 134155989721284) (lf 882810542271004722) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 13892722831) (lf 3342667) (lf 8560199068592405823526) (lf 13892722831)) (node (lf 11216124835161333678120) (lf 783718697226534936) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1728595) (lf 1135023662652096588) (lf 1728595) (lf 1728595)) (node (lf 62129722499121) (lf 1044943978019749958) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 963870385950048390) (lf 3506559) (lf 990907372917112880) (lf 963870385950048390)) (node (lf 106115288719529) (lf 8043537106642709839900) (lf 106115288719529) (lf 106115288719529)) (node (lf 1108007568553951382) (lf 1004423672578670604) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781975) (lf 76969035464716) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319063) (lf 981880387217866798) (lf 7674755365147364638780) (lf 1319063)) (node (lf 1153027620231151800) (lf 7084387486198430908456) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139103322218709) (lf 120952655151140) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105591) (lf 9002776801278559600660) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11342585989) (lf 3260715) (lf 891820483057057828) (lf 11342585989)) (node (lf 10994520702000933650442) (lf 6862972500923845558288) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535523139655) (lf 1135007169977614390) (lf 44535523139655) (lf 44535523139655)) (node (lf 9076870068535266164902) (lf 891813887665029176) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10805715085) (lf 3473755) (lf 6936804527508742930474) (lf 10805715085)) (node (lf 133603213598867) (lf 963865983540641816) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206034056162730178) (lf 8855446074954330406990) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1990771) (lf 1044946171204460618) (lf 1990771) (lf 1990771))) (node (node (lf 14698111115) (lf 963877532305375248) (lf 882803390747803698) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 7822257242551085383708) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 67626206978123) (lf 1004400583371014164) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 7305712370893166362636) (lf 2056315) (lf 2056315))) (node (node (lf 6509830173) (lf 105564055633984) (lf 909834884116725828) (lf 6509830173)) (node (lf 125358554259650) (lf 1008898681950797864) (lf 125358554259650) (lf 125358554259650)) (node (lf 1827035) (lf 1004410480183771174) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 9002839851673342902292) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 155655) (lf 3293443) (lf 7748569341049868779540) (lf 155655)) (node (lf 1466531) (lf 963883583041880142) (lf 990900776921169990) (lf 1466531)) (node (lf 860231) (lf 819750794793762862) (lf 860231) (lf 860231)) (node (lf 1925349) (lf 990896932791222314) (lf 1925349) (lf 1925349))) (node (node (lf 11476885643) (lf 3391803) (lf 1044956066809085988) (lf 11476885643)) (node (lf 26941189349415) (lf 1080943082922934288) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750412365) (lf 927847081589702720) (lf 53331750412365) (lf 53331750412365)) (node (lf 1126030764498567338) (lf 1004413780731969604) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 14161436819) (lf 3178861) (lf 891813885987192880) (lf 14161436819)) (node (lf 31339772796951) (lf 117653516156952) (lf 31339772796951) (lf 31339772796951)) (node (lf 7852433429) (lf 105014501302310) (lf 7852433429) (lf 7852433429)) (node (lf 1675407238955417684) (lf 1044950575089516626) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 121506572230805) (lf 123156241842200) (lf 1044932977333436466) (lf 121506572230805)) (node (lf 1581245) (lf 8265096193911231774748) (lf 1581245) (lf 1581245)) (node (lf 53332555817037) (lf 990873288258060308) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329366077) (lf 9002920912068589207564) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1597587) (lf 3375385) (lf 1098969576328445988) (lf 1597587)) (node (lf 96218610196615) (lf 1080983768276009050) (lf 945870278205522000) (lf 96218610196615)) (node (lf 129206509461643) (lf 927837185985052718) (lf 129206509461643) (lf 129206509461643)) (node (lf 7852597349) (lf 114355585286192) (lf 7852597349) (lf 7852597349))) (node (node (lf 10537246853) (lf 3293509) (lf 7674674288259443916838) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 8855446040869469945872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223377) (lf 8855446067257749012544) (lf 6510223377) (lf 6510223377)) (node (lf 16175194287) (lf 1098986069003329604) (lf 16175194287) (lf 16175194287))) (node (node (lf 954848892909928580) (lf 3187075) (lf 1098986069003108400) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 1080983764853276696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364884) (lf 882782499154460684) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549845) (lf 127550597431391) (lf 16980549845) (lf 16980549845))) (node (node (lf 8117414157133615939724) (lf 1008898686447255592) (lf 909828287046959160) (lf 8117414157133615939724)) (node (lf 1564859) (lf 7895990182247599030312) (lf 1564859) (lf 1564859)) (node (lf 51132995575837) (lf 107764957872164) (lf 51132995575837) (lf 51132995575837)) (node (lf 1153060609204125884) (lf 936830091722522644) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 2617434119) (lf 3195173) (lf 1044932977064558628) (lf 2617434119)) (node (lf 31339370061861) (lf 1080943082922508304) (lf 31339370061861) (lf 31339370061861)) (node (lf 51132727140421) (lf 9298167915131978907694) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927719) (lf 909832140035276850) (lf 7449927719) (lf 7449927719))) (node (node (lf 13892706439) (lf 3457359) (lf 8560226090190170095654) (lf 13892706439)) (node (lf 32439284424723) (lf 927833887449874456) (lf 32439284424723) (lf 32439284424723)) (node (lf 102157552558725185994768402) (lf 1135024762163740748) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111225344864161882050265136) (lf 108858899685446) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3959660571) (lf 734172510832263184) (lf 1098999263142838320) (lf 3959660571)) (node (lf 1581241) (lf 6715398554930970476572) (lf 1581241) (lf 1581241)) (node (lf 712789) (lf 76973062479884) (lf 712789) (lf 712789)) (node (lf 16577896633) (lf 936825693676011532) (lf 16577896633) (lf 16577896633))) (node (node (lf 1269911) (lf 1080959575597277230) (lf 8560226102284798001212) (lf 1269911)) (node (lf 565315) (lf 9297996775047603634216) (lf 565315) (lf 565315)) (node (lf 1135030266232520916) (lf 12818677796) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056439) (lf 936830091722620948) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11275387012) (lf 3506479) (lf 1044942872669356068) (lf 11275387012)) (node (lf 90068884532267569981440010) (lf 7895990169053459496976) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100949364644900102929432590) (lf 8265123229802647207990) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175145191) (lf 990896933730746424) (lf 16175145191) (lf 16175145191))) (node (node (lf 936836693155233932) (lf 3244381) (lf 7748515309948968140842) (lf 936836693155233932)) (node (lf 16443187379) (lf 100060658843672) (lf 16443187379) (lf 16443187379)) (node (lf 8929206034056095482002) (lf 8855401042256591503444) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896947) (lf 1098989372571549770) (lf 7986896947) (lf 7986896947))) (node (node (lf 15944730714125) (lf 1080971122617221136) (lf 8117459203021131530290) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 7822284264148849655836) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357895706) (lf 882810540257738772) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 7674674273965792755724) (lf 16980599027) (lf 16980599027))) (node (node (lf 4362346513) (lf 954870336271843392) (lf 8560226106682844512324) (lf 4362346513)) (node (lf 1630279) (lf 8265069178910537269288) (lf 1630279) (lf 1630279)) (node (lf 106390194929471084095471648) (lf 1004413778718703654) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657838145) (lf 7674692292762348781588) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 9002947938064399990804) (lf 1138821)) (node (lf 10773348921001831055364) (lf 1135020366734786638) (lf 8117504252211544850506) (lf 10773348921001831055364)) (node (lf 860241) (lf 7084387489496965791790) (lf 860241) (lf 860241)) (node (lf 1925351) (lf 105015306240048) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3277117) (lf 134148204101668) (lf 1155085)) (node (lf 61026184060967) (lf 8265069165716397735952) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583965263) (lf 1008911876090331200) (lf 7583965263) (lf 7583965263)) (node (lf 13429788193594314408012) (lf 945863680263340100) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 15944596496389) (lf 3408241) (lf 891816085010481200) (lf 15944596496389)) (node (lf 93694038668630720082395158) (lf 138546787221528) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330785989) (lf 860268902083624972) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980549875) (lf 122609640243282) (lf 16980549875) (lf 16980549875))) (node (node (lf 88521223348365) (lf 138551552344088) (lf 846777892263657528) (lf 88521223348365)) (node (lf 16980123837) (lf 8855401011470265925660) (lf 16980123837) (lf 16980123837)) (node (lf 68725718605909) (lf 105013293449236) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419772) (lf 9002947933666353479692) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2483134469) (lf 3375389) (lf 97859890708516) (lf 2483134469)) (node (lf 127005875364007) (lf 702640708586242064) (lf 9003002014245277368400) (lf 127005875364007)) (node (lf 1053962173196812426) (lf 1008901980485681198) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315693637) (lf 120952655151152) (lf 7315693637) (lf 7315693637))) (node (node (lf 1140973575) (lf 3227975) (lf 7674728331454972461094) (lf 1140973575)) (node (lf 35737416622097) (lf 837755296490422296) (lf 35737416622097) (lf 35737416622097)) (node (lf 123709085573265) (lf 963883575726948428) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040911023) (lf 1004413780866187334) (lf 16040911023) (lf 16040911023))) (node (node (lf 3691192343) (lf 3416479) (lf 108858899480624) (lf 3691192343)) (node (lf 31339772715033) (lf 1135039055815114776) (lf 31339772715033) (lf 31339772715033)) (node (lf 1761367) (lf 909832137485139980) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 134148204101727) (lf 7986798647) (lf 7986798647))) (node (node (lf 270351) (lf 864786790262095907) (lf 9002947957855609290808) (lf 270351)) (node (lf 35738222010417) (lf 7084369471799921393704) (lf 35738222010417) (lf 35738222010417)) (node (lf 105180088500219139439820828) (lf 108858027065380) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1007735) (lf 7231871355800711905300) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1368199) (lf 3326245) (lf 891813885987192868) (lf 1368199)) (node (lf 10920940896786848227366) (lf 7084252365015470014480) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 51132727140365) (lf 864791189114060854) (lf 51132727140365) (lf 51132727140365)) (node (lf 16577798375) (lf 1004423675128807474) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035389081661512728588) (lf 3195219) (lf 1044926380263669798) (lf 10035389081661512728588)) (node (lf 11289920815357025861650) (lf 1008898681950502936) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 120410953392339) (lf 1080987063388209228) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192074449) (lf 936859779543466058) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 85232590957988797898440714) (lf 819744752043212816) (lf 7305739413381651562546) (lf 85232590957988797898440714)) (node (lf 32439015923739) (lf 7822203199355556839452) (lf 32439015923739) (lf 32439015923739)) (node (lf 712729) (lf 105013292859412) (lf 712729) (lf 712729)) (node (lf 16443580601) (lf 8560036924712169029644) (lf 16443580601) (lf 16443580601))) (node (node (lf 1237135) (lf 963877534855512118) (lf 7453376426261984362564) (lf 1237135)) (node (lf 1614019) (lf 7896071247040891846696) (lf 1614019) (lf 1614019)) (node (lf 1135028616763703452) (lf 134155384815652) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2023663) (lf 7231925398996240449556) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1006739467) (lf 3309873) (lf 1044943972181000228) (lf 1006739467)) (node (lf 15772115115) (lf 9297942718657935556624) (lf 15772115115) (lf 15772115115)) (node (lf 131405666967751) (lf 8265006138411358617658) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175145129) (lf 882810542942093372) (lf 16175145129) (lf 16175145129))) (node (node (lf 3422724115) (lf 3318163) (lf 909820590465564714) (lf 3422724115)) (node (lf 12685090965) (lf 102259682131992) (lf 12685090965) (lf 12685090965)) (node (lf 7852433491) (lf 9298167936022699835476) (lf 7852433491) (lf 7852433491)) (node (lf 16846332147) (lf 990906280049344592) (lf 16846332147) (lf 16846332147))) (node (node (lf 33537050976269) (lf 95668450738200) (lf 7748542335944778924082) (lf 33537050976269)) (node (lf 68723570860061) (lf 927827290380402716) (lf 68723570860061) (lf 68723570860061)) (node (lf 138003542139083) (lf 891794096455729172) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315739) (lf 7674728317161321299980) (lf 16846315739) (lf 16846315739))) (node (node (lf 12953329821) (lf 1008911880586788928) (lf 9002956971651933814852) (lf 12953329821)) (node (lf 127008023109831) (lf 8265096200508301541416) (lf 127008023109831) (lf 127008023109831)) (node (lf 1013431976714698912) (lf 990883183862710310) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17249050817) (lf 7674728321559367811092) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1138823) (lf 3375377) (lf 9003056024455457079316) (lf 1138823)) (node (lf 30239724199943) (lf 981902379597906006) (lf 8560235117180634153034) (lf 30239724199943)) (node (lf 58829979639883) (lf 8855274920576303972398) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990891) (lf 122608700391472) (lf 1990891) (lf 1990891))) (node (node (lf 9887797105876965343236) (lf 3440961) (lf 1044926379994775590) (lf 9887797105876965343236)) (node (lf 91277957943850287122169870) (lf 8855391997673941401616) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434513) (lf 8855365002464456196160) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211047) (lf 1004423676336767044) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182981044251920580612) (lf 3539313) (lf 103361341259824) (lf 10182981044251920580612)) (node (lf 101717107957927) (lf 1008922871206674456) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 860278797688422412) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662549) (lf 1044956066809110620) (lf 16443662549) (lf 16443662549))) (node (node (lf 121506840682637) (lf 927831143905607708) (lf 7748515317645549535288) (lf 121506840682637)) (node (lf 16980091037) (lf 8855446047466539712540) (lf 16980091037) (lf 16980091037)) (node (lf 68725718605853) (lf 105014500835364) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792886373586534460) (lf 1044912086612508684) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4630814725) (lf 3522845) (lf 127550328537124) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 837748699420622864) (lf 1044950569519480914) (lf 8486322021408760414342)) (node (lf 59928820162635) (lf 7896161322331974303790) (lf 59928820162635) (lf 59928820162635)) (node (lf 6778560549) (lf 7248535600) (lf 6778560549) (lf 6778560549))) (node (node (lf 5301985295) (lf 3162443) (lf 9002893904764476096550) (lf 5301985295)) (node (lf 62126769446953) (lf 963856087935844376) (lf 62126769446953) (lf 62126769446953)) (node (lf 123159329751184) (lf 963886874261880908) (lf 123159329751184) (lf 123159329751184)) (node (lf 62129856946225) (lf 945864779774967878) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14429642899) (lf 3359103) (lf 990906273405468720) (lf 14429642899)) (node (lf 1405158271937216536) (lf 7084306414808068325404) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 118211661586583) (lf 945860934504169484) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023639) (lf 7674512144379207122956) (lf 2023639) (lf 2023639))) (node (node (lf 188431) (lf 95668450983982) (lf 7674728343549600366652) (lf 188431)) (node (lf 96718788228421268288241696) (lf 8043600163634562908200) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 123709890977949) (lf 114355585286180) (lf 123709890977949) (lf 123709890977949)) (node (lf 974943) (lf 6936741465019331723284) (lf 974943) (lf 974943)))) (node (node (node (lf 11208417415) (lf 3424553) (lf 1044936275599491108) (lf 11208417415)) (node (lf 15637881001) (lf 8043537100045640073232) (lf 15637881001) (lf 15637881001)) (node (lf 59928551661581) (lf 954863182198439990) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911015) (lf 1098983324385181746) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090458612408332) (lf 3342675) (lf 7231925411090868355114) (lf 10035389090458612408332)) (node (lf 12550824083) (lf 837765192095219736) (lf 12550824083) (lf 12550824083)) (node (lf 133605361377491) (lf 8043744299713359953998) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507124957392) (lf 990902981514461258) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14698127515) (lf 89619861962768) (lf 7674728338052042227762) (lf 14698127515)) (node (lf 103916399648939) (lf 819740899189112860) (lf 103916399648939) (lf 103916399648939)) (node (lf 794649) (lf 860280997248581652) (lf 794649) (lf 794649)) (node (lf 140753999134904) (lf 936825693676109836) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 8191210140627507527822) (lf 927843788759089210) (lf 9002902928456405270596) (lf 8191210140627507527822)) (node (lf 1613893) (lf 9298023796645367906344) (lf 1613893) (lf 1613893)) (node (lf 778331) (lf 860288695038050342) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 7748434233061047418900) (lf 1958079) (lf 1958079)))) (node (node (node (lf 5033517067) (lf 3277107) (lf 990902974870536228) (lf 5033517067)) (node (lf 12684976269) (lf 7896071233846752313360) (lf 12684976269) (lf 12684976269)) (node (lf 131405532684431) (lf 1080966172667117626) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315742795) (lf 1044940129527726140) (lf 7315742795) (lf 7315742795))) (node (node (lf 10134659219) (lf 3490145) (lf 9002947950159027896362) (lf 10134659219)) (node (lf 103366442500244) (lf 105558217064472) (lf 103366442500244) (lf 103366442500244)) (node (lf 64327135158341) (lf 9298140915524447191126) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 1044949469739343952) (lf 16577880243) (lf 16577880243))) (node (node (lf 85835946946058649289785356) (lf 10939367448) (lf 8117504239017405317170) (lf 85835946946058649289785356)) (node (lf 1423205656064114716) (lf 1008892084881031196) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 138003407855771) (lf 1004413777510744084) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846119099) (lf 9002893890470824935436) (lf 16846119099) (lf 16846119099))) (node (node (lf 15101075617) (lf 116553870311459) (lf 9003056050843736145988) (lf 15101075617)) (node (lf 1035941177349128326) (lf 8265105207707556298792) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 843877) (lf 91266713640998) (lf 843877) (lf 843877)) (node (lf 17248952545) (lf 882786898073387028) (lf 17248952545) (lf 17248952545)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 8560199058696801173524) (lf 90117)) (node (lf 417827) (lf 123156241842252) (lf 936857581392625734) (lf 417827)) (node (lf 7047012421) (lf 8855446054063609479208) (lf 7047012421) (lf 7047012421)) (node (lf 942187) (lf 882798991828877354) (lf 942187) (lf 942187))) (node (node (lf 13624254603) (lf 3211577) (lf 1044949469739221028) (lf 13624254603)) (node (lf 12617859212) (lf 963849490866470928) (lf 12617859212) (lf 12617859212)) (node (lf 8781650092016033906830) (lf 8855446063959214129210) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250187) (lf 1004411581708681284) (lf 16846250187) (lf 16846250187))) (node (node (lf 14161207443) (lf 3342691) (lf 1044932977064558640) (lf 14161207443)) (node (lf 134153036562580) (lf 1135012667535654936) (lf 134153036562580) (lf 134153036562580)) (node (lf 6241820693) (lf 9298240000213807661152) (lf 6241820693) (lf 6241820693)) (node (lf 2007157) (lf 1098992666073096272) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663781805736230924) (lf 117658683621400) (lf 9002956961756329164850) (lf 85837127663781805736230924)) (node (lf 16980091067) (lf 8855364982673246896156) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956382669815962) (lf 945837291984273428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889558125) (lf 8117477196528920117260) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1335435) (lf 3277077) (lf 936839987327189028) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1135024766928781398) (lf 9003056054142271029322) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 8265006131814288850990) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8929278100447367282850) (lf 122609103093808) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10537246859) (lf 3178821) (lf 9002812839971183280166) (lf 10537246859)) (node (lf 1071961176664260774) (lf 9298122862643030704144) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395921) (lf 8265105220901695832128) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194347) (lf 107759388057668) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537312389) (lf 3342709) (lf 990899676335603760) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 1080981565829988376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 828739303625916428) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007269) (lf 1098999263142862940) (lf 2007269) (lf 2007269))) (node (node (lf 6936696433977169445004) (lf 1080953531236483100) (lf 7674737348549831868472) (lf 6936696433977169445004)) (node (lf 516151) (lf 783718699239850024) (lf 516151) (lf 516151)) (node (lf 53332555702301) (lf 105015708942372) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445872513900345000124) (lf 801722100888141844) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13221601413) (lf 3490079) (lf 909824986230177828) (lf 13221601413)) (node (lf 57727112241189) (lf 963849490866044944) (lf 57727112241189) (lf 57727112241189)) (node (lf 59929625469003) (lf 8265105211006091182126) (lf 59929625469003) (lf 59929625469003)) (node (lf 1892455) (lf 882803389875388466) (lf 1892455) (lf 1892455))) (node (node (lf 11745222795) (lf 3490125) (lf 909818391442309158) (lf 11745222795)) (node (lf 11216124826914795094032) (lf 837761893560287256) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 63228026216531) (lf 981902372551442508) (lf 63228026216531) (lf 63228026216531)) (node (lf 62129454063665) (lf 1044943972181205062) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825410069) (lf 3539327) (lf 1044950569250865200) (lf 3825410069)) (node (lf 12953526455) (lf 8264898035527627112476) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553853078) (lf 1044940126306500620) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781943) (lf 828739301008506892) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319055) (lf 1008901984982138926) (lf 8117477222917199183932) (lf 1319055)) (node (lf 9445602264933595545760) (lf 837761894768394280) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123709890928797) (lf 122610311200804) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105583) (lf 846758097833033748) (lf 2105583) (lf 2105583)))) (node (node (node (lf 92368641507460) (lf 3309867) (lf 909834881834975268) (lf 92368641507460)) (node (lf 10994736881380318601250) (lf 7084333429808762830864) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 100949364644900102929465414) (lf 8265096208204882935862) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1908841) (lf 909832140437930040) (lf 1908841) (lf 1908841))) (node (node (lf 14026940557) (lf 3490139) (lf 7674692304856976687146) (lf 14026940557)) (node (lf 8929061901273685835922) (lf 1008901980485435416) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8043744303020015894674) (lf 9298239990318203011150) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986913395) (lf 111063493083210) (lf 7986913395) (lf 7986913395))) (node (node (lf 14698373275) (lf 981874338628845584) (lf 9002893911361545863218) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 8264979100320919928860) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398212635) (lf 860288693830090772) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615707) (lf 9002812825677532119052) (lf 8389615707) (lf 8389615707))) (node (node (lf 2214797329) (lf 105558217089088) (lf 9002920942854914785348) (lf 2214797329)) (node (lf 116561454579844) (lf 1080956277062467624) (lf 116561454579844) (lf 116561454579844)) (node (lf 1827031) (lf 891817740720455718) (lf 1827031) (lf 1827031)) (node (lf 8658067521) (lf 7231970434992514236436) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 8117504222524730900500) (lf 155659)) (node (lf 1315073083908046852) (lf 981897979403911246) (lf 1044943972449714246) (lf 1315073083908046852)) (node (lf 663621) (lf 7822239238048180518958) (lf 663621) (lf 663621)) (node (lf 1990885) (lf 990885382885965866) (lf 1990885) (lf 1990885))) (node (node (lf 13624369291) (lf 3440955) (lf 120953527566372) (lf 13624369291)) (node (lf 26941189349391) (lf 1134986279256686608) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434573) (lf 954868679756578880) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930637) (lf 936856487451033668) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7748434236364146507923) (lf 3244397) (lf 909828284765110320) (lf 7748434236364146507923)) (node (lf 65424767508531) (lf 119852807847960) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327672045637) (lf 105014769737770) (lf 64327672045637) (lf 64327672045637)) (node (lf 1675403390463279188) (lf 1044950569250971730) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 103914386186381) (lf 123158389325848) (lf 9003056040948131495986) (lf 103914386186381)) (node (lf 12953559197) (lf 9298113862040845713436) (lf 12953559197) (lf 12953559197)) (node (lf 68725987057755) (lf 1004423673115541524) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 8117504218126684389388) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 7158066364012550996100) (lf 3424537) (lf 93461709930532) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 1080987066810892384) (lf 9002956978249003581520) (lf 127005338443943)) (node (lf 1053962173398212802) (lf 954858784151928878) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7047258181) (lf 115461539381296) (lf 7047258181) (lf 7047258181))) (node (node (lf 702640716170477700) (lf 3342661) (lf 8560118003799113007142) (lf 702640716170477700)) (node (lf 35737416622121) (lf 9298239956233342550032) (lf 35737416622121) (lf 35737416622121)) (node (lf 7583965201) (lf 9298167925027583557696) (lf 7583965201) (lf 7583965201)) (node (lf 16040943823) (lf 1099000917779185732) (lf 16040943823) (lf 16040943823))) (node (node (lf 1237015) (lf 3219847) (lf 909835981346619440) (lf 1237015)) (node (lf 1515577) (lf 1135026961187029016) (lf 1515577) (lf 1515577)) (node (lf 1098995421161226388) (lf 1004410478438940684) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443547861) (lf 1099005865245966440) (lf 16443547861) (lf 16443547861))) (node (node (lf 8117414155484147122316) (lf 1080956280485314600) (lf 8117504242315940200504) (lf 8117414155484147122316)) (node (lf 1564855) (lf 8264925063722461151272) (lf 1564855) (lf 1564855)) (node (lf 68725718556701) (lf 107758515421220) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056891) (lf 1044916484390027284) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4765048839) (lf 3227941) (lf 1098976173398310948) (lf 4765048839)) (node (lf 57727649128485) (lf 1134986279256260624) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162629) (lf 9298239972726016966702) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798631) (lf 936853737799548978) (lf 7986798631) (lf 7986798631))) (node (node (lf 13892968591) (lf 3490127) (lf 936839989206581286) (lf 13892968591)) (node (lf 63225878470707) (lf 954855485616750616) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438002440724053245970) (lf 1008926169741606988) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 111225898279995991998988336) (lf 122608834936902) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 6107144219) (lf 756694357259911184) (lf 127550597431344) (lf 6107144219)) (node (lf 1515689) (lf 6862972507520915324956) (lf 1515689) (lf 1515689)) (node (lf 5839167513) (lf 122604942622732) (lf 5839167513) (lf 5839167513)) (node (lf 16577798329) (lf 1044912086343516172) (lf 16577798329) (lf 16577798329))) (node (node (lf 1269903) (lf 1080971124630487086) (lf 936852083834486844) (lf 1269903)) (node (lf 581699) (lf 864783492532666408) (lf 581699) (lf 581699)) (node (lf 1008927827197329564) (lf 7248535588) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056431) (lf 990873288056373268) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11275468934) (lf 3178801) (lf 107759387836452) (lf 11275468934)) (node (lf 12550791339) (lf 8043564121643404345360) (lf 12550791339) (lf 12550791339)) (node (lf 114912858300615) (lf 8855446061760190873654) (lf 114912858300615) (lf 114912858300615)) (node (lf 15638257833) (lf 1044940129259290680) (lf 15638257833) (lf 15638257833))) (node (node (lf 1204243) (lf 3277149) (lf 9002893906963499352106) (lf 1204243)) (node (lf 12685041813) (lf 954863182198259736) (lf 12685041813) (lf 12685041813)) (node (lf 1744981) (lf 9298122900026426048596) (lf 1744981) (lf 1744981)) (node (lf 8255332403) (lf 1098989367538212938) (lf 8255332403) (lf 8255332403))) (node (node (lf 33537051025429) (lf 1134996725959720976) (lf 891810590002561074) (lf 33537051025429)) (node (lf 1548349) (lf 8265006121918684200988) (lf 1548349) (lf 1548349)) (node (lf 121510733439179) (lf 882786897200971796) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 8560117989505461846028) (lf 16980599019) (lf 16980599019))) (node (node (lf 6509830161) (lf 963875884313002048) (lf 936856481880997956) (lf 6509830161)) (node (lf 5839118407) (lf 8855364989270316662824) (lf 5839118407) (lf 5839118407)) (node (lf 141302345474257) (lf 936853736994242598) (lf 141302345474257) (lf 141302345474257)) (node (lf 2105597) (lf 8560136008302017871892) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 8117513229723985657876) (lf 1204357)) (node (lf 1315106069256880132) (lf 963886881576763476) (lf 8560226109981379395658) (lf 1315106069256880132)) (node (lf 1663051) (lf 837765193303277614) (lf 1663051) (lf 1663051)) (node (lf 1990887) (lf 105015708942384) (lf 1990887) (lf 1990887))) (node (node (lf 15944059559947) (lf 3350935) (lf 7674611237864660615206) (lf 15944059559947)) (node (lf 25841409253391) (lf 7896161305839299887120) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465169) (lf 1080969471202000960) (lf 5436465169) (lf 5436465169)) (node (lf 13429788191944845590604) (lf 1004418178778546244) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 46731190542357) (lf 3457393) (lf 936852081955274800) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 963883575726948376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206611) (lf 666609717040283660) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443662549) (lf 1098993770618060882) (lf 16443662549) (lf 16443662549))) (node (node (lf 103914654638229) (lf 783715955829489692) (lf 7305793459875714990136) (lf 103914654638229)) (node (lf 139101174472861) (lf 9298122869240100470812) (lf 139101174472861) (lf 139101174472861)) (node (lf 51133398294557) (lf 81371108990996) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658288700) (lf 8560235083095773691916) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630618117) (lf 3391773) (lf 101158828245028) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 756683904919994384) (lf 1044949470007853136) (lf 6715398561535624495238)) (node (lf 8634058124478159274122) (lf 1080959575597350958) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315693605) (lf 122610311200816) (lf 7315693605) (lf 7315693605))) (node (node (lf 3154255887) (lf 3260743) (lf 8117450189224807006246) (lf 3154255887)) (node (lf 62126769446959) (lf 864776894657298456) (lf 62126769446959) (lf 62126769446959)) (node (lf 132505178595473) (lf 981897974504865868) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040714415) (lf 936857586962661446) (lf 16040714415) (lf 16040714415))) (node (node (lf 5838675991) (lf 3473789) (lf 936859778536783920) (lf 5838675991)) (node (lf 35737953443865) (lf 6420223628153316507676) (lf 35737953443865) (lf 35737953443865)) (node (lf 5839151175) (lf 909804096918732812) (lf 5839151175) (lf 5839151175)) (node (lf 7986667575) (lf 666609713080860684) (lf 7986667575) (lf 7986667575))) (node (node (lf 778273) (lf 864786796906020910) (lf 8117513249515194957880) (lf 778273)) (node (lf 70922862534705) (lf 819747496258879528) (lf 70922862534705) (lf 70922862534705)) (node (lf 105181121531399715726983196) (lf 111063492804644) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1007727) (lf 7674593213570546450452) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1630343) (lf 3162407) (lf 909828284765110308) (lf 1630343)) (node (lf 12416524455) (lf 702640711807500304) (lf 12416524455) (lf 12416524455)) (node (lf 59928820162573) (lf 7822284278442500816950) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257863) (lf 1044940128856637490) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389090457605750796) (lf 3227987) (lf 9003056034351061729318) (lf 10035389090457605750796)) (node (lf 12550856883) (lf 1080956277062172696) (lf 12550856883) (lf 12550856883)) (node (lf 133605092925651) (lf 1135030259721961548) (lf 133605092925651) (lf 133605092925651)) (node (lf 141303419314385) (lf 1004417079669555274) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10537361555) (lf 837759150552727568) (lf 7674692309255023198258) (lf 10537361555)) (node (lf 67623924949035) (lf 8264925057125391384604) (lf 67623924949035) (lf 67623924949035)) (node (lf 794709) (lf 81370236092436) (lf 794709) (lf 794709)) (node (lf 17248886969) (lf 828739301008605196) (lf 17248886969) (lf 17248886969))) (node (node (lf 1564823) (lf 1008906383028650038) (lf 7674737355146901635140) (lf 1564823)) (node (lf 1630403) (lf 8043645199630836695080) (lf 1630403) (lf 1630403)) (node (lf 1135030266232471708) (lf 860280998456541222) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2023647) (lf 7305712375291212873748) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2885787659) (lf 3162419) (lf 108858899480612) (lf 2885787659)) (node (lf 15771984011) (lf 7084387473004291375120) (lf 15771984011) (lf 15771984011)) (node (lf 131405532717255) (lf 8855301948771138011194) (lf 131405532717255) (lf 131405532717255)) (node (lf 1080992019110461608) (lf 882808887433527356) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5570207763) (lf 3375457) (lf 8117504234619358806058) (lf 5570207763)) (node (lf 16443220153) (lf 954865381221548056) (lf 16443220153) (lf 16443220153)) (node (lf 5704933397) (lf 9298239993616737894484) (lf 5704933397) (lf 5704933397)) (node (lf 16443662547) (lf 990906273606893648) (lf 16443662547) (lf 16443662547))) (node (node (lf 51129237020685) (lf 107214061027352) (lf 8117477217419641045042) (lf 51129237020685)) (node (lf 68723839311901) (lf 954848888547278876) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733373595) (lf 1004411578487455764) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315707) (lf 8117450174931155845132) (lf 16846315707) (lf 16846315707))) (node (node (lf 15100813469) (lf 1008913531800387648) (lf 8560280149878373056580) (lf 15100813469)) (node (lf 118211393151111) (lf 8855392010868080934952) (lf 118211393151111) (lf 118211393151111)) (node (lf 1153045214564941984) (lf 1004423674323501094) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105585) (lf 7748515297854340235284) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 1098959680724369428) (lf 1204359)) (node (lf 56628540203047) (lf 1008923975214694486) (lf 945866979670638666) (lf 56628540203047)) (node (lf 99740291233317385855918146) (lf 9297996778346138517550) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1925315) (lf 108864469516336) (lf 1925315) (lf 1925315))) (node (node (lf 9887797112474236461066) (lf 3473729) (lf 7231925408891845099558) (lf 9887797112474236461066)) (node (lf 91277957943850287122137102) (lf 9298113855443775946768) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510223437) (lf 7896161332227578953792) (lf 6510223437) (lf 6510223437)) (node (lf 7584211023) (lf 1044942878508122180) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182981046450943836164) (lf 3178869) (lf 891820483057057840) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 1080980466318344216) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319253) (lf 860280996711710732) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980549861) (lf 120959097733212) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914386137229) (lf 927848736091652124) (lf 8117450199120411656248) (lf 103914386137229)) (node (lf 16980091037) (lf 9298167905236374257692) (lf 16980091037) (lf 16980091037)) (node (lf 53332555767885) (lf 105014769303588) (lf 53332555767885) (lf 53332555767885)) (node (lf 141304224719069) (lf 9003056020057410568204) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1155205) (lf 3359007) (lf 7248150564) (lf 1155205)) (node (lf 8486322024707295297670) (lf 864770297587499024) (lf 1098993765584830546) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 8043735274921919152174) (lf 44535388921869) (lf 44535388921869)) (node (lf 16443580645) (lf 14966161456) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731956875) (lf 3244363) (lf 7453376409769309945894) (lf 9731956875)) (node (lf 62125695639569) (lf 1008892084880637976) (lf 62125695639569) (lf 62125695639569)) (node (lf 131955422773392) (lf 981901273039798348) (lf 131955422773392) (lf 131955422773392)) (node (lf 62129856913457) (lf 1004418178912763974) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12282159239) (lf 3383707) (lf 1044949469739221040) (lf 12282159239)) (node (lf 12953526455) (lf 756690504405811228) (lf 12953526455) (lf 12953526455)) (node (lf 135804116066455) (lf 945832893937762316) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023607) (lf 8559955859918876213260) (lf 2023607) (lf 2023607))) (node (node (lf 778255) (lf 927837191689322542) (lf 8117450201319434911804) (lf 778255)) (node (lf 96718788228421268288176160) (lf 8264961092519480180776) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 139103053766869) (lf 115461539381284) (lf 139103053766869) (lf 139103053766869)) (node (lf 909407) (lf 7231889370199221420052) (lf 909407) (lf 909407)))) (node (node (node (lf 13355901063) (lf 3162411) (lf 101162317971492) (lf 13355901063)) (node (lf 127555698237606) (lf 8264898028930557345808) (lf 127555698237606) (lf 127555698237606)) (node (lf 59929625468941) (lf 981884780365316150) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577781959) (lf 846777891391242296) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956877) (lf 3293529) (lf 7674647268860702900266) (lf 9731956877)) (node (lf 16308986035) (lf 864786790262095896) (lf 16308986035) (lf 16308986035)) (node (lf 120410953375891) (lf 8265105228598277226574) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663541456) (lf 990902975072010314) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12550627475) (lf 927831143100301328) (lf 7748515314347014651954) (lf 12550627475)) (node (lf 103916399583387) (lf 7822239228152575868956) (lf 103916399583387) (lf 103916399583387)) (node (lf 1549291054145634328) (lf 105013292957716) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 135256306679992) (lf 990868890009862156) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 2214830105) (lf 963877535123947578) (lf 7674755369545411149892) (lf 2214830105)) (node (lf 5704884293) (lf 927833887450169384) (lf 5704884293) (lf 5704884293)) (node (lf 778327) (lf 860290894061338662) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 8560090972305744085012) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 80396297311661228071944203) (lf 3326259) (lf 1044946171204288548) (lf 80396297311661228071944203)) (node (lf 12617859212) (lf 8265006115321614434320) (lf 12617859212) (lf 12617859212)) (node (lf 8781650092566125297862) (lf 1135009369000869946) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315742763) (lf 105015977803836) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403094675) (lf 3514795) (lf 8560235099588448108586) (lf 10403094675)) (node (lf 134153036562610) (lf 954868679756480536) (lf 134153036562610) (lf 134153036562610)) (node (lf 46734814781461) (lf 8855446079352376918102) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315731) (lf 114362027966544) (lf 16846315731) (lf 16846315731))) (node (node (lf 85837127537679366701088780) (lf 5100822552) (lf 8560226096787239862322) (lf 85837127537679366701088780)) (node (lf 12953559227) (lf 1080949679992700956) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956933029675210) (lf 936853735786283028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 7453376395475658784780) (lf 2072701) (lf 2072701))) (node (node (lf 1335331) (lf 116559171977292) (lf 1098986069003436100) (lf 1335331)) (node (lf 1035945575395639430) (lf 9298122875837170237480) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 876645) (lf 1098983323579875366) (lf 876645) (lf 876645)) (node (lf 17248952513) (lf 9002893894868871446548) (lf 17248952513) (lf 17248952513)))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 909808495837659156) (lf 155653)) (node (lf 1368227) (lf 131952334995532) (lf 8560235114981610897478) (lf 1368227)) (node (lf 663623) (lf 9298167911833444024360) (lf 663623) (lf 663623)) (node (lf 106994141370981130044981282) (lf 1004411579963850794) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3277113) (lf 114356457701412) (lf 11476787339)) (node (lf 1540236) (lf 981863889644388368) (lf 1540236) (lf 1540236)) (node (lf 1712209) (lf 9298167921729048674362) (lf 1712209) (lf 1712209)) (node (lf 16846250155) (lf 909834889686761540) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013756563) (lf 3211625) (lf 1098976173398310960) (lf 12013756563)) (node (lf 1499191) (lf 113254932774936) (lf 1499191) (lf 1499191)) (node (lf 7852433477) (lf 105012756471820) (lf 7852433477) (lf 7852433477)) (node (lf 13724936101522781798484) (lf 990907373118521426) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 86322065875085) (lf 117660831105048) (lf 8560280139982768406578) (lf 86322065875085)) (node (lf 12685107357) (lf 7896161312436369653788) (lf 12685107357) (lf 12685107357)) (node (lf 1810525) (lf 1004418175557320724) (lf 1810525) (lf 1810525)) (node (lf 70926889492541) (lf 8560199054298754662412) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1597579) (lf 3293461) (lf 1044926379994693668) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 1008926174237950042) (lf 1098989367538319434) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 8855301942174068244526) (lf 129207314800843) (lf 129207314800843)) (node (lf 1876069) (lf 114354578513968) (lf 1876069) (lf 1876069))) (node (node (lf 9731940485) (lf 3227973) (lf 7231952430489609371686) (lf 9731940485)) (node (lf 1071961176664260750) (lf 8265123208911926280208) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843418129) (lf 8855401031261475225664) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194343) (lf 122608700719172) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295474325) (lf 3252619) (lf 1044942872669356080) (lf 14295474325)) (node (lf 9076653869361651925142) (lf 1135024762163740696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364932) (lf 860290892316508172) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007253) (lf 1099000919389798492) (lf 2007253) (lf 2007253))) (node (node (lf 8117288054694580748428) (lf 783718705078321192) (lf 8560181064089500958776) (lf 8117288054694580748428)) (node (lf 516143) (lf 7600842277067709333544) (lf 516143) (lf 516143)) (node (lf 68725987057693) (lf 105015977410596) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606779068) (lf 846758097832935444) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 13221666949) (lf 3522847) (lf 936846584397053988) (lf 13221666949)) (node (lf 31339370061863) (lf 981863889643962384) (lf 31339370061863) (lf 31339370061863)) (node (lf 51132458688525) (lf 8855401021365870575662) (lf 51132458688525) (lf 51132458688525)) (node (lf 7047274567) (lf 1004410480989077554) (lf 7047274567) (lf 7047274567))) (node (node (lf 13892706443) (lf 3359055) (lf 7748569350945473429542) (lf 13892706443)) (node (lf 11216124835161333628944) (lf 864783491727163416) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 50033618214931) (lf 1008923970718318668) (lf 50033618214931) (lf 50033618214931)) (node (lf 111225898279995991999184976) (lf 1044957722384859206) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10330428900450345598996) (lf 95668450910254) (lf 1098993765584617520) (lf 10330428900450345598996)) (node (lf 12416639145) (lf 8855193845887406506012) (lf 12416639145) (lf 12416639145)) (node (lf 9076798001593970114710) (lf 1044912086343999500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 882782497342259212) (lf 16577650871) (lf 16577650871))) (node (node (lf 1564833) (lf 1080959575597105187) (lf 8560199080687033729084) (lf 1564833)) (node (lf 1153027620231151776) (lf 7822257249148155150376) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 139103322218653) (lf 127556167467044) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105567) (lf 882786895388868628) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9664774276) (lf 3326251) (lf 936856480001851428) (lf 9664774276)) (node (lf 10994736874783047434250) (lf 783705505100316688) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100948774286038799349235726) (lf 9298113876334496874550) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584161833) (lf 936853738202202168) (lf 7584161833) (lf 7584161833))) (node (node (lf 114909770817677) (lf 3539291) (lf 7453367404769078444074) (lf 114909770817677)) (node (lf 12685090995) (lf 1080959575597105176) (lf 12685090995) (lf 12685090995)) (node (lf 8929188018558074372242) (lf 8043744303011894837332) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679251) (lf 111057922941002) (lf 7852679251) (lf 7852679251))) (node (node (lf 8043618171440365453450) (lf 1008895936393117712) (lf 7453376416366379712562) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 8855274910680699322396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104575551798932480008470554) (lf 860290892853379092) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615675) (lf 7231952416195958210572) (lf 8389615675) (lf 8389615675))) (node (node (lf 4362346521) (lf 107215269232704) (lf 7748569367438147846212) (lf 4362346521)) (node (lf 125357547602052) (lf 1134999473396219944) (lf 125357547602052) (lf 125357547602052)) (node (lf 1827023) (lf 891803992060379174) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 7305757411287486660628) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457291) (lf 8560226080294565445652) (lf 77978150488493595035746308)) (node (lf 1315106069458231330) (lf 1008919577168183374) (lf 9003056051943247773766) (lf 1315106069458231330)) (node (lf 7047094341) (lf 8855256906177794457646) (lf 7047094341) (lf 7047094341)) (node (lf 1876163) (lf 105014769844266) (lf 1876163) (lf 1876163))) (node (node (lf 13624500363) (lf 3506491) (lf 127550597431332) (lf 13624500363)) (node (lf 61026184060971) (lf 7896134284241535614992) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535523155985) (lf 963875879145537600) (lf 44535523155985) (lf 44535523155985)) (node (lf 13429788193594314408036) (lf 936856481008582724) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1220629) (lf 3260781) (lf 936849882931986480) (lf 1220629)) (node (lf 30239992635415) (lf 123151745384472) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672045589) (lf 107764958093380) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101522781798484) (lf 115461539594322) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 121506572230797) (lf 131952334995480) (lf 1098976173398786098) (lf 121506572230797)) (node (lf 16980123837) (lf 8043744272225569259548) (lf 16980123837) (lf 16980123837)) (node (lf 53332555816989) (lf 1044940126843371540) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 8560226075896518934540) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1089541) (lf 3490073) (lf 801734195516096548) (lf 1089541)) (node (lf 100616656707719) (lf 1135030262339436640) (lf 8560280156475442823248) (lf 100616656707719)) (node (lf 981897982089117834) (lf 963865983540887598) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7047258149) (lf 115455096930352) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3162439) (lf 7674692302657953431590) (lf 1171471)) (node (lf 26941189333009) (lf 756690501989793816) (lf 26941189333009) (lf 26941189333009)) (node (lf 62128917192721) (lf 9298239982621621616704) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943791) (lf 909835989198389318) (lf 16040943791) (lf 16040943791))) (node (node (lf 1677910035) (lf 3375485) (lf 936857579513495600) (lf 1677910035)) (node (lf 35737953558569) (lf 1080987063388209176) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002017000365523092) (lf 891789698409218060) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 1099005860212703327) (lf 2023543) (lf 2023543))) (node (node (lf 8117414157133615890572) (lf 819750800632234030) (lf 8560226100085774745656) (lf 8117414157133615890572)) (node (lf 1564847) (lf 8855220874082240544808) (lf 1564847) (lf 1564847)) (node (lf 68725718491165) (lf 122608700391460) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056879) (lf 1098959680723779604) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1171591) (lf 3260709) (lf 846777889042399268) (lf 1171591)) (node (lf 57728185999397) (lf 6420169578360718196752) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388872717) (lf 837769591349788726) (lf 44535388872717) (lf 44535388872717)) (node (lf 6912794663) (lf 945860937054306354) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187857) (lf 3539279) (lf 9002947947960004640806) (lf 1187857)) (node (lf 11289668611578869858322) (lf 963862685005709336) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102158438020455122562727954) (lf 1080983764853276748) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 111225898279995991730552880) (lf 1098987168514957382) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3959644171) (lf 783715955024183312) (lf 134148204101680) (lf 3959644171)) (node (lf 12953526441) (lf 7084333436405832597532) (lf 12953526441) (lf 12953526441)) (node (lf 794711) (lf 1098983321835044876) (lf 794711) (lf 794711)) (node (lf 17248985321) (lf 76973061996556) (lf 17248985321) (lf 17248985321))) (node (node (lf 1564827) (lf 1135002774548742190) (lf 9002947960054632546364) (lf 1564827)) (node (lf 614467) (lf 7600923341861002149928) (lf 614467) (lf 614467)) (node (lf 9298167940976811344028) (lf 134153237332004) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056415) (lf 1044916484390125588) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11275468932) (lf 3211569) (lf 1098986069003108388) (lf 11275468932)) (node (lf 11745452171) (lf 8264925050528321617936) (lf 11745452171) (lf 11745452171)) (node (lf 131405666967755) (lf 864793388137316410) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175145189) (lf 105015709368376) (lf 16175145189) (lf 16175145189))) (node (node (lf 1543675923) (lf 3293533) (lf 7674755355251759988778) (lf 1543675923)) (node (lf 16443220147) (lf 1008906378532012056) (lf 16443220147) (lf 16443220147)) (node (lf 6241820755) (lf 8265123246295321624660) (lf 6241820755) (lf 6241820755)) (node (lf 7718199347) (lf 945870283775557712) (lf 7718199347) (lf 7718199347))) (node (node (lf 18143888187405) (lf 89620666875928) (lf 9002902918560800620594) (lf 18143888187405)) (node (lf 35738222026781) (lf 8855301932278463594524) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003542139091) (lf 1004410478975811604) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599003) (lf 828739304498331660) (lf 16980599003) (lf 16980599003))) (node (node (lf 6510092321) (lf 963877535526600768) (lf 9002947964452679057476) (lf 6510092321)) (node (lf 47834057990151) (lf 7896161319033439420456) (lf 47834057990151) (lf 47834057990151)) (node (lf 123709890896033) (lf 945860936248999974) (lf 123709890896033) (lf 123709890896033)) (node (lf 17249050865) (lf 846758101054357524) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 9002956945263654748180) (lf 1335429)) (node (lf 1368103) (lf 981901280086278228) (lf 936859780415881290) (lf 1368103)) (node (lf 50033081294923) (lf 7822257252446690033710) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892547) (lf 107764957872176) (lf 1892547) (lf 1892547))) (node (node (lf 42333143932939) (lf 3375425) (lf 828753594659766310) (lf 42333143932939)) (node (lf 61026049810471) (lf 8043735258429244735504) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192783) (lf 1135012667535753280) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429788193594314358860) (lf 990899682979577924) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 10182728842672787832836) (lf 3482023) (lf 990895278289027120) (lf 10182728842672787832836)) (node (lf 93696104730989123407757334) (lf 1008919572671741976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330785941) (lf 105012755988492) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007283) (lf 1098993765584724050) (lf 2007283) (lf 2007283))) (node (node (lf 121506840682645) (lf 878307490923020316) (lf 7453367412465659838520) (lf 121506840682645)) (node (lf 1548445) (lf 8265123215508996046876) (lf 1548445) (lf 1548445)) (node (lf 68725718605901) (lf 1098983322371915796) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672121417788) (lf 8560280119092047478796) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2483200005) (lf 3473693) (lf 107756703318052) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 783705503086870544) (lf 9003056057440805912656) (lf 8486322024707362447522)) (node (lf 44535388921925) (lf 1135002771931103278) (lf 44535388921925) (lf 44535388921925)) (node (lf 7852564549) (lf 127556167467056) (lf 7852564549) (lf 7852564549))) (node (node (lf 5301739535) (lf 3293511) (lf 8560172046994641551398) (lf 5301739535)) (node (lf 62125695688721) (lf 85767007469592) (lf 62125695688721) (lf 62125695688721)) (node (lf 132506252353681) (lf 1008919572671742028) (lf 132506252353681) (lf 132506252353681)) (node (lf 8855513644349823500462) (lf 936857580520210502) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5838921751) (lf 3506557) (lf 111057922768944) (lf 5838921751)) (node (lf 1405158271937331240) (lf 6715371533333206204444) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 5839151127) (lf 1004413776973873164) (lf 5839151127) (lf 5839151127)) (node (lf 2023667) (lf 666609713886167052) (lf 2023667) (lf 2023667))) (node (node (lf 221199) (lf 864786790463569966) (lf 1044936275868319800) (lf 221199)) (node (lf 96716463925156082222497824) (lf 7600878305864728363048) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 123709890978005) (lf 111057050353700) (lf 123709890978005) (lf 123709890978005)) (node (lf 1007711) (lf 8560036929110215540756) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11208351879) (lf 3211559) (lf 936849882931986468) (lf 11208351879)) (node (lf 128105521160359) (lf 756683907336044560) (lf 128105521160359) (lf 128105521160359)) (node (lf 59929625468997) (lf 8855301946572114755638) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638257831) (lf 105015306715186) (lf 15638257831) (lf 15638257831))) (node (node (lf 82209907429036952849072140) (lf 3277139) (lf 936842186350526506) (lf 82209907429036952849072140)) (node (lf 12282388627) (lf 1134999473395925016) (lf 12282388627) (lf 12282388627)) (node (lf 118211795902611) (lf 1135039055815114828) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153054011731804368) (lf 945866978798223434) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10537361547) (lf 864780748316999696) (lf 7305793456577180106802) (lf 10537361547)) (node (lf 94905178124558541550665754) (lf 8855220867485170778140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510256153) (lf 122605478903828) (lf 6510256153) (lf 6510256153)) (node (lf 140753999134952) (lf 882782497342357516) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1564815) (lf 1080963977066709046) (lf 8560181070686570725444) (lf 1564815)) (node (lf 1663171) (lf 8265006128515753967656) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 105014500917286) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 7453286327881157722132) (lf 2023615) (lf 2023615)))) (node (node (node (lf 5033271307) (lf 3195187) (lf 1098987168514752548) (lf 5033271307)) (node (lf 102816082649227) (lf 864770298393133072) (lf 102816082649227) (lf 102816082649227)) (node (lf 113813078204559) (lf 954865381221695546) (lf 113813078204559) (lf 113813078204559)) (node (lf 1925227) (lf 936853738470637628) (lf 1925227) (lf 1925227))) (node (node (lf 3422773267) (lf 3408225) (lf 8560226092389193351210) (lf 3422773267)) (node (lf 16443187349) (lf 1080966172666970136) (lf 16443187349) (lf 16443187349)) (node (lf 51132995625029) (lf 8265123247394833252438) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662515) (lf 1004423677142073424) (lf 16443662515) (lf 16443662515))) (node (node (lf 51131384569877) (lf 105564055535640) (lf 9002920932959310135346) (lf 51131384569877)) (node (lf 1423172670715281436) (lf 963856087936237596) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 138003407855819) (lf 909832138022010900) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 8560172032700990390284) (lf 16846250203) (lf 16846250203))) (node (node (lf 12953329809) (lf 1080971125838446656) (lf 990899677409542212) (lf 12953329809)) (node (lf 1035945575865442498) (lf 9298113868637915480104) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9445746397716005126304) (lf 1044940128051331110) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2105569) (lf 8117450179329202356244) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1335431) (lf 3490065) (lf 828753594659684388) (lf 1335431)) (node (lf 56628540137479) (lf 1008923977362178134) (lf 8560280153176907939914) (lf 56628540137479)) (node (lf 99739700883462732043010058) (lf 864786791067549742) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925283) (lf 108858027065392) (lf 1925283) (lf 1925283))) (node (node (lf 9887797112474035109892) (lf 3506497) (lf 7674647266661679644710) (lf 9887797112474035109892)) (node (lf 96218744414351) (lf 8043744265628499492880) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965261) (lf 8265096213702441074752) (lf 7583965261) (lf 7583965261)) (node (lf 7584210991) (lf 1044942872669577284) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182981046451145187332) (lf 3228021) (lf 909834881834975280) (lf 10182981046451145187332)) (node (lf 100617327796375) (lf 1135023662652096536) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206597) (lf 105012756086796) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549845) (lf 120953527591004) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506572181645) (lf 963877533110681628) (lf 8560172056890246201400) (lf 121506572181645)) (node (lf 1564735) (lf 9298239962830412316700) (lf 1564735) (lf 1564735)) (node (lf 68725987057749) (lf 93464864047140) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664395965) (lf 1098955282677858316) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1220741) (lf 3408159) (lf 134148203610148) (lf 1220741)) (node (lf 1384489) (lf 79169937670160) (lf 9003056064037875679324) (lf 1384489)) (node (lf 51132458688581) (lf 8265096203806836424750) (lf 51132458688581) (lf 51132458688581)) (node (lf 15638241477) (lf 134153237332016) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731956871) (lf 3260747) (lf 7674737338654227218470) (lf 9731956871)) (node (lf 62126769446929) (lf 1080949679992307736) (lf 62126769446929) (lf 62126769446929)) (node (lf 1080987069898670224) (lf 1008922871206674508) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129722695761) (lf 990900776048754758) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14429642887) (lf 3408255) (lf 114356457701424) (lf 14429642887)) (node (lf 12416639145) (lf 7822176177757792567324) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568553951430) (lf 990896930777956364) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880279) (lf 9002677717688710758412) (lf 16577880279) (lf 16577880279))) (node (node (lf 86441664369572614215221262) (lf 954858789453594670) (lf 7674737350748855124028) (lf 86441664369572614215221262)) (node (lf 96718788228421268019740704) (lf 8855256902879259574312) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 121510733455517) (lf 115455096930340) (lf 121510733455517) (lf 121510733455517)) (node (lf 115457138689183988937637950) (lf 7674611227969055965204) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13356032135) (lf 3195179) (lf 882808885621522468) (lf 13356032135)) (node (lf 1400875) (lf 8855193839290336739344) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 1008906378532192310) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781927) (lf 882810542673657912) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059469) (lf 3359067) (lf 8560090984400371990570) (lf 114908697059469)) (node (lf 16308920467) (lf 95662612267032) (lf 16308920467) (lf 16308920467)) (node (lf 133605092909203) (lf 8265123242996786741326) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153054011731804368) (lf 1004423676739420234) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14698111123) (lf 954852740864573456) (lf 8117450195821876772914) (lf 14698111123)) (node (lf 138001394393259) (lf 9297978754052024352796) (lf 138001394393259) (lf 138001394393259)) (node (lf 1794139) (lf 81370236190740) (lf 1794139) (lf 1794139)) (node (lf 140753999036600) (lf 76973062094860) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 2214830097) (lf 1008908582051905594) (lf 8117477227315245695044) (lf 2214830097)) (node (lf 97926681115943859833552900) (lf 963862685006004264) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778319) (lf 882810541465698342) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 9002812830075578630164) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9597722763) (lf 3359031) (lf 111057922768932) (lf 9597722763)) (node (lf 1540266) (lf 9298023783451228373008) (lf 1540266) (lf 1540266)) (node (lf 8191291231262545068174) (lf 8855364999165921312826) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7181262891) (lf 1098983325056270396) (lf 7181262891) (lf 7181262891))) (node (node (lf 12013707411) (lf 3539297) (lf 1044928579286925354) (lf 12013707411)) (node (lf 1098981675520901268) (lf 963875879145439256) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 64327135158293) (lf 9298167937122211463254) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315699) (lf 114356457824336) (lf 16846315699) (lf 16846315699))) (node (node (lf 85837127663781805736280084) (lf 13086851096) (lf 936846586276347954) (lf 85837127663781805736280084)) (node (lf 12953559227) (lf 1134992876326453276) (lf 12953559227) (lf 12953559227)) (node (lf 8191345281055680184474) (lf 936830092729516052) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084845) (lf 7674737324360576057356) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 303139) (lf 116561319460940) (lf 909835983628353606) (lf 303139)) (node (lf 8486466157489704943750) (lf 8265123222106065813544) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 942181) (lf 860285396771553322) (lf 942181) (lf 942181)) (node (lf 17248821441) (lf 7674737328758622568468) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 9002920916466635718676) (lf 90119)) (node (lf 1400995) (lf 954876383787122766) (lf 8560280150977884684358) (lf 1400995)) (node (lf 7047094343) (lf 9298239969427482083368) (lf 7047094343) (lf 7047094343)) (node (lf 1892581) (lf 909832139498405930) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3359035) (lf 1098992666072973348) (lf 13624270987)) (node (lf 1433647) (lf 1008885487811264528) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 9298239979323086733370) (lf 5436465229) (lf 5436465229)) (node (lf 15772246187) (lf 909834883244310596) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161240211) (lf 3260777) (lf 882806686598234160) (lf 14161240211)) (node (lf 31339772796967) (lf 116553870311448) (lf 31339772796967) (lf 31339772796967)) (node (lf 5704818709) (lf 105013293342740) (lf 5704818709) (lf 5704818709)) (node (lf 1675407238955417700) (lf 1004423677276291154) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 103914386186389) (lf 119859854393368) (lf 9003001997752602951730) (lf 103914386186389)) (node (lf 16980091067) (lf 8043735265026314502172) (lf 16980091067) (lf 16980091067)) (node (lf 53332555817045) (lf 990896931314827284) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366109) (lf 909804097791148044) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1335443) (lf 3326229) (lf 91266713174052) (lf 1335443)) (node (lf 100617059377319) (lf 1008926176385433690) (lf 8560235120479169036368) (lf 100617059377319)) (node (lf 120410416439435) (lf 9298023799943902789678) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315726437) (lf 114362027737136) (lf 7315726437) (lf 7315726437))) (node (node (lf 10537279629) (lf 3260741) (lf 7305739406784581795878) (lf 10537279629)) (node (lf 1071961176664227982) (lf 8855419019271705673744) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7584096337) (lf 8265123235300205346880) (lf 7584096337) (lf 7584096337)) (node (lf 16175194319) (lf 1098986074036666436) (lf 16175194319) (lf 16175194319))) (node (node (lf 14295408773) (lf 3449251) (lf 107759387836464) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 1008926169741606936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990909030104334484) (lf 882810539720867852) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980549861) (lf 127556167499880) (lf 16980549861) (lf 16980549861))) (node (node (lf 8117414157133615939732) (lf 864783498371137576) (lf 7674755362948341383224) (lf 8117414157133615939732)) (node (lf 1581247) (lf 7822203205952626606120) (lf 1581247) (lf 1581247)) (node (lf 68725718556749) (lf 107756703440932) (lf 68725718556749) (lf 68725718556749)) (node (lf 1139548161054572732) (lf 882786895388770324) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1105927) (lf 3178789) (lf 945853783786012708) (lf 1105927)) (node (lf 57727649128487) (lf 1008885487810838544) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928551710733) (lf 8855446057362144362542) (lf 59928551710733) (lf 59928551710733)) (node (lf 7047274535) (lf 891817741525762098) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745222791) (lf 3408207) (lf 8117504232420335550502) (lf 11745222791)) (node (lf 1466419) (lf 92364077334552) (lf 1466419) (lf 1466419)) (node (lf 102158438020456222141603906) (lf 1080981565829988428) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111225898279995991999184944) (lf 108864469827654) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1269787) (lf 107212047581200) (lf 120953527566384) (lf 1269787)) (node (lf 12953526441) (lf 9297915703657241051164) (lf 12953526441) (lf 12953526441)) (node (lf 6510272597) (lf 105012756578316) (lf 6510272597) (lf 6510272597)) (node (lf 16577896681) (lf 909804095509135372) (lf 16577896681) (lf 16577896681))) (node (node (lf 1826977) (lf 1080959579020197934) (lf 8117504244514963456060) (lf 1826977)) (node (lf 1153027620231119008) (lf 8264979106917989695528) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 139103053717661) (lf 127550328922148) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105535) (lf 909808493555744788) (lf 2105535) (lf 2105535)))) (node (node (node (lf 92368641507460) (lf 3359023) (lf 990899676335603748) (lf 92368641507460)) (node (lf 10994736881380117200906) (lf 7822203192758487072784) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100949364644900102929465358) (lf 8265105215404137693238) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13282160193960349040680) (lf 945860937456959544) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 14027071633) (lf 3178845) (lf 7674728333653995716650) (lf 14027071633)) (node (lf 12416606357) (lf 1135002771930857496) (lf 12416606357) (lf 12416606357)) (node (lf 8929206032956583854226) (lf 8265105231896812109908) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852679219) (lf 122609103372362) (lf 7852679219) (lf 7852679219))) (node (node (lf 1286173) (lf 1080953530431176720) (lf 7748524321546269409330) (lf 1286173)) (node (lf 9224227824150619963546) (lf 864776895462899740) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357961242) (lf 1004406080929234964) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 7453313345080875483148) (lf 8255135803) (lf 8255135803))) (node (node (lf 6509830169) (lf 927848738507571264) (lf 8117504248913009967172) (lf 6509830169)) (node (lf 1026937276495052932) (lf 7822347321140702724136) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1843297) (lf 909832139229970470) (lf 1843297) (lf 1843297)) (node (lf 8657969217) (lf 7453331363877431509012) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 936830093601931284) (lf 1106053)) (node (lf 10773348921001831055364) (lf 1080977171206242382) (lf 1098987168515063878) (lf 10773348921001831055364)) (node (lf 860229) (lf 9297978763947629002798) (lf 860229) (lf 860229)) (node (lf 1876131) (lf 1098983323848310826) (lf 1876131) (lf 1876131))) (node (node (lf 7453250302387237781643) (lf 3522875) (lf 1099005860212703268) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 8043708236831480463376) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510223439) (lf 981890277923455040) (lf 6510223439) (lf 6510223439)) (node (lf 13429734148749317144652) (lf 945863686705791044) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 15944596496403) (lf 3285391) (lf 101162317971504) (lf 15944596496403)) (node (lf 65424633258023) (lf 131948912148504) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135043605) (lf 127556167467103) (lf 64327135043605) (lf 64327135043605)) (node (lf 1675407238955302996) (lf 115455969452114) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 121508719730843) (lf 131954482479128) (lf 8560136028093227171896) (lf 121508719730843)) (node (lf 12953559197) (lf 8265105201110486532124) (lf 12953559197) (lf 12953559197)) (node (lf 51133398294605) (lf 1044916484390510612) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672658419804) (lf 936825695555420172) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1409392645) (lf 3277083) (lf 936842186350477348) (lf 1409392645)) (node (lf 127005875314855) (lf 1135039058432458864) (lf 990906274479308880) (lf 127005875314855)) (node (lf 1053955576127045770) (lf 981880382318805038) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852630117) (lf 120959097602096) (lf 7852630117) (lf 7852630117))) (node (node (lf 1140973579) (lf 3211591) (lf 7453367402570055188518) (lf 1140973579)) (node (lf 62125695688745) (lf 783712100156669976) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353743) (lf 954876376337989708) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040911055) (lf 909835982755938374) (lf 16040911055) (lf 16040911055))) (node (node (lf 1677910023) (lf 3391869) (lf 1044943972181000240) (lf 1677910023)) (node (lf 35737953558553) (lf 1135030259721961496) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098999269653250196) (lf 1004411577950584844) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986896951) (lf 134153237332076) (lf 7986896951) (lf 7986896951))) (node (node (lf 270363) (lf 837765199141748782) (lf 936849884811231288) (lf 270363)) (node (lf 1581121) (lf 9297942731852075089960) (lf 1581121) (lf 1581121)) (node (lf 105181121531399715726983244) (lf 108864469516324) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1056863) (lf 6936723450620822208532) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1237127) (lf 3309861) (lf 882806686598234148) (lf 1237127)) (node (lf 57728186064937) (lf 6862891436130552741904) (lf 57728186064937) (lf 57728186064937)) (node (lf 59929625501773) (lf 7822257256844736544822) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040927463) (lf 990896933328093234) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175854093) (lf 3162451) (lf 8560235097389424853030) (lf 26939175854093)) (node (lf 11289920813158002606098) (lf 981877083783626776) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102158438020456222074355730) (lf 1135026961187029068) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111225898279994892218925104) (lf 936859785985917002) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 6107389979) (lf 878297594512916496) (lf 7231952437086679138354) (lf 6107389979)) (node (lf 33539064487979) (lf 783712102170083356) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510272537) (lf 1098955282677751820) (lf 6510272537) (lf 6510272537)) (node (lf 17248985273) (lf 6567788564747913576460) (lf 17248985273) (lf 17248985273))) (node (node (lf 1826971) (lf 927841589735833654) (lf 1044938474891575356) (lf 1826971)) (node (lf 680003) (lf 7822284270745919422504) (lf 680003) (lf 680003)) (node (lf 1135030266232520860) (lf 134148203995172) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056383) (lf 1098959680723877908) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1138699) (lf 3244337) (lf 936857579513495588) (lf 1138699)) (node (lf 15772016811) (lf 8855220860888101011472) (lf 15772016811) (lf 15772016811)) (node (lf 114912858300559) (lf 7822284280641524072506) (lf 114912858300559) (lf 114912858300559)) (node (lf 15638241449) (lf 101162318291000) (lf 15638241449) (lf 15638241449))) (node (node (lf 1812111379) (lf 3342685) (lf 8560199070791429079082) (lf 1812111379)) (node (lf 16443138197) (lf 864793387331960856) (lf 16443138197) (lf 16443138197)) (node (lf 5704933445) (lf 8855446078252865290324) (lf 5704933445) (lf 5704933445)) (node (lf 16577896691) (lf 945870277333106768) (lf 16577896691) (lf 16577896691))) (node (node (lf 33537319477269) (lf 107212852920344) (lf 7674755359649806499890) (lf 33537319477269)) (node (lf 68723839311931) (lf 9298023790048298139676) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733439131) (lf 891817739512496148) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980598971) (lf 7453367388276404027404) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805813393) (lf 981891934036115520) (lf 8117513256112264724548) (lf 10805813393)) (node (lf 98531217821735768159698950) (lf 8043735271623384268840) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153045214564942032) (lf 990896932522786854) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17249050849) (lf 7305793440084505690132) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 1044916484659019796) (lf 1597573)) (node (lf 30239724216359) (lf 1008922875703066708) (lf 9002947967751213940810) (lf 30239724216359)) (node (lf 58829040082955) (lf 8264979110216524578862) (lf 58829040082955) (lf 58829040082955)) (node (lf 1892515) (lf 107758515421232) (lf 1892515) (lf 1892515))) (node (node (lf 42333143965709) (lf 3408193) (lf 936839987327270950) (lf 42333143965709)) (node (lf 91277957943850287122169894) (lf 8265096187314162008080) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412305) (lf 8265069192104676802624) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 990899676537126980) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046451145187346) (lf 3506545) (lf 1044938474622779440) (lf 10182981046451145187346)) (node (lf 93696104730988573316399126) (lf 1080977167783411736) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704470319301) (lf 76972189581324) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980549875) (lf 1099000918718709842) (lf 16980549875) (lf 16980549875))) (node (node (lf 103914654638221) (lf 89620667269148) (lf 7674728341350577111096) (lf 103914654638221)) (node (lf 2072765) (lf 9298140883638609985564) (lf 2072765) (lf 2072765)) (node (lf 51133398229021) (lf 1099000914557960212) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852565098911132447113276) (lf 990868891083964428) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630683653) (lf 3490077) (lf 114354578391076) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 819734300642705424) (lf 1098992666073202768) (lf 8486285992611741450374)) (node (lf 51132727140427) (lf 7822347324439237607470) (lf 51132727140427) (lf 51132727140427)) (node (lf 7852564517) (lf 12818677808) (lf 7852564517) (lf 7852564517))) (node (node (lf 3154239499) (lf 3342663) (lf 882796793678037030) (lf 3154239499)) (node (lf 35737416572945) (lf 954848888546885656) (lf 35737416572945) (lf 35737416572945)) (node (lf 131956429430990) (lf 1080977167783411788) (lf 131956429430990) (lf 131956429430990)) (node (lf 1974385) (lf 1004417079401119814) (lf 1974385) (lf 1974385))) (node (node (lf 12282159251) (lf 3539325) (lf 945870276460675120) (lf 12282159251)) (node (lf 1405154423445192728) (lf 6862945485923151052828) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 135804116164807) (lf 936825694683004940) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023655) (lf 7231790286609372577804) (lf 2023655) (lf 2023655))) (node (node (lf 778267) (lf 878307492130979886) (lf 7453367414664683094076) (lf 778267)) (node (lf 96718788228421268288241712) (lf 7822239234749645635624) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 139103322218715) (lf 114362027737124) (lf 139103322218715) (lf 139103322218715)) (node (lf 974959) (lf 9002758786880050085908) (lf 974959) (lf 974959)))) (node (node (node (lf 13355835527) (lf 3309863) (lf 990893079265738788) (lf 13355835527)) (node (lf 15637749927) (lf 7822176171160722800656) (lf 15637749927) (lf 15637749927)) (node (lf 51132458639373) (lf 927841584031563830) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911047) (lf 122607492759602) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090458612408334) (lf 3293523) (lf 1044928579018031146) (lf 10035389090458612408334)) (node (lf 16308953267) (lf 819750793317302296) (lf 16308953267) (lf 16308953267)) (node (lf 120410819158163) (lf 8265096221399022469198) (lf 120410819158163) (lf 120410819158163)) (node (lf 140753663541480) (lf 1004418179181199434) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12550643867) (lf 878307490117713936) (lf 7453367409167124955186) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 9297942725255005323292) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 696345) (lf 860278798225293332) (lf 696345) (lf 696345)) (node (lf 1153056760913526968) (lf 909804095509233676) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1826959) (lf 878307492936286266) (lf 891820485607211076) (lf 1826959)) (node (lf 1728707) (lf 8855301938875533361192) (lf 1728707) (lf 1728707)) (node (lf 794719) (lf 860285396503117862) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 7674647256766074994708) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2885902347) (lf 3227955) (lf 936859778536783908) (lf 2885902347)) (node (lf 8633913991695749628042) (lf 7822284257551779889168) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405532717199) (lf 1008908577555447866) (lf 131405532717199) (lf 131405532717199)) (node (lf 8255283307) (lf 990896933999181884) (lf 8255283307) (lf 8255283307))) (node (node (lf 5570453523) (lf 3473761) (lf 936842188229836842) (lf 5570453523)) (node (lf 16443220117) (lf 1135009369000722456) (lf 16443220117) (lf 16443220117)) (node (lf 64327672045651) (lf 8855419057754612645974) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880275) (lf 1044949475577888848) (lf 16577880275) (lf 16577880275))) (node (node (lf 51131384569869) (lf 107215269134360) (lf 7748569357542543196210) (lf 51131384569869)) (node (lf 1423205656265465914) (lf 981870486714155036) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 120410684874907) (lf 909808494965243924) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 882782500026875916) (lf 16846250171) (lf 16846250171))) (node (node (lf 15100813457) (lf 1135014321366990912) (lf 1044942872938086468) (lf 15100813457)) (node (lf 963883583311200390) (lf 8043744278822639026216) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1153045214564843680) (lf 105014501408806) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105537) (lf 8560172037099036901396) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 1597575) (lf 3522833) (lf 882796790993436708) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 1080981569252753494) (lf 990902975944425546) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 7822284274044454305838) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1990851) (lf 111063492804656) (lf 1990851) (lf 1990851))) (node (node (lf 9887797112474236461060) (lf 3522881) (lf 8560090982201348735014) (lf 9887797112474236461060)) (node (lf 131403384971431) (lf 8265105194513416765456) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436448785) (lf 8855392024062220468288) (lf 5436448785) (lf 5436448785)) (node (lf 7449927727) (lf 1044957722250641476) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537312403) (lf 3277173) (lf 936856480001851440) (lf 10537312403)) (node (lf 135801968320663) (lf 981902372551442456) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 860285394758287372) (lf 121510330671253) (lf 121510330671253)) (node (lf 2072821) (lf 122610311331932) (lf 2072821) (lf 2072821))) (node (node (lf 121508719730837) (lf 981891931620196380) (lf 882806689282687032) (lf 121508719730837)) (node (lf 532543) (lf 6715398561528040243240) (lf 532543) (lf 532543)) (node (lf 53332555767837) (lf 12818186276) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606975708) (lf 747678904554389524) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1613957) (lf 3440927) (lf 882803388063301668) (lf 1613957)) (node (lf 26940786663461) (lf 927820693310210064) (lf 1098999263142969436) (lf 26940786663461)) (node (lf 59928551710789) (lf 8855392014166615818286) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443547845) (lf 134148203995184) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745239183) (lf 3293515) (lf 7674755353052736733222) (lf 11745239183)) (node (lf 11215908654132681310224) (lf 1134992876326060056) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 131956429430928) (lf 1080980466318344268) (lf 131956429430928) (lf 131956429430928)) (node (lf 62129722695729) (lf 1004423676470984774) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14429905047) (lf 3441023) (lf 1098992666072973360) (lf 14429905047)) (node (lf 1515703) (lf 7895963154052764991516) (lf 1515703) (lf 1515703)) (node (lf 999917328870719638) (lf 990868890211549196) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880247) (lf 747674506507878412) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319067) (lf 963877534318641198) (lf 8560181066288524214332) (lf 1319067)) (node (lf 869299194305118368) (lf 9297978760649094119464) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 139103053766813) (lf 120959097602084) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 8560054943508725055508) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11342585991) (lf 3244331) (lf 936852081955274788) (lf 11342585991)) (node (lf 32438747488267) (lf 9297915697060171284496) (lf 32438747488267) (lf 32438747488267)) (node (lf 1695823) (lf 1080963973643862070) (lf 1695823) (lf 1695823)) (node (lf 15503777959) (lf 882806688410271800) (lf 15503777959) (lf 15503777959))) (node (node (lf 14026940559) (lf 3391835) (lf 9002812842170206535722) (lf 14026940559)) (node (lf 133602945163411) (lf 954858784151683096) (lf 133602945163411) (lf 133602945163411)) (node (lf 133605361344659) (lf 8855419053356566134862) (lf 133605361344659) (lf 133605361344659)) (node (lf 140753663492304) (lf 1044946177043005514) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 12550627467) (lf 954870333050617872) (lf 8560172053591711318066) (lf 12550627467)) (node (lf 138001260044443) (lf 837755297698627612) (lf 138001260044443) (lf 138001260044443)) (node (lf 51133398278219) (lf 860285395295158292) (lf 51133398278219) (lf 51133398278219)) (node (lf 140753864818872) (lf 7231925394598193938444) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 4362346525) (lf 1080966176089964602) (lf 8560199085085080240196) (lf 4362346525)) (node (lf 125908377182341) (lf 981877083783921704) (lf 125908377182341) (lf 125908377182341)) (node (lf 1843423) (lf 882796792805621798) (lf 1843423) (lf 1843423)) (node (lf 8658067569) (lf 6936804515414115024916) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10403029131) (lf 3424567) (lf 945870276460675108) (lf 10403029131)) (node (lf 1392780) (lf 927820693310636048) (lf 1392780) (lf 1392780)) (node (lf 8781650092566125297806) (lf 8265096210403906191418) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943819) (lf 891820491177246788) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161191059) (lf 3162467) (lf 882803388063301680) (lf 14161191059)) (node (lf 134152768077972) (lf 1008911876090232856) (lf 134152768077972) (lf 134152768077972)) (node (lf 6241820741) (lf 8855446081551400173658) (lf 6241820741) (lf 6241820741)) (node (lf 16309182643) (lf 122609506025552) (lf 16309182643) (lf 16309182643))) (node (node (lf 85837127663781805736280076) (lf 113262784528408) (lf 9002947954557074407474) (lf 85837127663781805736280076)) (node (lf 1548475) (lf 7896134290838605381660) (lf 1548475) (lf 1548475)) (node (lf 9224371956933029675162) (lf 1004417076045676564) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732019293) (lf 8560181039900245147660) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 319523) (lf 117660831105100) (lf 8117504250012521594950) (lf 319523)) (node (lf 5436399685) (lf 8855419032465845207080) (lf 5436399685) (lf 5436399685)) (node (lf 876647) (lf 860288695306485802) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 8560181044298291658772) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p30436 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xea41b4436187520d8211cc205047108ee102823a89d30f5c27444e387ae138a119c20504650fee1e983fa8a8b178c2a245438bc6150a2a0c5e30a810c861d58320864b0eac19251cf8186473a171c20905c509de103827687fb0f4c1fe43f987a60fe21fac3d307e90fde1e983f6885f0f54217443187aa10c2273c3d709cd14f62f1853c8a7f178c29f43c1874e0f021e1c3a707850efe1d383be8be7177c2f945838bc2160a2bfc5e10afd15f62f0857c8b0317842c049cb87aa272a2f8c5df0be117be2ef85ee8beb177c2fa532787a64c9a270c3d709c10e4e0f88392a4df178c937528187564a02493c04324b50956102825491ab011446a482b924e20aa99bc2a1018e02fc031483d907a06f242cc92710b121fe493887ea66b01540ec5333a65a1c2a998c6a90dad4cbe1358360a65b22a4490532b904a2482994c65d0caa1d5a993c05d0cbe0ff2992c0c7018600aa991c5c10be54c8627885090a0a3fca272c3d709c93ec628485051f614c7e1d680bf00d94c760ef836d263705240be531983c223f40be8839914220e21b1c76f06c54c5e35286a30c453e2621f84591f1147c67fd84f323e1139637f84e4a62b0f5c1e8852aa6271fb43d05311a2523f3c27d914489cb0424272530f87aa1a1c311436587520d92986c67b00e61814132890310cb224c432530b81fe139a984c051047113862f085e309c14c1e32e86590fb50b3e10182cea60b0f5c07f84e4a6071dbc1b2530187ae139211ac2050caa08d214dc0b305350d9e1d48366a5ff07bc05380e8854f0eb415352fd874e07c41df52fb85464be635886ad0c450f1e3fe83c69f073e0c97c8f73087e3e5a97ccf8325f210f47bb52f988863e0e7c38f8308aa3dba97bc7c90f7e1d7297ac7df0f254bce222844123e94bc601992eca5df080403c8266a5db18c41ee48a991e222a2952d26b02312096478882491f3233c494891b0e1520ce45588279126209a17ec7e906da077c0a783a111e623d447c893b126223ec4438833113a4a940be9243058e043419582fca49f197c927481b895a07ac05988f7122a206c06b52eb8ffa07e41e252e98fbe1d8c34585950f2a1b2c488c92f12622442973c0bf01d10e4e1c992e58fe20f12971c7e307714b862eb87e5095a17a296fc1f507894b7631787890d254b6e319867b040201cc948826510b6211a96cc7690fd61f6a96bc3d30bca178c1fe45f78ffa17da96ac74b0ea61f6a969c07904c921ce49488728bef177c0fc85f6a5a34b4431b863323f54b46835862f20d94b3e08484e886270e8c18952a9873e4aa2966c08308594b2e0ac81550859219e49d886682f7175c2f4817b259323d4963c93110651da63b587690c4508de1028236a58b020c217524f840a493a95dd13d087e44ca7c0cf8123d64aec8ed4f819f02110421f8f8e9f03485422c8f80a5871a0c217842b00461dc431152c1874e0f1a95fc76d0b7e1e9295ec14b0ad14aee223843f1ee111fe2f280cb08fd4ae60418430a56f16fc95ac39b0f4d4ace3418622a5634ac48f584571f1d4ac622a845b1ee13e2e7c5922f08b2479a957c5d703da4aa42f492ad913a4aae47d88f8a55307b41de52a78082497401552a58ece053c1aa52a387521ddc35187daa543177c2e185f287cb01141f241ad8e3a1e8a0d5c1ab037e06b294fc33306623142108c62d04214a7635486daa537038c055475f8aba1dec2e8475b8ebe1f043ad52999216212a94bc78708b61a4a94ac24b041d4a4e306860707f114363c3850d0e194a460fe803104254a3e33c868ea51b059c08d528b83fa084a944c67b0d1d4a1e4298908a50b2294485c92512154a0e3c4870c900f201c48f870ca5031d1409f8324917322e449488a2a4ff1adc25d527d917224a4423527b804a00441f252798032004493bc0e300c949d631a80370a1e0f72939c4fd01e6046a938c637042549be3a2813f0a8149b608d926b909a208e4878822901f22e4494880ea4d31d1c3a687daa4cf010c1f252638d4e1b6a36fc1c303820a9c3e8832680db1aa4153406b80da003c03546958bbe17da18dc3d524c5095632a82550636016411c46918d2a17ec34846d98db21f0c36f52658cf2110c34952638d0e023421752618c461ad437887daa4bb03ec07c81d888ff1acc23f42a5875a0a923d4c5e50d66120a3d3c7a70f7e1ea2482c5e508fd22d647888b4915b24a445c4801900222b246ac3d124b9216e494885a915f201c46a48039006241243cc80710f121d640188ae90ab215449588749017202c431525f9256215292ec63f0a460f9a92dc3d10c7a0f92150c3ad054122fe1e883e49017202c45f505d90aa24ac42e48779f4e413c178905c90a724a4429485f90ee249442f525991ee495e48a881aa4ab04e409e802aa4a704ec09b802a878b0e9c1e2525181660ac406b524f80ba08e2926c887127624b21ddc39f0775492e02f80610055473e3e387c304da0a928ccc4ed09fe46624e5c15502b210c24b4c969235211648ca4969888e11048cf420f83fa083a4a7c94f13ea255c15a89b6929f253c4e582b112d1446688c86c10d7a445a88cd1190d86473a548ca9124931274253849119692a465488cd109522a22548c49b093e121c548494f85660af44a7524780aa01640ec524580860f9a809c4ef09fe404a921c1ed0771) (ReplayFast.packedGroup 6 0x4fce1dd93f182fe4fbe41b889ca7a302d406a52e38d3602d497153698d164f6a43cc7f90d2920169e8826b078a06fc0e193cc82ab1fec96f41538fde4da2097c15302aa492a096c12f025a0b3c43c8804a79305241b893c8a5cb07d497253ed8cca4cfa9f5c441224d4fa639e87daa7cf10549f2c6a108cd1be637c87daa7c71fec1e253cf82ae4f3a9f0c05300c94f7e3428276a7bb1ddc1b353db81661a7497153d982920db40bf53d786e61f8c1dd469f83ba4f4c1b8869ea7ab02cc15880d4a7a716943f085e8a7a309ac3df87c306ce072c9cc481b856a206a9e7c26b279b4e643e58366a79705249e4c76506ad4f1e3fc85f4a78b18fc1f353c38fc64f061dd93bf8f2a4ef64878896a77702b40da86cea773010c1f153b7836a4e729dac85111554ece2db85f2a763494c19353af817211a29d6c4850bdd4eae3bc8582a753085418a53a7814a028401553a58b06160426885d28d3f1d940a483a10b4a1f840f085d711e623d444392c7121e0d5c1aa817d02fe1e543c9927100e619ec37380f1012e1a3c484885b10e6210413282cf0e621a7c42153a3895a0af49b1469990e6210416787310d32210a9d0c2b101664e729cfc04101554e761dd936d01a94e5e34e82b3272d4e6e05f939984d60a929cbd37312321b2a9cac68b0fbe16b40a58763082a1e549bd8568a7271e549c8c839126d4e3e0a7876706ad4e360a78568a71709dc13f5389817e4bfa9c3c051046d4bee97d85e8a70b07cc34a538382b216029c0c65f07f54dfe0a5859926fb1d8c2b4537b912624d29bcd2990d254b260f092c8a6ef058c3bc8580a6eb044c0be46cf86ae097415246c98d9e1eb4364537383be4dc63f383baa6df1ecc365536d903a22729b5c0bf05494da62e29350a6cf1fa41dd52c9a5c24b240bf5365817e1aa29b1c7e907764ab695685e8a6c3244c366535fa24611347ad535d88963d529adc17f259217a29acc76d0b014d5e34d83eb08d1246644f8918a6ab07dc2f9535383ee1a529a8c1f30be54d3e2f492ab122d4d3646288188d531aa4152534b8d660a929a4c8c508d14d1e32a9308a68b09749a1c09104fd4c469909310a68318f41f0533f81ae207c366532f915e229a991c7630acd4c362209064a5f71e5448788f4878f0e9c1e352f383e24b02978c04d009e0762976c1bd11fd4b8e06a86cb103f207c48c52d38d4e1202961c01900c524963b18924a57b02d406b52b18d4e1b72957d0350c6a40f294bc6a90545223e44788fca52b09741ab52718f2618bc3ca525184024c3217ec58d05f9490e1d692fa82f707840bd51f1a64247c2286c62f0a193e2e31b9282928718bc94b4941873e4aba49fd2b11f1524f61d4932e9277177c9914939888e4bca498c45925e10a6e1d2829a925f0e7c971492b87924bb2494c67d25a524962ec92bc8dbf071436f491f806a49c2108c1fd042124561ea92c291f71fac0d648f18c5a4a52166c2030599082e0fe820a877b0e7c1de4299874a0a62131c20104c5099e100826684d30804134426584020992211c3cd0845238e0f492508bd3175c2f4431587460c52112c1ff044908860ff8220844707fc111421f83fe087a20fc3cd083d0c5e1d1831686230e8c1884297874a0a5a106c1fd04190986100826085a3080c16848a1873e490a1dcc39f07710ede1cf83b6876b0e7c1da43dd87920f72265c3cf09950fbe1e583ee898f0f3c26344cf879e133a264c3cf099115962ec85648ad317642b444678bba119a417c8a1105d227e450889e911f228444748819142220240fc8a1103d06f647d81bc906f23ec41b48c391f6230a465c8fb1195224e47d88e2903b23ec40e482d91f620b2428c89310a1205e449881690f7224c43d400d91e20032476c8f111d9236e47888da902b23c440a48d791e2235a03dc91500f5244e48a891291932454464490f926224ba46fc93111bd22264988888908724ec42148099276202246ec93b11b9231649d88c4910f24ec443487d927621f20a8c90f02a1240e487891e91d7243c4754891921e2242442c90f110923a649288e89177249445d486f924a21ba408c9251021220e495888290db24ac4364841925221023ffc9290ffd233e49488ce8f7b250c3de4901927a1ef247fc9410f79211649f87bc908724e43de460592021812420c8ff0c0920fe4818604837b210c0de483b908206f2417c8450379203641f81bc901320ec0de4151905e054203dc80d00f50036404800c900b201400647ff8ffe0032109c1fd0c5e084a99ec0450a3e0f9a1aac3a106a90d5e1d083568acf17642b344658bba1192231c5dd08c511a62ee8468883b0f3420e4421879a108220dc3cd083513361e784cca027141c809436387520d8a1e3c1f9078d4c261029308a48b0f44922530f840e4c3a981c3a926054c2e1eb930aa5c307ac97052a98fd24aa2977c67d25dd4cee0fa92e6a5970f5496552cd87aa4b32967c6ff259d4ae61ea92b8a4eb0f2493a53398c664a42950c1f325414a4e0299292a58b0f5496243e587a20f92933c3d124cd01b61d6806c85470eb415142a9875a0aa2241c5e5090515ee2f0857a87c70f441f143e787a20f9a1f0c3d107c110ce1ea8432885b0f54216442b87aa10aa23ec5e508f911ee2f2847a89031794240432387560c8a193c3ab064d0ca61d5832886d3)) (q (ReplayFast.packedGroup 6 0x374c6ed814d1bea36643ec87c7074e0bcc6ec824d297d49de0299276a92714246fd4dd59bf61ae4a604dd386d60a14a648dd7292637ec6cc814d1bea18b438380352516212c48583a9075a53341a78dd3010209dc6fb8dd50cea1a1c35f8de70d1e110c21f94b6a99b1c1ca648dd7292637ec6cc814d1bea18b401a928b109a22444238873298e0ea41d382d106ea1bb40ba8ded1bde144c92294cd18dd53260a694931bf60ba4a5354b79bba37bc922c63f2489524e1b58d99029a37d43168707006a4a2c4268903021a1c0c35c8301295a37b427e8f8b1bed1c1e6cc814d1bea18b4a49823d041a21344818d5729920bd46fd86b905e2376c38387891bed524e6ab94c905ea0bc4a5b814d1bea524c6cc54c99bb236640a68df5049a1f643e383a7297f52fc6ea94c90dae2f5aa64c6bf1bed52fe12d814d9b320534a58c6331bed0536a588dfb297e0534a6454cd8a0e3772a64c3a70e4a1c7c65054bfa97e0536275814d0a0e4d046ee54bfa96237ec6cc814d006a4a2c42788a9104a531c08c811b297e532468c81712997376c17981431bb153262c287250122076c68483a9073a0eac1d683a718de307c6298371029204c46ed817f04f220c46e98dd505162022922c51d248952fe0a68d99006a37bc0b985ad1a320f74a5f46b98dce1ae46eb54c781e603c46f694ad1bad52c66cc814d006a4a2c42689032962375ca62c6e72983142438554b19b32053401a928b109a240c35c94ad1bda13f438554ad87520eac480c1090dfe0b8a3bec63d29311ae61d483ab0dc21b9417181091bd905366cc8d57295a0bc417b82eb1bb237ec6eb86370dce3754124820d109a240c0a68706866b20c40c0414d9b32355ca5682f71bf618dc1788dd9029a34646ea8249041a212c4378041072a37dc19a868b058a033405580831bce10fca5f43359b3237646ea8249041a212c48594af075a0e9c34786c11bd6307415a80e314e905366ab94ad072a37dca578d9905ee37ec31b82eb1bae0bc46ec836b1a120e74018933929625304423884f109a212c3c1877d10e62054481888512161a3c9a28dd504921ae401e86e70e1613ac19a830b02522404075888905a24f2c0a654ada95a375ca61c2ef05ce5282a60d4af1b324ce4a589378a95f19eca578dd2a95b36646fb86331bb61f3c3e383ad074e3754a5682f504b237ec3d094b70dce1e24613870704fa0abc48e94af12161a32a56cdd51b3237dc3198ddb007a0b1c1d483ad1bb20bec124820d1096242c142827d010252bc13b86871bce52b4349868f0f1a1b046f78deb033a4a6aa56c43f295920464088098a963116c22c8def1bba18f4a5854b79bee376c3e787c7074e52dc6fd54bf924e3772a5ecddb07623752a5dc32f29730464995870aa96f1e843c48bd8a96b189ca59c6bf0d1d52c622c933d1bb952be1d483ad0cea19e413b808d1bcd2046408884aa95b23546ee54ab9092200c425890b0c5a1afc34785ff0ccd52a601a811924d6083aa53c7c70faa1d72a52c65307f5528e37680f7099552863e387d50eb1527e945949d8e16526e481884ca93300fc45f54978c7e0f82a4ac6e70e15524e1258dd4a9231bcc985548f8f8e1f543aa54238d3a508a43cc4af10f14b4e25992d2a91b0e843b28842a9171f9c0f482bd273952269da820ea90f081c10282a28dfb1fcc33886d68df31bf437c54858eca1e52a05c02b264a502aa41c0350415520604b81dd02fd51fe31f9266a8fb1fe40fb84b50be951ee15282a704de08ac31154798d3a12ac15a86cca8ef07dc25a8878a8eb07242c153e581724f92a39c7c10fa21b5aa38c1630ef215faa37c7eb0e3a1d62a36c7f50eb102f605d80bd005551ae2e194698fea4d42a33d36d077951960a4876506a9518e25d8694878b0e3c1e253d183d6125c9e854618e6604d418a545f8b4a05faa2ec1f528b50efe0fa83bea8b70d241df539386e24e4aa2cc38902a9515e929802b05aa0c92a2ad2550a854a9e0408207254d514e0fa9451868e0efe1c483bea89f1534566544d827e1512a25c76325f547761c48284820f3e0c49c91dd08b2487a081c107020607625cbc5a10b4616245cb5449807e01a2a23c4d10a795116a2285a10b4a2ad2a22cb110b462afaa21c125034551062d085a30b362e2aa1fc389078950f6008801900d150ee1a387c3258150e61c692e4a86f055c1c081a2a86b07cc2e185f0a8671acc0658480a8630d5c9c6c889112d4d9e0f693668ecf1d9c9c6536983ba1f7c04b9368a85f496406a542d84d60d9a971c7e503d64b8aa15c4d10a8150663599418a8530a840e88328a84f1ff42f954258ec61e52a11c2b50d95503ea07817ca84300f4032541f826e0c82440c13f0a851ef644087bca5f71f8497d541da64a0a9aa0dc3d707aa15f2a0cc0cb054d505e41788cca82b05740ec541383962412a08c34125821f043e19406a7234e440bf540f906e22329c9c1490eca4e4c0bf540da7221e4aa05c26d054904ae1d0888710120d5409582c7064950260e58580a80b089c15182a10fa25012a03c227054e50160e88326900b0df4402414d813a05340398356a80709ac9a5c0cb2695500640b88aaa7ff003443153c783e64f1a9fec03d25e200aa9fdc03f07c54fe60ac85b903514d8e0f69362a7ef058c1b252bba576447a9fac8df11e9) (ReplayFast.packedGroup 6 0x5349468f13047e53d41748e3c9e27141c786803907520eac1078847109e233c41281190236059ca8182e31e261b84a7ec55109954a3601c94ad07520eac28794fd041e213c426882512061c2c37082e301d64a34a8154fd829a07fc11f94fd123d541e1ca8302aa0b00ec6ec55038026008405554f5a9ea0532a67c3dd250a1a3a031c3a907563634a678d632a060b8c009801b0696018aa81d4ad1b02533c6b182e91b2a13e40a683ad074e1864a798d590a56356c11f8289174e307c5338671057a30faa67c32b299e0c0c1d483ab29ef1bd417194dd8026006c03254cfa95a0bb40a682411b0200e46ca84f90dca52741074eed800e087a6b2d4f90072530ca56814d019a540c1208eed1b0234446b28d9509f21b94107884f109a212c6ad88a9120621bc1ee870d299e09e46ac8d9105121a2c16154cf86560c0a6b2d4ad1b02053412080cd00720bb41078d65109e212c454886f09de0f746ad94f71ab253146ba843f1b213bb60a69503048253e401c820f109e213445489032a0a3bb42838f0d029a00e412094cf041d3c3607594dc9ddb49d4071850f295a1c2c3728eed08963c32a82c14d00720904107884f104a52b469c80f309f61c1aa81d4f90072530ca6894ad2a06541469c8d111a4254241748d4caa0b5414071950708163992a83c039295a0ba4a838f092a123caaa83c1d30f8e07143ea82590a8214ac34a9506aa1353fc10755078a0e2fb42a68bf0aa0b038c2058d7aaa07053411f8d5b029a08fca818e3d05d2384aa81c14d047e00e4a56928b29fb53fc71554f9a98652b40a68d271d1e35a401a94f929fa53fc1079501847e3852a7fc6e509fa5272a7ec0cd006a053475382e905da39747388241041e212c43780e31c2a3a2c1d88ea10d820b12a7cc035295a3a3c079814d07520eac70a823f041e213c41294f91c020204a79861905c6004c055816709e6046a941c4fd0dca4a0aa7cc14d1c2a08fc01a94ad1d1e083c426890304ba53e4a7dc4fd0dca1c2aa7ccea705da09f2a7bc28907620afaa7ac23f0482384aa79c3a9075a3b02a68c40f29a153c60718f00a9a30534121820d1092200c75094d1029a191c1218666a9df033403254ed9c0253ae1448e14928719ec4a154e98abe1082a73c20d29cb4a643475265813a16649324d1b9a36531469854e38d7e199aa70c2b50d1d1af615a82bd15b508d63799300829b053411a86bca9bf186413b54dd81e63c4e1d483ab295a0b8c37a8f129b4303c40798da1295a36ea11ac3ab075a095c11a4095812a1ffa6fdcf2f0a163c6a35ec14d1bf61af2a6dc8030ccd53661d483ab01fa0b8aa6bc2bd056a307aa6ac8a70dce240c38554d38de603fc28d9300a9a31afc70a54cd84ee09f2a64d4c504f91af6a6486bd1d353b0604082768d7b1af42008ec0a99701cc04c54c98d7a103c2048e7ea98f10fc94754c587520eb493fc687011a09da6fdc14d29320eb41d5860700a208ea6fbc67d083d37d615e82b5183937be53a8a6505662a226f5c611085d378e31494c49bbb22bc4594ddb88be033493f4d9991ae213a6abc00d109d211617182fe8d7b0eac1d686b98cbe017411d414d9bc637bc35c8deb029a113c6fb414d908a355c0a68ddd07ca21146ab814d1bba235435c8deb1bc61f3c3ec87c70c7a37d436a8df70f3e1af466a8de31bde21146ab87870f1a376a35cc14d1bba21146ab86b91bea346631e83e48d7336643168d19109a240c0a68ddd1bc637bc4228d5711aa37ec35c85010e1534666cc94c71a324ce46fb54c781c621146ab814d1bba01149fd81251bb301946eac019015505366f18def1baa378c6f788451aae0534a63850b1bb1531e6cc94bd807218e41ee88ab295f21449454de39bc637aca57840b1bb9376e6ed82f71bf552be42294931aad379e423884f109622b440a890b083e026424c868e9bc721146ab94af1bea52fc6ee8de70802378a6f3c053295e37d44228d57297e37740a68de70a0a37666fd82f505ee52f46ec4de7a95e37d432983f908d6379ca6388451aae145407f8d99297e377401c86392516213c45483dd08823464020819d0251531ea578df50ca6074c3ea85411bad52fe31e933ca96f01d44278815013952c6235831aa95f21146ab840f1bba524e022851f07c5342602283e2908b211468494929bdb15ac95c4dd780a60fea684c84509d6141ca4b8ddc908b531c6cc8035297e213c426882512060464a5894c91bf6532ca6694c7296e37bca5f884710e621344818d99006a213c412811b023252c4a648dfb1bee52bc425890b029a34241d4839d075a0db41b9868d0fce53446ec82e91bae0b3437686eb0dd204c46f683150a2621fc60a869d10895346a6394bf1b3200d4a67c84f104a1c1aa66d4c7296e37bca5f884710e621344818d99006a213c412811b023252c4a648dfb1bee52bc0b3884b121605341d483ab299a376c1b6817106e60b4468c86931bae491437a8ddd05c6112c0098021253637aaa66c14d05e60bb46ec8dd7065e0b3aa64c6b90e1552c6a588d98a97f366401a94b1251552de6cc81fd296e37ec48f94b71bf61ae442689030a1a37daa5bcd99006a374c6ee8639296e213c94554b79b3218e401a88a907ba375622a8df69ba718fca4c4707828604620a6cd99029a37d43168707006a4a2c42689031baa))) (q (q (ReplayFast.packedGroup 6 0x97e13c94ec81eb349c13c8e0100c639046b480f106d605340ff83ad074e099c12f80f5066a307c1798ea7072a0e5c48f8ea116a2310442381df0f0e21cc130433584f23804a75814c84bf09e47008d69029a0eac1d6850904bd099e13c8e011ad205341d583ad0dce097e75382f31cba3854183814305122b5a07acd69029a0eac72e830704bd012603b885700c603d40248d1084bf050c57540498a0e018c68f80491a3618e401c814d04be3c4c107425f909e22a41ee821b887e351a024c0f11a0a18e401c83c90a0e0124690816b85e6086c6a64049829a07fc1d4839d07560eb41d383070482313c6058c53041e0d44144829304be0e541cb884f001a2d6c632804903be4f5c404889481eb03d443880f502d6141c13385051b29099e31c8039029a0bcc9458d631b22356c4238307048219ec144885b10a63bb4132426383be4fca0b5c2790a0e356207ac27901ea356413c8dfd01e218e401c928b109e2134412890302325254707814305e637fa07ac16b01ea103c7298e11029a0eb4131416b81ea18e401c814d02d603c41338243041e213c42688251206046c0b3840d292a0a56a78950484cf03d40b5821b1e5603d40a683ad1c7a098e17f823f051209645d34261859e0b44183835102fe4fbc497421b8c7205340ff891f04331b9ca4e416b8c7200e41e4836b029a07fc1d4839d075a341c6ca86e7251636446ad884f109a214433d82891152240c41f8c15072a0f74386864b0c920d441a98b5108aa1e0c421833481eb03d40b586390072247207ac0f50c7200e47248d7501e23b8c945884f104a22a408d83dd02ce112c767816f81c6541207ac0f502d739540a683ab075a38dc1448c0b05e60c1c73640f58c7200e407a8d5f022a211c42788cf11520f7422a8d8703421e742e8855d0ad6360403dc0f700f5045631c8039251503d631c803903a61f1c0e287d505e64a2c423884f119e209445483dd08aa03d40d0879d0ba2174c20784010aba15ac34a8541022a394c723865307610456078811900f6050c73340f5829a0eac1d68e4f1cd20c1c60582891c5d01ee37684cc80ef018c03b8e7105f20c043a8840f1cf101de42b806300f6349c68f8d11007218e49458847109e213442588251152242c17c8d4710e6216c68280771a3610fc05bc50707b901ee42b806300f635a401a814d05f20c047508633251621244018e15047e1d4474d864729c501de448832b01e205341ce834f0cf6045416882cd04c6099c3c287810dd20c341448295052601dc47f80b7037a076c07a411581e205341ce834f0cf6098c13382d106ee0de4166868d052a0a4c03b86e90dd61f9c0b7830d25d901ee17c830100f6357c08a815184ba09f208ac0390c724a2c42788a91bfa141ca6283dd1c9210fc72a407b807218e4945884b1216211c439885b00f6141c08a8d59298a53cc6ba8d910cea356c21f94b30ea2363208ac34f022a098c130860300160b4208acd65029903d61a7889106ea07943f183bd113a22540de884301ea01dc3b18150816f0ea41d3811506e62bba03dc639007235446cd928b01e20f240a681ff073a0eac1d683a7108e213c41288a902360f740b7816b178a0db46298c1f061a0b2c10d821910821ffc33a8417016e53cc03d8d0b10752f160a683a907560eb45e24d9b829a0ea41d583ad069e2f166278c15042e0d2c5e24d51829a0ea41d68d511ab20d3c60a8d658512356a6a8c639007253146ba8d91123b4a2c21f884f11520f72438c5071abd215e6d48d15081610046db8daf104f00ec93b428f829a0e74147829125d90ec623583f485bb2d64628836d1899087e1108601059d018e1d483ab295a018c6b28da91a2a36ec10f8dcd05de1bd417482ed1aa20b8c6d18da51e1a13ec009801b05ba366c4138d9f029a0ea41d683a705120ec46088c1f169a0dc43948c26904f029c03242dd806e0ea41d394c529e636cc6e48d9f0cea10fc1d883dd11562294413890b02361a4c1b8872518dd087e0318d651a2a52b46dd8da9043e53646a882dd1b36531413c8db31b4a3724941843f124222a493a42dd80c652b46dd86e51aca34546d484f9043e0ea41d582e301d6006c38584f90dca0f240a681ff1236240c42d88cf09961334298855d05ba4ae46d994c312510b760a681ff0cea184430283fb0c9a36ba10fc21f1b910afe1d483ad074e30741b78c12843f1864a798d9b295a36ec27c86e5029a19ec10f800b1b4235441758da50f121c3448d885b2986099210fc61929e6366c33d94ad1b7613e4372821f1aa20bac6d287890e1a53dc48e88d712161334a6892dc843f1864a568dbb09f21b9415f8921043e1c3215fc6e529e9087e30c94f31b360b7430f94ad1b7608240a687890f0e36946df82e50342368c6cf8289057e00ec10f42bfa9e6366c33d86e500de0994a7a8862843f0534a798d9b0512091401b84f90dca00ac02380ab29ea033442b8871043e52ec15f54f792421c12a7ac4fb11ae22a4266927529a3157421f92b91b65530e1448d9ea51b214c1114d6580c636a43188dc880c752b40a680630c7218dc7478ea705d20bbc72e8d69048200d47869483109e2094383c4f30e0d018e1d483ab29a2530ca7c8d6500c64a34a7b8d4ca51b53e4a6194d11aca018c68894ad1a7200e4a84814d1e2708fc68e406380c6) (ReplayFast.packedGroup 6 0x157c3334d558a3e103c74483cd1d492e1e0bb8561098600c46d7862d03fa388c71d9339079b111c33c80750ac62e1c275851f0a420f3241dc03111e1130e2b08177098602446e8883b0509346e0cf85ca89871f4c38187c50ea90f361e68847109e22a46d28e931d56130c3728840970f177c2f0884f10962054485809d0d26059c3bd85cc93f31104752483b833e177c2f085211b21158e28a8d1a8ac305dc6bc85610ac635b42018dae8ac7158c33ac7d70f8a177c2f28dbe8ac735fc21d84610bbe178c2f28cb1196a14cc6c285470a2232ba2b0cd871ae505de0bb8db68abf178c2f286470c8a37a49938eb0898b505c23344c38bc6179432386451bc24c9c74144198ac6158497643ed80a201a20bbcdaf02ee20ec46a8b870abe3a6422080331b5e18ac2708f0700ea0f342f185e10bca164c65c8cbb195e27e41ee84c3098a106445187ff1082011c1f68dcc8b2713842778f068abf2e1c3e6855f0c5619d427f8d548a2f177c2f085930a2d35562708ddb1e2119d627a86748abf111427080910f9a177c0e381cf0bc23a4c2af8675199616742cf8ccf16ee0e6c0d44b8789c23b5c76e8e8909ea115c3e687c50bbe178465d8cbd0b1616346608d4d16e520ee2708091038e073c2f08d8b1af206946c2855f107613b45c3483b9af2362c2708d850abe11143e686750bbe178428bc59f199505de6d7883b1b1635e403a844509d637fc4678d550c5a00c46fe884f102a22a404e83dd02ee35b46b3851705da36146f38d609bff211c6aa8dfd8c5a4a426f3c55f00f5376e22d803307ba228c45588a5115a205c4858dda9b9b190c96b8ebe9077146c29184eb1b9a37747498e891d32157c33c883b117a22bc03d82ef1c8937762078dae9bb701d433c842100ea49926e6cdaf1dce3c7c7888ea50882157c315803307ba228c467807b05de395a6d7cdaf1ba636da68fd2450bbe071c0e785e111aa347a6afc6e51abe49ca6d7cdaf1d3d372607184b89b7f1b5c25b4dbb8c1252626dbc7c50fa61d52403c807114d36be6c384011d89369622083dc9b4318642744cf3994233cc1598c409b37177c2f085c89b2b17842f2808d0d0e10ca6c8c79d0b99361e2f185e51a1536061cc87a09af7122424a8b0e9aeb2c142508b169ad34cb41ee4d47857a351a6b2c5e30bc234426b1c03929120f726afd32b0e19356609281a69aa31f5c3e286d69a9b0e6c3d24d478fce1a6c0f484991a7b34e41de43b78fce0eda69cd361113534961448222920f240c4834d1b8bc6178468d44e18de6138268fc1a30b95346e07f84e29a230f5c9674d0b80a60fda683c5ad094a025c0ee87df06e60af49db93f29a0b1de40b1836698cb0dcc1b88aee989f1f8c3b193c0978b19e431894ce8dd71bac3b282d096b7081412d4ad780ba4e0248ec383260522463f9875c90e318a4a6048558096088a41fc637293d20ee03a844529d1204e03a86791bcd1e1632983f88237046c3c1c82310251e0693693388d3337742634675898216142bd855f088a32ea325c17124da4a2a324c687086114364289338883f0e6c14244178cf2111c1ba83791bb61a3a1d8c287073b09fc142837f04ed0de603a844701310dde2e485d302b2160a1bac0750cf20dd214ac1fd05290dd6223841e866b4f2c3f1938d07710b069529338852b366448f428f8e4e1e82130c7452899097e304860708d60fe4110c019085d03d607b82d104424a2a004c0091a3d01de11f820e8013002417b8d2480130bd401c86392516211c42d8873109e22a403b80f504be346c4568853029a3484183824100120b3c30186010dc21bb41128d39000e0982004c14d0016002407b82251a7217fc3798261a616157410d842084bf0d3c9778d3109fe13bc69e8d390de605ae2b5930a81eb00e431c928b108e21cc42788a900ee05341d483ab01ea0d3c62782f5060e348207ac0390c720f7410d8d1a80ef13ac28d852107ba34e469e86ed01ee10f4168834f1a350126031804900ee1c9418040778092018c03b872505fd01de42b8077009213ac03180f51a3e05ac68840f590ae01dc024806304f218e401c83c909d605340ff81d30faa0bcc07a8d5f1ab236446ca867b0dce4a2c423884f108222a4321864d07ba35bc225843f1af635d4041846b085a50ac1fa40f585e618e401c84eb01ea03c410c8f2f2516213c41288a902360f740b3844b0529086631c803904324a2a07ac639007213ac0a681ff1caa396448f94ff109e393445483dd08aa112c21f8e4f1c9639242b592cd08d610047234077809213ac42b8063029a39046938d6900ee0c1c186830f1cba03d419a8ea104be00d40318e4101e2349c13c8e012516213c412811b0232076c425886f109a240c42388730cf60dac686814d03fe0e741d683a70dce0b44386850d06a20d4c3c1826102fe385414789b5106208fc34c82c0866b18dc12fc2f31d4d03d66b4803501ea4a2c3198ea081eb39c47208d6901e200d42758847109e233c412811b023205d474a830101e213ac2898e8f0dda53f203bc14d2a0203c401a82671d4e01dc738820b01e213ac423884f10e62094167811b0dda05d474785131d2901de01a80f1029a097c10f404990ae01dc02480f484cf18dc373820f059e08864398846843f087c423820f0bfa17e416788550441087e4298873043d)) (q (ReplayFast.packedGroup 6 0x16602c955caaeb07b40f081e7156508b61169456aae71a0413b4b5396a62daaab8d355096d55be32b83f4aadb32b45b6837118e555ae5968aff05662b8aa2ad41128a955a64f3848713c90b7e104862305be4e9aab3caff03b62daaa86c20704fd51eea3d950d092a12846444b5397320acc5a955658b5a1664665555d8fb21f2c3eb87c32ab9558e33f842eaac301fc03e81d8aabf015c1fc555da60e08eaaadc1c90649325e64b849b091e322264bcc97090e3242aacc9f313ca12244f35557804204a2aaac1cb06d154fe0e0953ea49b4934a425553868e0f02aa8c38d25d5553e2e08dd0aa9b1774a4653db8b4605ea1c0c38105b64f6aa14c207040a0824a14554b86920f1aaa4c64f0ce5551e00e83f8aa8b0e2c9755543838215029fbc2db27ed55061928323027608daa9fc1d101d154f61a5953b8e4a51b2a9cc71f0eb154de1698364aa6b081410483229b031f2c3e18d80aa6752343b28371125a1e4aa07d26b06e20524a0755318e4a1d626f4c6af1bd154be16d8364aa5b0d2c38a946caa57055c48e5527867a089ca935529808204a2a93c2d7064554963e187d106961c543ab55238a8214f409e83f8a8230f5c1e9853c86830d04a0882270dbd4b061a392c0aa430b5c192551f807601a2a8ec207040a4f62444c5830392151241ec8891079546e8d691a30806465aa8bd517210608fc864551990da2122a8bc24b048e408a22ec5a707b61172a61c7c30fa2530a9fcc34b27f14d369a680d0aa2b0b4c94050f9a1f20a248665461a46a092c8435319a63217a23dec3a30e661ef4a305513837e15faa88c33d04b54ab63f492ad114133a62a78ce8aa1f00e41ee550d8922325aa85c4b126a5542608281d8aa0347dc7b3c40923ad25a64b48f6d1eca10fc7b354fd850e53e6161886d10920832a7bc64d07dd53d621f892aa9e700e40188f76a9e30a2486554ed827e0c9aa75c347078d53a601c820ea51b4a3442354e78e4e190242ac64d10a9536631d8302a9a3077ca67c373125d530e3908754a4fb237c44b442182964e44a124183a4fa10820c0c181035e060aa60c4850d290a3e3e587c3051d52ee28794bca9670fe406382a0a9570d6417f549f82b6492aa48c24f048a40925ebc05904712ef65698bd7065e2ef283ec03f00c93d368358f4d088241f29ead3d520d611347a6508b98061564569409b813641f4835843d2115522602e8236a8f732642478ca8a8cb1afc8f5545f85da1902a26c7c30fa21d72a25c25503b141768469073080641aa111d05d044550be1449250a82f50bc3609416a85f42343619084a84f100483754178d7e420a9e9c01127a550562009050a817100483853f98f861f44391866f0ead4fce3e187d10e461d620fac1f5258141e63e187d10ea9419e236831a8b9b20541bc409f89d6173204dc09b20ce110c831409b887e115483c4003813e000c04d53e780a61e129edc15706c94f6605f82a091ef23dc48986c48d6b0a7c35a53d7a7ae418c2238f44a7af116421f8f46a7ab112c2298f44a7a7006403253cfa3f648942208f9ca79707bc0d153c180a60fe29dbc0f11af1388e2558e22a74718cca7340f58dda03d23c0c0310f010b0601882c0902710e440953a1a90e502a9ced2f928f54e5e15a93daa70307a49ce53698c521c2a004c0630011241e01b89068c9700c43254bc5887e2f129b0c24b29554d5e2c5944aa5c71264971532d83c2517a995c4a526d14c9e3f39396a60707a49d04ddb83d6376a96ec031041d4b5e01a820e9b4b00cc6d252d381724f9a967c385279d4a6e0f493d4a52312449ab527783d64e8a936c7fb258108b609d822c8a2f16a428b526b86e25192932c1df27ad42f60f993f8927707849e949318fde24ea1e4c3c9126124a61008928923f07f448f48a18fd22282789c51b29213c4606092d29e1b06fc0e580e89ddb191432390bc9abf13f46af4ed780e63b3e33d8264910315ac218455f8c5600e42af43c58e8a22020f8c1f107893a7e2de8e9e9d8b0e14682c26b1a093a7e2688e789d1f008400980e5033202aa73cc1590afd39b602d83f69ccf195c1fc4e5980ae076272bce570952129c24d8a889caf395c554849d150d395e255849f19a108b611683269c9b02d424b84649c9339246788557165d39262a985591639391e32382228013002469349858bca03040ec4983930626143114e3b83be07a40f28a309c4702d4702c89d1bff207406b4de98d56188a6f3c7cb1209376e15a80b3095a50bc97049418fd225026e8c1f9284d37360458573086136fe3f587549b6f1784a0a4d9b8e4a1d6a367c14703961b3a6c2c1e102f935fe0ef93d89abf00d46af4d798dce0b3a6b9c58b1621359e02880648ceb102433a4d6189162fa26aacd1f09c3138428385091d5513862798d1f09d613842838e929a3f13ac9fd4561a4d6158233acd8708223adc33186749a37532c7024b878076020494d49f9841e213c412870781e61c1a483c4fb1b49172e601848f17d5158601a81188abf093410744c384020a2449443cd8e16241c33341778a26138204ec09d1b2a4d0a04ecdaf0bbe17840bb8561098607f43168031170e20ec42788151aaa0f34773855f0b961f343e280751b361e840b3809d1a3e27e22afc5df0bc2346a1e6cdaf03fa18b4018883b1092200c12586bf079a) (q (ReplayFast.packedGroup 6 0x17cab15d48700564c9402882a6a15708fc12490aaac5308141544067802a0074033562783d257aa02bc05707ed58960f483baac4707a43f38e230775551e30b9546ac43184caaf46f586060be437a82e2ac3f019c02680530901587624c948aac37014c0335591a286449427d8fcca797070c0e580a72796564409180bcac331a0c215561785721a6c24886ccac2b171c3d356138f7e1f243aa5611a232444ab07c71f072e1e9ab06c66d0cd21da233ac6751b5d582e3fa8694823b00fc1f64117823a001408b56098ca619ca6abcd57041552d633c94b4968b105434d87df0d1616543b186c5122e224c4658569036a119a599cb33168a0acc59c560781e603c48ad4b3786de2cda8d7c3d3235d5766aec95c897832ce45ec8371178156161b78b9c96c72d8cac256058fca1f8465655d9abb20ae45b58cab0b32329aaecccff1a0616645cc55c997fa30142cc8b42a69f4d3caec551ba32e103c8d651a5aa3657248ce83ff2349357e31b8d5ea50718bc941532b856a4caa35ac6810d6918ae31c862aabc30674af055ab83c656aaa90c73f2a41549e39f9526a7ef1de49fb53af8d424ebab01c63325b90e063b98380a9db1d14a7654898cbe522220cc5d9083113162ee84c4a7db12ac9f6412d826204b2affc4711ccd4ed615c82b3174546be32b86229f0f4ed499c4f819f023db67c3844b08a610e47b74f699eda3da422584531ec93da67b48459232d3db68d7919f089a3db2afac013003601a2af1d5e30a0a141c7e7485981c60a12128c25110b222625e1cbc31675545e6498c7906da2dea5e1cbc306da2f2a7c3cf87087611348f04f879eee10d47c351d3aa2e474c20491e8aa2f103c2009200a493545cafa4ce1abfe4924670848f196d580600a801d00d14c860298e66a3e31004207840b240140568f893210a0e13bc80a4ce999d233baaffd24919c23342afec2ab18653386924849b090e3382afdc1c90afd229647488a4abf3165c2d18cec9e8f305460f836d16a135867a484351e8d2f6e2288457223d172e2e58bdb09423582afbc2ab057230faafad0372276090c84b55f386da31daaf8c26b2b4533a66748b1b2bb7151c5914ce98aaa33a29a7d5db05560ae462346cb8fca4d3c36555d9abb22f52af7cad3158a0acc56055c1ab82570aaf6c54b17f123de3f288f70bd11ad632c86b497672b1c5e5832f17652f6e5f0849517b557ae9b895c1923257026fbc0791bed21865d38bcf05662fca318c90310c10c661818319060118ae318862b211957a631686330c7247daaf3c43521855796842843f20ed4abe95786370c7244a2386c6e70e19578e89485091f89578602085152b01577e372870cabbb0abc56d55db99520abc61155d998060acc5d5428f8f961f0c3d0828f0e2e4c5aaebd5d70936129c50255d79406127451555d58d564ae4abd55d38e3e36fa99ac2092669568637f95a0aba318c496855cf8f961f0c1cb871f0f415736ae6912f08024492ae6c409081e446aadfc43908964472ab3d5672b7e44941ff912eaacf447c8968403227532166429566ab7b56f424e84a7192134e63f38d3926e52e0e5c1849d09222dc25c1cb7b090e2e0aae5c58d19755726a8d840d080e464aab3d5752acd571e0f681e5131157160a5858d1b09570e3f383bcab831f9c36555bf880e103488d4c6b98d60cbc59640fd81fa04a2adecc93093632a28e1c91926e146eeac08700a36f46ec2248437236d46ee8e18435237556ee13680a104fd3216aba81e503be2aea5b1cc8506de0dcc5b14c85990a0db45cd55b984d6055c1c28366ab6f09ac1bf827c911f24ec44793c8aaef0574abb4845908a0c0a95fc39b257d56a62d085e8a6b719fc236842a984f56a415e8c269f0716ec3cf493983d64d6a083cf83020e24e422d845723c156d62dc9350a6b7025c2d1935aab67081c13d422580960892ad8d27f04fd4dd61bf828494e704940d54a518b564dd2527ca4f14a20dc453955af8d165212926d24d279156b60e085f2a70716e49c155a7807602aa879d0f30512431a527c36f06e6293aa6bd4d72b4e327aad5c1e503b62942ad4cc270562312aad3c2b1187d569653b8a990566299aad1c37f06cd542612d80512b3529e653c8a7ca66b542401540598fb21f5c02c93350475568608484e6ab3f16dc3cf55538712554aacbd59704f921161bf8844aab70b4caad8364984f32b415a8c26ab3b0e5417d54f7809653daacdc03b00c9566600b802501552aa661982b1192529e653882b3155529a65548a7914d129b6acc8a6c95532aa415a82b119495666acc82bd2b352aa661082bd188929b65368aa894f329e41598aa0ab3332a41588c468d7b566435e8a3b056628d2acdc2b5184556665808a4905622b92536ca6d056629eaacbc0810155565600a8023015537560078dd4ab27029c8da5591872a047c0d148898f961f444444b21962a0fac590558f81c609faac6c397050954263ec87d7020254228dac39505093dae8da8f6b08b24672a4fc15f293d562e0fb80c1096203a2ac4c7e707710ca619282530651561e1048105249556165b58c7106e232aaac1c36f16bd560607f8128862304c418851cba3961afc8e4557f856631229abc68b26ad55deabb8582aafb1a2c97d557b818211f2abccb670d162dbaabbc58109ae174a26fc4df0e01) (ReplayFast.packedGroup 6 0x134434783e1090a11fc50d83f1084e14dc09e83d70d1e175c500840b19be24140e180c100ce19cc6f38e1680cf34342ea87f30ce21f6c033969c9bcf51445364cdf8f861a9caa482590eb1336e3298dd69437176c2eb8a1b084e0f5c2429695198a375c24e86110c261abcb4d8cfa884f04f42ed85d7090a109c50e8a1b19b61094b4a8cc508e6127467d8dd70c265a6a66dc427027a121466f85830396336c4824cdf890a176c2eb84270f965a924c4c1c903a2379c2c14427827a121426984270fa21f2c23994750a81109e24284d307e20f4c09e868f0bae31a40e88905084e15c4b4e8015131222fc2928557142d109e34784270a7752645004427890a134c634853b0baa074c3ed813d03a22414213813907e60fc41e98cdf005617540e987db0d1e1fcc33980611cad337e3f995d698d31ce42a04b27839611d42c144d38a7e14f40e887d1090104f666f93bf0d1e52642eb8cdf0bb2102c26985db19ea1ce45938541027a49bc6348a010a5600f4032806928a60964653832f1cbd4efe2ec85d72d59337e66f8a8f8bb6176454787f919ee12746614a8f8bb2176c2429353151d4c2eb0587392a85337e24284d319be15040e0960aa5674efc1dc4cdf890a1f049a987d10bb2337a011c0230c45337e36d8aa6951f2a7424f8cc292c71fbcb2144d389a61fd44b14a0188224c2a4b1c4d319be12141eb868f0bb217542ed93530d2a2a9c0e28a8f0d4e1bdc482848112c6127c6618a012565258e2ea86f707ae17642ed8963153a4ace29b83f125661f6a547c5dd0bb232cc24f8a8e954f5aac553849d15095aae24f84ab19995aa63fa9352a617102c74e4cdf890a070c34a87f919be17742ec849d095632cc0608a8499bf17742ec8cdf199a030424f8aa689a717742ec85d719ba2a94b5785d90bae176c67a96ab0a6e177466e83f107e628941eb868f2cee12144828ccb093a33fc269862308524c2c67684d50056102ca4c8ea308a600ec694530b89d60f6c98583e10a1235aa269c5d90bae332c2ed8cf50baa134c37d8ced07c20f6c3f996a8ad63141474e56af8bb2175c2ed8cf5144a177466e83d70d1e37a426996ad99da155c59356ab8bae17642ee8cdd090a5ab4b558480ad5b175c2ec85dd19ba2a960608aa5093e332ab55c6a72d21502623d847d0f965022a09c57b0afa1f2ca0953ab82c64eaab54cd0d0fb55a9e4b2849f14055a9648280c1153e127c6624cdb8bb6175c2ee8cdb0d4e33ec24e8cc4ad4710e475156a1889213e422684350a1e3b6c6998d772bc23b52b4fc88908f55a763b887750c45382e35389049be3382c6f882891c615a6e3f996550db95a660608480ad2f01141f356958bba176c2eb8cc519b6127424f8cfb1e222a7ab49c49f15255a46665849d19fd5a3e0458430ad1b1f442398544aaaf0044aab46518ca21cf43114d998a023a5a47cc7f50bdd235e2848d888cfb3664941442391ae248203cc5dd0bb201e433e84228d1f59dc347863d11f210447944e39907638e247cc63d0c4a181c20884051d86375c2ec85d7090a4fec47c8f0b0a22134478c844f0f0e332c66787ef0bdd23e627586e511f24a0ab37d6792cde16bab45c7f32c815a263fa9640ad0f006c094468f8d1e59da20ec5dd0bb21072b42c50f022d5a0628a930aa58b14540b545af8bb2175c2d752838bb2176c37284c68d1f102c34784111d39204e07089848d1f183c30686090c0e102c6868ea30d1e114c22784391a523a5c74380831bda4b1495c8e911026233c48d9283080a3a0401d847500a6375c055802b24aa03846db5283833a06846b592831ce5204e37285d90bb6204a347c40b0d1e1014740468f88161a3c7488ea31b565a0469480530cde547ab41c08300555a0637285d90bb64ce442388cf102713c4263468f88163a8c6d58d0d0c1e183431286070baa58d4029868f1ad600f407f802b00de59fc69480312672204c427884b1d0e2054485808d0132380c2559288acff5584070959a8d1f102c6d5868f123d59f6040802a8d1f102c6d580350a12212c485883f08163a8c31286030d1e1b0470b532f8bb2176c27c86e5265e24aa2d7c7870b5d4cbe99784c6acf701f40418904acf317742ec86790835107603a841cacef59dc2058ea8acef10443be8f2caceb13ac1f1567382e616c2264c5d90bb603cc2645671883a59be45688e6acdb03fc015566b8ff217bab34c05300d1599e37682ceaccb1fc41e0566389ea52f203bc63900ed59862d2837324ed597e3f285e8a55b07b4956565d8e221c6c6f4565b87561cec3ed56598e5a1f4418a9657842a0a9aad2c2b70fce5692324c08d0c9114e629c898480db12cc05f806d2ca70174b2956558cda19a43115247a48e08eab29c65f07f159463a08542a897512c03646f78df61bdc3ed564f847e215283ac40120e9593637886ef0fb5592e15b81e90926035ab24c11f02464c92b23c7f3253957161b995c4ac8b1fe425a929ca8f31cdc39a8622903f12ac3f388e3103e51e20f8c7f703e1519e0f49466ac8717042f756418e721d52407c379101e0dd2a33d46701ad58fe15e95c2ac7b12bc35387f90db958ee38e8dbeac73109c2414023804610c2b1bc0c125fd58d629c805b07f558ce39c8542ab4b1a7405993eca9af535cad256318cb61f6ab17cad7054e1accab7562d8fea))))) (q (q (q (ReplayFast.packedGroup 6 0x18b43be8dae813b350403a88d71d3200c40fe820f013a355408e86d51e4902763be809c8dab1b54347c031107d04764278d871d7e0f2c4ac868f001a012c33a8df304ae04724accd8b013a148c9a048d79a8200c431c820f109e22a446b859389d614142c98f2491af0f2478f473d8bbe17946e446f18bca3bd420783ff1b5e4f9c75f468f81e603c434746ef9b5e092c71946d58dce1b94347ce511aca3c1a2fdc4a12cbd17e607984fd099b1b9426645d5807200dc7d1415d82ba042a111c5d50bf617e411182648bab083c29d88470bfe216c132453ba51a083a26cc15903e616e40d344d38e7214f223bc7210e26188a0d4c1ef014e06a2239d3cb25fd109e28e949682c305849df43f380765a0a033c06712b25262033c06714024f9c6f3413da7221e4a033c959027a1f042399411090a0fcc21380670f8614ec23b95d70c46109448280c11cad11de3f9813c88e7176c1f985d7027a33143f9895c884f04f43fa813d0bb2175c3f9969087e71fd409e41b783ee17c2033c0670e3206da1ddd3bd077506de09e8067292e1f1c3e187bf0baa49a4500413d80ce121409e873d152a06dc37986ef07e6109c4c48540884f019c2ec85d70e2633b21f9c067036e1bcc54a85d5090a0fcc23984d2836f25642428a95036e11dc39e813d0baa175c2138015142e134426995d7256219c4b34447787ae0f541e9969e884f37a429d84272d3a188c212890503aa2c9c3ed41b7836e2a5439e813d00ce17642ea85d7090a289c6768a250a26134c1f889591bd2188c39c854103a2074c48286830fb506de39e85d90bae12140db8a950e7a04f403385d7090a11dca09940907ae1bcc268853707e2285c26c86d51209136603386ab235e2a9c3474477952a1cf409e80670baa175c26c81cb03aa11dc23a964d0daa1f242bf84d1142e343465e44d9884a2a5439e80670bae121426c8a690de21db446b8207040a280caeb96a7145a4d944e192ff134216b46f848d787aa019c46b862294d317540338a9519ce121426c842507aa1cf409e85d7254a188c31f8a6919be32f2952c73d027a175c5348a1699cf1bcc2bf81c9039a5a34b264a69952a1754268857f03920734b468a68952b019c09e873d0bb6175c3928ce6951f520c01a80f12549257624e8cfa8e7b4eb439e895d0b6a2a3a4aec73d027a176c242895d26a62a4a4aec5db027a1cf465c80cd2d251cf62428695038613640e2895d275a04f403385d5093e12ac54a930b292e27f44fd8cbf14021a9c31d873ca6174eb44ae8a95093e04f42ec8cba952b019c2428a9492bb4eb4033848512ba2a56289930a92bb04f403385d90baa121434a93530382070c0e28a9511ae2572a06c1c50d292a962ed8b7488f3058c3bc8364827b04f42758067292e379c66d8a00827b11e409e940d0bb2175c552540d827a070ca604479827a070c2428695027a07542ea806708f2593406085d7090a1b54593847b07aa5a9c4ac84269a1b0f5403384851a1a109a593c7c90a6e2c9a36ac0c103aa07442ea84850fb650341e983f100ce175c24296a72d3a18ec36a8e56a81b15142ba847a88f304f40e887d108f2150a635cc6b1951343631f8cdf99be3a5c2258f1c99ff16aca068a5099bf11242278ea2954f18fc1f380150c45136635783f1090104f609e85d9090a13649a99263154d13662ec85d7090a06de665849d24c633fa09ec4eb090a06dc482895907c204f426c43f3ac9a1bcca3a413d836e12144ac813d0896337a09ec48509020fcc1f88905084a0f5403385d50bae343409e86230e7a51d637781d30a8104f62eb8015027a280ca3b80649a1b0f54379856b0c4617bc5014cdf920a120427583e10baa343466f8e910a6e15d43ed4cdf8baa34342768e970ae229a639c87da89b33a8c27784ff1e1e15ac78e41b792b2019c24284d90de61f44a0886ab0d5e06dc311495980ce235e31f868f8c76280226cc7d109a615042398988836f1f442758485002a06dc1f384d926a64e1434a95950382150c2398f8089b31a9caeb41b78d4e175c09ec485140628149a984ab12b1019e24296770d1e104409e806714d217bc34a85b5038651d40db88d707c22414b5887d119bd06dea3a8067090a29a434a81c50386070409e85ef0b6a4d4c0db868f0baa257424f89fd13f613624aec95f12ba136629d873d0fa237a426c85408e7b5a743ed89050e7a1094311547580ce12145348695038206dc39c963327ce1d52a28c4d10a5129a63fa80668a77184c30b83f1084d06de03387f5090a019c2ee85db26a606dc546849f196106de033813d090a17bc2da93530bb606dcb498cb8836f019c2428695038604f42f785b5270a4d4c2fb868f2cee176ca2883e10a7611fc48286a714d206dcb5096a31d0d06de0db81b30bb632345ba8b0906e649949f78a50a8a3019c242813d0bde16dc9a985db1546127c66448d791ae14ea6c1c4eb2d2d235e27583e7008a140446b856b0a1213c46c153bf82ba00aa50dc50111ad14ee282850109e23a5c2b58e9080cf1a3c03394991bcd019e033868f0ca614ea033c0672781109e6f4847b090210940e896510c45019e213813d14361344347806707c2379e202840b1d01019e213813d1436136426883d70d1e59dc2eb83f100ce10942b583e10c46280c50b83db1b31019e50d8427027a) (ReplayFast.packedGroup 6 0x25422c909b04be114c8ac82bf1c8a116c8ae844722ae21942ae856b0ae2456c48a926925aa458c8a786e509e21a6418d84b7097243649b286fd21fe09141448ba68d33117c23591550c9a012c299869907dd21b622c8453012a45642239157063612dc25c90d90d6e033487f82891c2a217443682c3047e40fa48ac6d108da12da432c09508b2111c8ab864921b2116404a90ff207e0a2496d416b8dee05aa263c459012a131c8af47818a664552322c5712c311816833827e89af13c48b1425f88b2114c04a915908b64574223915709d6148428a916322b618bc37285cd22aa14cc87f825f098e426a12fc64d079e111c22c809522ae097c22f831b285e4362263c03d00a2095c034425f888e116404a91570c9a012c1f788b7116621944578e15098e43642ae86488447025422c844722ae114c8ac85cd22aa0afc722831b122a436487f82230ce61b4c36887db2cb64b5439c9347229e426c151824505122ea2111c073047a095c84d903f00960a240188222840343fc4328e14812b116c04a820127f6097c3be8fda84bf0f9428f863d23090806204809508a6111c22d820104be05748bc94931fad097e7e9949322d108068b994931fa9057612f846b117e003c0088deb07f1025622d844708a64fec04a801104020574275802f117e18fc30284d704be45fc745904489af13ac26b8e8b208118160178ea082bb22fc0ae851122ce45dc12f917082bb05748bc420184023a149fd87810a22025400884eb005e10247458e9484033a1431793fb0f0214441e5809509d6111c823904301e61b94299808d099640b4457877d040219ec302864520913a5692d91809d0b4fec3c0851d1cff1df4204918a8f03116ca4c863d0812461226bd1690a3a45b21efc46b07f102566dd949908a6111c31f863d012a45d48bf918b04be3a6204ad3fb0c7a114c223845b012a39fc1ef8511230a10240ae43df8c7a45c48c0825f1d0905768b9825f22d102561e893fb07be183c0ae802b008e18f42758453088e0254821904504be3a5204ac0f3079e00bc0fe891f0f020254423415da7f618f431f860709d600bc223845b09ae05748b88ea1a08645d4745c6e5107d057600d80eb021a10c42ae815d02720fec74a8e8b1d37462c74cc40922d93a56824840920813a2e48f8847119e13348c08e858812459a26bc51109ae10c48b94e7fa2f245bc44091769ce31bcc72ec56b09cd394611382a69c834db40694e33865e0accae04bd982920dc40bf44218b32108253ec01100764e2a52fca7d14be0af45ec4a7d85720aec53e4e1585123b5a700c56b1e2537ce2f193e89be312cc18d4de78df20b8a397c8870b4a1d940a493c906e25234a429271265a1cbc39892509b9302448da4dc38a5e22042954d058dca03cca5c41b186fe341206cc03d2cd9034e06981b101b135ee1d18131105d35d62509356962b35d45968b0d09162c526bacd7b1ae936a60e4836484c71f8c0a5859904c5362e05a961c8ad317a49fa85689af30db49b98149286135963fb95529aab0e246a0c7f706920f02693c7732a5d24e625189389a2b0e44b324d0d8fbe56ba0fac7fb03e9339e38f875a99bf1cec3ae4a95952a3e747bc844b1f212f8e4f289e1005525f64be897900551146228844f1eed06a61ca81a8970f03dcb334b278c5a0832553caa7261a41da553c43b089a418a54aca95089a116491b4a95a3f6114c8f64a6994d2113422c923294d347dc22991e88dab0aac36a4a2d8cd619bc311400980123452513ca27179630741578c92944f4ed4afe8be28de3112c3784a25889a116484242818c920a0250bc60707f528061039628931319c43f983450eb9257639d83248f074c5c36b42bf92ba26240318e411c2a0afc3c18e011d4205341d487d90f8e0eac1d68e9b0dae1afc60c8c0d069e0c1c7388e5d05e201224aec95d142e09645004a179d4236a431982bf04fa262402480631c82380433d8e150f06053472e8307041a211c17b885b10e63a9c132800b1af1280615f827d131201240318e411c2a1e0c0a683ab075a2e7c18382f11cb9262615f93428b9b11ac9f342bf9b52385415f8d2712ba17341d683a924fe3a1475084470cf20534b0188d7108e1afc42988ad1d3621541ba8e7f08be4f9a4aece15029a08fc6d445cd875a0ea493f8e851d420afc69384471c2a05341d583a70b9a0aac10b8c508b9b0eb41d4927f1d0a3a8415f8d27088e19e470a85cd056a36a446bc63329ca580a2e6c2bf1a4e0eb41d4927f1d0a3a846d496030062173442742bf9d420eb41d4927f1d0a19e404882791ce236a402482bf11ae38540a6823f1d4218cc106884b12160ea41d393a30d260acc3bd878d1d2a0674abc895986e231b215fce15029a36a411f82791ce23a84319820d1096242c1d683a924fe3a1433c8959057e1a4a4acc0911d4201241d683a924fe3a1446bc44308723a54745819d170d1e0e0a682891c011bc61ec893f089a11247cb46ef83ca07a452346d5865a085c84a459396e633042d28cbc813b02746e1411d8f06046204ec09d1b0e3afa04ec09d1b5e04742ef85e5080e12dc77a411d9aa2027608e8e99124e027208ec09d0bbe17946e486f0813b350404e8e990b263c7c22c94bc813b02743be86ee813b17842f288d71d32027476e8dbb0855027646b8e99013a)) (q (ReplayFast.packedGroup 6 0x26605b80990176038c494827f00a601a401e94491f3e2e84513804908820afa494cf9f17ad02de05b83bf013202dc4fc8f9f2bde15649a786bb8fea1d7205bc05312522a4c05d80e3016e3e1454980bb01c6014ca24840f1edd02de04c80b70d763e7c0299449174a2e843fb8bd78fea57bc5d6c559269d2e9615f8db310763b8c22c9360974350f44fc80bb01c6014caff8d870fb60d7414249f98cb61ce46eb435d8d0a0d7413b46bb9f3e02ec07180e700a652241f4944928b60cacaf7827b06d61aec5eb828913f11aee2428bad17421aec0f29589113a232c2ac8ba49757103c15f4ba588c62eac2588ba497af103c85749f9881e439205bd48900a6430483d8069289200f48ef900300ee18e442788a9016e21b622c922081335224029892901322a4c4fc485d90ba52444364a938176014c23583f90c2250f42174929805a01a204cd489017624a404c8a929253014ca24409981c624a403a80cd0882026440b88ab01c624a42208bd712563852494cf3f047e24a279fcf5104963cfa7cfc053017657fc25987f327ce1b5a7ccc5a10b362fd25e5cadf1747156461e40bb9746517405d4ba38fe61b6c35393208177014c05d80e100d22e8cb04860926ea29f25d1d6a929124d3c513849b24921564af740bb80a62e8c07480c107f2181c3088a27017652647c04ba380a6547a555cbcb05622e8a16fc323064e0b7ca9f471b8e360aec15c8a3a856f2aac15b8cac94ef0ae453b4ad3872a06aa519ca3315a53e5e39d946e9eef1fac3ae4f258fc2169492646418e461902643c2f105092d96ab68f2516ca0dcc6434f2586da5612151d4192ac60a8a78fc14b19990a8e18d82a29e0f1fd49c24ef584de09f276ec55519f528ce52482b716011c6e5198ac5057a2b4a315c13918d110a606284288c4f57a4315906b0c4e41a2388c7110e36188a361cedd0d86519276ed1e90d8247da75fc1f701d1327e54c8c9f17e53a9ea0c831a993f0adc64f4ea185760af45e74e99a232472a74ac7cb05453a16283850520352aa65548a8887fb196c39c83fc9ce3081c02983d3007659f2722c2890cf6391c003826494d329a47cc8a691c8a3e326fbc44b1bed3916534844b1ee9385670a82470496409a70ad08d047e43426fbc43923bd2f5e283850517ae37dc127824b10da3e7c17a90289bef2f5c8128fb521a60bd442e4bd7848a091c11f886d1f560bd48474ba9abee307c1578c9e968b2d1415682ab14ed2d1660f82b714cd2bee03a809895272a4c80f824720d12a4e125823f216927e64fc824b047e43024fcd07b048e40820b5c61902d524a61238f4a922b0adc1558a6487170e2c97e40bb818202ec21748b58dce0b4234cc3d3040a197c34c924e90db217480e824720b1217612590aa90170a14040827c8d8f355457d44298852241234cd5210c4518166fb880b125115ce3fa87390eb9131e05f82a6863f122c5a242558fea542a11bc4a52845088e3c789110d8d05ae1379242812b144c7384087812a116487f82232136021c0b5883b207d05ae043845908a602548ac844722ae211c42d8e1521b252c40b54223810e111c22c809522ae114c8ac83ef02d710248aa4087812a1164223915708a64564043909b08b645748af816b04461954048825704aa006404682370c0a0a9212ac459012a021c84d805104a9097e34185710861095622c809522be05ac7e880872136111c8ab845322b2095c22d915d0446195401782bf1c8a08dc11c831f0ad615cc12f915b098e095407381d8898f43fc7e8914f207e18cc12489f887df11acb2943cf8cda51e218fc649269610b212fc459012a111c8ab845b22ba114c8ac915f02d6021c84d8223057e39142b8857304be11b418f84bf0da6596a18fc655057e39142f585ed0fb6076418f825717ad097e2b985710caa0c6cab184bb09720a9436985ed248e1f6c18f81d884473f440e8805508de08043c2856b22aa456c06f84b90b6a16e429f853309e62e1404b8a92810f025422c816b1fa200bc229915908b64574223915703fe088c043846f040210bc18d856b0c224364b03915b2abe01cc1e79155009600344318ba88447116404a822322aa012c12f84c721b2111c8ab845b22ba1a1c046888122b6117c32690ff207e08fcb018847100214cc1f744c780e61164229809522b2111c8ab825f08da117c1119155009619341e581ff02d63f44017915f057e391422d915d21fe3854144886310ba22d4006925f07de03acb0388550a6215ac12284e9229e1d4c37b425f88b2114c04a915904464554223915706364364039804b079607fc0b58fd1005e457c15f8e4508b6457487f8e150512218c42e800d24be581c42a856b048a4d6cb0c92d5229d088e04a845922be114c8ac82bf1c8a116c8ae844722ae11ac3c2801900b610b42b981d90bda21b20b5c459012a457c2299159088e455c263909b122a05ac8aa846b0f0a00642164201810e11bc216416b812a116434c909b08b6116404a915d08a6456415f8e45088e455c12f85eb122a4d6c0b5915b0a66192486c82010856184430482228403012c3268459012a117c1f78201116d2ea670a90fe922b025422c845322b2116c8ae844722ae15ac8ad891508be11ac8aa864d009614cc1f788b710a24ce481f491588b2025422391570122219618d827e8d33) (ReplayFast.packedGroup 6 0x276c4b093e52b9e4e6c4df482187aa0f5c98e878113b64eac50c478183be052c0be45d58ec61f8c3c944d787a20f4c2ea882105d6135c8b1840122d9135e2ea882109ae1e0457a82eb07a20f5c4bb903f1ebe456c0188e8a92ef0f4c4bb84011ec211044ff497787a20f4c1ea9157080245923c0c2eb0f01241e39d946c8f031e041e983d507ae10048b2904122ce3d848b686390dca4ccc6d2478187a20f4c1eb878122b520862ea882090674e349354821a62a135c4c084d715ea154450945d589ae0bdc17982ed07a20f5c4bb85d50a6620cc81f8f5f1fa2453c01896070e0e050c41088cf099617f4a54824921fd20ce4bb84010bab0f441e983d522ca45548208fd31ec245442ea8639120e20cc383497787a20f4c1eb915b0802459a26bc3d709ae13bc283897705ee0bb47ec497789ae141427783d107ae4054175918289af0f441eb8977202a0bac1e883d709ae456a4bbc3d107ae0bdc1768fd109e6456a4abc1cf0fb5217e31c94e886471cec19142d181ee0d3c168885f25dd0d860ab8360929f176c2ec84ce926718e46b143c18fee0f02190c2d306460c843e48da891ef1cec4c448e18f921efc3ac48c98fd654e2112c64d044917163e487a0846f2f1c11b897713ed11ee39487a688c3067c2954237978e23244ca82370b86171211bc9e5119226542308ba113ea1a2c7d18091090a23244ca8aef13de165418f89b707aa487c20a89e713da12c44fa8957129e1f7c5cc823688c323244ca8aef13de27942ca81f307a60f542fa93c70f8627d423d868b2412279c9178461243d23261e988c911ee24cc4708f1113e924ce4f981e10fc227942d6831f136e0f541eb89e72ab217a447988f5118a4b1c48792d327ca27bc9d589d717b2111c5b548f7919227cc0f087e113ca16b40b3877b004a0f4400b83d507ae255c05584a3020e17a42e788f527564b1c65489d691c323244f981e10fc227942d681670ef60c7c4db83d107a60f541eb869d0d1612842fd88f711ea243c5b589d72756173c904840323e923264f2831f136e0f4c1ea83d712660dc44eb93ab1192279c4f689f5265627a44ab48c993de27942d6831f136e117c20a892511c22324ab492d2926727940b3802507a2005c1ea893313ea2f8c7c0947701552f8e18f89b713da279c05c89e50b5a059c012801707aa0f5c24284b512ae02ac0ee80971c2a10544f793ab1b66275a4f6c3d307aa1a9c257847a92670c7c4db83d307aa4cac4ab893313ce27a6258957a92670c7c4db868b0d3a1f7c2d683d507ae4e5424589ef2756275c68689351266232c48993af08121b1218fc3d107a60f541eb8b2918e20c7c7ea945d13ce26544fb8fab13ea1f7c80e8be313ae1d944f285ad0d164e54245924d13de24a412e89f31cce4dac2da888913d227b41ed83eb23ad2f8e80e8fd518e20c7ca2e89f71f5627d459489e7132a00a400f8025002e0f541eb93ab17c627ba80ecc71063e3f54a2e89f7132a0dc4adb89d697c74e545f14fd598e251745e3897798e21fbc0fb85f30b8217164f4855712ed0c7e638945d063e029c7d185c5178d0c7e638945d1faa27bc4fb8fab13ea2ca44f383d107a60f544f2868b082a0c7c8fe840323c13f566388fab27122ca457784b69f5731c4a2e9645178d3e8e1e883d5020e27927cfc2bb016a1a6c9f64f6f81222f627a8d25925c13d360df83c29e7f48bc8f38f27887e4842792c3d107ae1c942924e6787aa0f5ca0d857b03961f2c1524e1587a20f4c1ea8f7b08023dba6d9cca9106a495c0684ca9812e2f62653c2d305f5320e135827a98e3007c00b806495df16e45774bc793e6153457a89ec9733245c40e80d296d70dc4a424b298d660f4c1ea80cb09052bd639c941095df0564a0d47a981961ea2561c6070c2619a43c14abd89421a2c36546cf86de1d9436742d5a9560c0a04cd3d71e9901b604c806d05a92aae2d58b788d3352f48cb406d80d61fcc036929c85ab0b540354335894e223a16ac69901324f9c9a59419268e194c6eb833f25020b54738828507120dacac691b52a2a04fc12e89f904aa2aac19a82b90a82130455e8aff16d632ac63885570eca05249e48c9d111a50ac44995d90ace329a55ecabd0ab22acc5618aee957b15645814335866a2af457a855916612af62ac8abc95eb150426085a50ab22bd42a9876502924f2458d888d2856224c2b38b28866b32145968ca91a06320c5cc833306692aae845854109822aac5688bc7180a2d0c2ab8765279205245f8888d2856224c5fe95c90acd2aae5558d871586156456a4d878ab22ab2561cf250d82223a555c55915851a66029809900d602fc555924f067e026403580bf2c5e014c555924f027e594c9a58069007e547c940826f0d32517c1424c1d8ab22b1a555d4191cce0a9a2bac7db0aea2aaa5ebc37124992456391875a8133026403542ad922a30741568a7495571bdc2734a55955629525d0c7f926a10d6e79384591a8502ee1b79484813302ec0718f9f13f2026432993e72c1217346eb84b10c1218ec31e8ba1077e289c42c827f020e1d643df87eb06b62e96a1e827686b70e141ad93a50b9d2e8604c8f9f2c12182405d80e300a657fc6c3885904fe01a4a1e8a7d06ba0ea496a4a9380920afc05bc45908823b8a04cc0bb016e0262494c5a503c24bea05bc0e728b5))) (q (q (ReplayFast.packedGroup 6 0x5241b6839706020bec086832b0772227441b8178801b27343a289b306c2264c1b981df0ffa082441094cf113a20dc0068301021a07ec4d78383138216643c041fb8e8a26cc1b981df029205e60bc80912b6500364e68361132620843fe89c706fe26bc4418971001a0cfc4d6400d8e8a26cc0ef94cf112a221c9e4926b0eca052444b890f113a20dc44c887f06e61f9c4a281fb05920b2c0988799022218340bf879524e201cc76b925110c61cc4006821d06291e663a289b303be533c44e88370f31220e3a289b303be533c44e883704120bfc08687998c1a4c721b0c7fd04120d84195959c86c327341b089af0eca1d144d9836f0ffa271c3f38209072a1e64180812512e226f40f2892f112e243c3ca85a713711ff63a289b30e3e27343fe837306de264c1b089ae8ffb271c38f89cd0e061d144d987e7040e1ff44c98361072a26bc3cc87650f2224dc44f8821125e07a44a680a704f520863a289b3041208141958971065e0c8c4d647fd938e1c7c4e687030e8a26cc3f381df104227040a585990ec61ff2410c7451366077c4e3871f139a1c0c3f38383135e05243b2860d0ffb1ff409e43618412081c1c283608ffb0244a8647f18b464d8a3d5c15313851e6634589b88e8b0e24360c20704f918362d689b886c707842d288fd0fc217a449b820906e6183444e883706c6043417f87030baa1e4c4e08765070626ba306c373041218344d7838313821754381837f05f5183693294d1090a08241028b6b0d82271c36c86710646269419689ac8707058c306436386e616940f080252b8a36144d789c1028e1832194c209040e0e0c1b1413f83ee24c203fc01701820eac09f874506522614ac3807f01d11e5e3cc87ab0f2d1c6e0ed85a50286503a389c7c90f820dec7a683648d8b3a9c9ec4473802e11ca350c6b32ac5187e32a825726110e2e1a3838a8c37020c9cf4615802e1dcc3bb96548c1b0824103877906d115a62c1857d0eda174a2b2cf57223a116489a4535993e3a8453b8a5689af1f9c69e44c58e3628ca245c4a5091628fa232c0170e261c849ce44638e3e1722210c6e5293a53a220ac1eb095a4e5a1ebc88310910f5637284f9107d0c9e39d832687a71dbc1c3931287a31f243d14391a79e3e248f184471ef10df6ae786d6863f233c48d95de85fb02fc72842bb85764fb2014c2272a2100961b8931a802f2bd400b401fa0263fd427991ee802f007c29a8025143a51a400f8f25004a267430d86150c1a187c4c1801f00520f4400b83d7142604a408990131fea08de2768ff2804b007c79288dc803f2bd417e854d003e2bd42b282fc803f007c18f9477004a08dc1be4025804a005c2e180aa86fb2bd446382fc846f2bd417e8549063e51dc3fc89ed003e024401280170156059c0d081990b862bbc9c293e30d4220844af8485046e105405a83eb03d24d34232431f95ea135c17ec2fd046e0c7c1c882fd046e0c7c3f88981003e009400b92df01550c7e4c0831f05fa08dc00f809106fa0f4c0668463143a288c3f0899d03c216141ea83d713fe173c34593ab2726276a1e9c9812b32007a1bec2fd071208da18fc98105fa0c7c4df8237003e161401280170bee1ff44ff80ab090a51dca1c92df1442288c1b5837d0fbe1a2c34e89db07a6521448886c485fb187c306861b0c2a260c17e88df08410bf601483d1002e0f5c17e8a23098a28742e0856914250bf630d86150c1a187c4c182fd0ab2287217ec99d06e61f8c30d86150c1a187c4c181e5003e0bf4210c55714250bf64ce8091004a005c2da89ff01562864a3b82fd08410b4637682d091cb0304241417b8fc6519a00fc8e502f6007c2b248e58a9a05ea466c41123a91b363f382b30d99007e00f817a918f15244fe43d387a20f4c2078f669043281c2e1899a8d43267c2e188cc803f0f4c1ea84d713da51dc46e85c30b6a007c2a8896f130e25fc4a383eb082a025c7bd44d78fea23742e185c10b6a007c2a8898f12de26444c3868b118e10544bf8b292a1625cc9958946803f00a400f8025002e15444be417b95ea05ec4bb42fd8d1628820bdc17b05fa288c1b58585098a28742e187f50b6a26744ff8a190d42052c5048415272a249451088e528ee20e4a40896085fb0dac2c283d107aa0f5c3ce85c70b8216ec295899d143a28644ff810d03c2052c7b693190fd20e3411b417b91be267426b858507a60f544c482371042288c2e085bb143a28644ff82fd0fd228240bd89610182573c2414821858e0dcc1e883d70e4a14ac17d810d065620849f794d0931313149758a1c9303237c4bbca130c3e183430d86150aae260a46fc1250e4a4c5246ec5510a922602466c5491429231e1e983d507ae486c29991fc82f716ec50c814b0b0a025c251817b021a1ca498a46a19652542c4f689bf12c24cac51045698e3e04a480a44d789ae0a122b2c551131514d62a684c58c3e183430d86150ab2260a231ca2102aa258217ec14b03c20bf430f8029003e1834012861b0c2a005c4c1897d082a12242628973063e1fa42f4856911e61ecc46288dd08c614cc2b244c5882a0e9496986a10172231c26288df0a6a159217ec1e1029617641e883d70a9e27fc38e84890a56043417e831f046e26fc1a492d301723e5c4668d7b13a10bf6244841503c2052c3f485e902f623cc17e8097118a) (ReplayFast.packedGroup 6 0x17842f28517085510de3c185df0bca12dc21b47838fae1f1436b89d90bca17843c1842b13a6249c4eb8ee693b317942f087830856110c21e8d5113a6249c75247838f8a145c4e9878313ae3b9c21e8ea493af11542218e88886f10dc22784431da510de77384371dfd1e0e304861d0c32249c3c149d393a6352c2228ee693a7116c2218d348a2f18242f085e5259a10b493d85171d4a116c695451788aa115c6a543618bbe17841b08b8916f2163c5ca43618bbe178428b8361197927463e886fc8e271f443e186af0d560cee4e18758864b3194558836f156504d619d87132ab60c943df8134939f1fdc09a895c939b154c2ab8b0c938f168495649c38e461c543114473872a11ca4e0c0f309f6132a403c6350a1611543c38807125526be25689ae937f1c0c17f49bd88b6449a4ddc4a30b424d8a4dcc7390eb126deb2087bf1d3d26ce0f580d4935f0ad40f580b31c0926b61cb86c0935710047bf405b80b639624d4c1630ef20dfca9b49a78b4217ea4d2c4310d061e924cfc73b11910326064802a933b02a4051892493374da4a4d820c8c2b19b430a897f02c926663b687a0932b1f7c345942493271f443e18756932307f46ab498f8b6a17cc0e0942a9317168455e41ab873606aa4c4c655040a18ec3a692692c9a1a1431147118caa095c33946578cae58c200bc0170e21261e00b8ac29307005ca0e43cf802e0f3a0b5c01702d5036600b80d89303005c5164477802e11da1f9c01707e5008e00b802292ff005cb4e4651802e19423c1c0170f05058600b816092fb005cb154977802e58324b9c01728f125c600b964892df005c9d8496b802e59724b3c0172ca9259600b9334851f005c1474961802e527a097c017025d08b600b822c92bf005cac3495b802e37a24abc017274102f600b80bc92ab005c9ce4953802e515a4a8c017254d253600b92f89297005c9fe4949802e4e9a4a3c017262d251600b9242926f005c96c4769802e1da2498c01724c124be00b9252924b005c92a4911802e492a015c0170055188e00b862291bf16e46e846918f0e1a4246ec29f04fd231e01a88a18dce20fa3c2c209040a0cfc19145398a721e12441c7391121218e0e6895685931f8c16440bb8fc602ea366c69d0d99098e1b982628de3121437848398eda3e0a03bc03900ed20860f495a48ffb02d4b2546ef83da1bba3dec1e92c7d1eae3f4960488531aac214479980ce35f23a2c0671c511cce0338e8c8e63019c77c46cb80ce3bca32cc0671b7118360338d36892f019c77e449580ce3b42234c0671ddd119e0338f028833019c75a4415802e0a1c00693248407078498c412d840604b21e1d5d52d310e0e0ed8a5086c7176c3de43618b5257e202cc65900b10d5639a952c86a70bcc3604351818224121a6c7e508290c3e39c963a861b0d2c17d43098ff24a8210ec209040a0d141914179ab8e27c40f38974826b07041e14015869a0f02006c00d040a081c9ec8015001a08740bc8363097900560068351002a54741b0860d092e0d8c4b3401586a20054006813504120814103951d290e4a5c150894b0fa21a5c3e187cb12ce02b40e581c328520da496087e512aa07b44a989510bae1254186839712d60c241ca894886131d940f683a30bae052449d85a511e64ab4443880906120d52186c3a304120814103915321c60c348564135826a00540068205040e521c15087c303860c3ca1f89a6861f00341a88135061e0d2c10382050542074410e8b5b27ce1534b1989ea861f521c10382050542070ca1d413586a2175c00a800d043a08141038383026a0d4c25a948705421f4434b80ad28520c3c4e74353801a00541a88383026a0af4104820722020d3c86a4135840e18341b189ab06a602d40f5821d040a081ca4382a10fa21a5c3e581cb03a250a44ea813506562d6c9f396330a9a287a09ac7e9073e2284956889d0b0a232c234846707d2104c2a18581143e28a4399813508310e0e0068351070608241028207290e4a5c15087cb2aaa277a306c21d040a081c94b8a0e8707087410482bd092a4d8c25a89d90706282c2c6858b133254ac50844b5857a588a24ac20706a70dac13e435182f2003410e8a0d002a26a41b18a2b0d3617741048205040e5474a4382a112ca0d843e887c30f9602b40e581c328520da44e989dd061e4b044f8430f874608241028207057a1f9c0f4910121aa425c186c35106a60c3418792ec86c708141039296802b003411e8205040e005499b436182f2003410e836306c225921b1c179001a0874256849914190d8624a895a865316949b142df83da125436542cb8f7e4d42164c36f2c49087606586b3140105e6006951d290e0814a0c8207252e0a840e187c328c5003636089b906d6003410e81fb0592270c3fc84b5072e27341bf89af002e1d943a289b30fc600340bc899303be0e7c00e860f0c3a081430b950d24c61b6c04889bb0fa21a5c6bf85dd10624b1c4438843112e49ac1dc832b06160b7c4d642c985920e5c4e642c9843a0dac0bc89930e8a26cc1bf89af2a1a02446bf92c71072225c1b1832b114107ee0bc81fa843b05e44c9800d0b0a168c4e1947d03f75654a864179872a1b02006c00d02f2264c3d5817913261ff4006839b04120c044b881250aaa26f20bcc00d065226bc3fe87451366271c3f3820903be)) (q (ReplayFast.packedGroup 6 0x4a20c7c52f0a56063c2b785ce95871cf45614e8d97fa165c5a14e8b8b5a2d0a466d1d323e210144664e89806e3cca230c5cf08c217226b0caa71ac13a0e8968401223d39b681b909704824432733c40b080a446a72cc5df020614aa728c4391f0938a690191eb080648ca70cd0cb2bce42da1e7c3cf12ce1f5c3ac4e15a84e41926fec42f1f0137a637390869bcf0cfc3c287f3130e51cc36b87570d46270a36acc3d193a1b546314de18a9a4d8c64d4ddd97c215345ee4db987520d642f2867505fd2afe1928abe9a4f349c9874db381ce038c360812f288536be39c81409b5b51cc4484017802e41e24f9c9f3089a10d47ab4da9882244926bfc0e11afd368603683c50c3d365ea278ad09b2b14dc2a34d85958a153c5e84d7f81b6177c4884d7d8c6a18e4ae890909af71f443e187589ae7036402481029a57194cb2845e38752151c2f18d2a824304840154d6d92e61d5257ec54d15f9358e99487570e7608ea6acc7ed0dad355e39b823a97d300645f44d51a5022b5a1bec7ed06f9353602d83fa9a9707bc0d24d3d81ca03740ec4aed80322bb269bc18f020d34d64e190788e7f1cec19f8f7684730a1c00683ad0a8e0a9c39f865d04712fe62a88bf89a5f2b542ac8c049a571dcc3114aed801e2bb268dcdf30e82188a4d5c40f135532a664f9061081241a264fc40f281531c617b91ba98cf145c632c6c71936153c64e45178a2e15542a58ca29887079c51d47438eee188a32bc10326010fe632b83f88e7f1d0c39f86228b0305842c043e18e4a0f82601c287001a1ac4356847720f11a0e341854697db51fc17f474f93860bfa3a4c7490e9e151a5f4c02102812f8e2ef82fe944303645104ba18fa21f0c5d04bc78d821da457a4ba18d5a0cea5ccc7c70fb21b5a5cbc9251cd92cbea2686fc96530c6c7c04b2595ea1f247bb49718e761d5a0e5c6c10396070c4b881a2956346dc55891b896430cbc62f4afb842a05340ec892f0fa52bd638f8aef8fd61e82576c01b12f9069e0e581c3034d2b8e0cc818d03b12b0e0a081d8956346dc5584abd85c2188a558d1c7087a470253bc33d0d7129764e1899294b710248954a51a9e244f2519c7690f3d15862b09482945b07140ea80e894531f043e886da944719e4a704a2192020bfa50fc78d0f1648da50ec7cf0b01286682890a7047e442250ac63725ad284e492853e94231a1c1ce495f8412257c488810103b128360188afa94171ce4a9141cf88ee073a0c1c6790305282650485510a9a2aec597837315fd28265048a0b06e62c942ac8cfc94172bf42ac8ca294132ae42ac8b8e940f4154886823f215128065008bf90ab22b32500c54d07d62fa208dc2450492408a001c02f0236000a30ac5590a9a0c94592401d8036007400c86690c2927fe12883bc93fb2bfc5768ad10daa2b8a1bcc5510ab2310c6338bf90daa328a08ec07503ad042e017811d06f102f60748f0d021602f24fbc2e50509057e0af815b0055199e300866693eb27d420091a302863ff24fad19702863fc24f9cf55223e10ec88e49efa57656fc89a8435224d27b6259926293d704dc08549e98fe619c499849e7ad32587a1bdc37b094e124452d969917d10dee6018a5d091e5a645f542d38ca2515209ac2d306f604d24f2d42526f64c8a13ac27502be4f324eec7ef2765276e31c950e93b306140ec4089811207624ebc7250ce226261a5875a845b0cf411649518fa2196c1a883f8813b18cc106405b813a016a4a5c09d1311195e04e86568aeb02742ba4937813a379a498c09d2cfd204604e944a8fb70274ab046f7813a1bda3ebc09d2c991f4e04e92468f9b0274b2d46f9813a1be23e2c09d12a1040e04e81028f0702744a5473d813a4bc2386c09d260d19d604e92d48cab027449b45e5813a49a22f1c09d2545178604e89308bbf027492e4547813a1f6a0ecc09d03b1145e57f854715f91386270851717e2153c5f645178aaa57b2270cacb159a151c56841cf92e61d620d6cb970a2d027604e840b039d05dea009274813b073c20081cf1bba17949f38eb7013a073c2f293e70e7a34bc01985df097212dc06686b71d9611641e48bc511563ac440b8d951a3502760e783d9035a027427084ef02ed118e1b992ac839f073c3be867488674a649474217902237f20ebd339006220420e7c5e3039e36bc23187d703ae177c2198259067e187c6f085e1054e15442ac8c4317f2085c63345e18bca178c6858e830bbe2c840e78daf08c610cc2f08de1067e187a2f0c54d0bc6073c6d78259159a386411f8dac8b1b184c30586728ac719344204463835a02742ef85e10e4a118a0bbc1771d7513860d6809d09c216347558d9709de158c78b458d89c206b404e850509e235b42b18e9288671f143e98758839f103c0e7442b8caa19ca1b0cda10865073e20485e30bca342c74141c78c6e1c320d6c1ad072e0e542c641ad86c216140e381cf035a35642c641ad8f9a1f140d6436186c21e0c21549d3865e31722c8c5511989162e49387548b0f2f942c58bde885710ac2ef85e10b0e332c669859119791e0e2c287cd0f8a35322c3c7830b3a161c66747839982162c65d459f9ae62c2a2c6c42b0bbe178428b8cd3199616645bc4517886e2df42c58b76886f16342d28cce86c310ac2f08361086e167cae5443796ee161c5b9442b886e) (q (ReplayFast.packedGroup 6 0x9d6061827486870d0c4e74ac5aa3a07ea549c56b0a22182421880210c16139a386c2150e19088e3ef822294ab076c67f496789fa3412498c69d1c65006600c893085bf1a6c16f4953857a589a47bc6652c2d2046a9a8952851f1b0414747f3803a01aa1b2c61505b62e22156c2ad14a9056e0ad8364879f2d141e746f98a5614bc2de84e8879f0f3c5e7448fa25243fc81a88c71f890f3e52b82b1174d0b5e11f94bd216104ee00892c2826f102ca5e9036820b547cafa81650e790076a3b801c81374a7c247401d803a379c04d401d8136007409d8137020a1e144a44105813600743f981d10382072408286d10f9a23dc1d5950d287a09fc142835d0d0a20441e7401d8136007419f895c820b026c39d801d11ee19a4b23833f2a8103966558c910b4e327206ecc950b4a2d9a00ec2d70df2026c1d5873b014e03740508209014a24bc07281d9020a25246f387f30da200742a346f98136379c16b809b0e761fcc10483ab0da2151c37c89670d0a09fa1acc27f06b209da16bc7f30412026c36c86db0cda0b5a226c44d1eba4d747ac444d889a447c22c913c889b114c226912686b309fc1ac82849453092c8d6496faa6a25ba47bc8f7013507d637b85408137026c0fa8a1d8ce22cba50cc2db1736169c5c449d393a62c324d6c32f18c507d60fa89ad06fa07d2351c39715e919d6139827e86cb1b041b28366867704140ec41f58fe607d407186db0d4628a433a866901360cea4f9caad065e2cd219dd601067527b62ac85a3255a2b124a3cb0d15e22c444478ab48dab2edc56541f583ea0a12247caf9065a2ba2239c14d048209146cf4379939a2c1a0fac395013607d433a861f263e0de43f989ed27ce19a4239877d2a1a0dac13f831b091e121436889f3128e1d644e187250d0a151c0e98a1d2c6613844e686d4928f026c0fa861f263e251a4f9c09b03ea19d430f931f0fe6174c3928759128f1ce46ee929f13fa1534584448faa7e123c4f947e99c6e116468e46d58daa15340d68de118720aac64d474b86660cb457543798cea1df43f989ed04fe0c6c7c080df01ce041c2c28f6d0cda19a4a86836b0c3e4c7c04d81f5128e174c2e781cf12fe55dc30c827105c61c943ac82ff0e721d2c0868379028e27f45ea854d0fd2080c55c49478efa1fcc4f6827f06363e0406f80e70da2041c30f931f070a34dc0cf874b174a1a1454985468e971f5439c8eb088e719d43be847289673ad48cb8401234511ce04d827f0e9619d44a384b327ce187c2398c1d17c111ce239840114312a9e6d1814c928f026c13f874b2a7e187c04d87f313da4f9c4a389f3ac6637724a3c11b08e60ffc50c474b9ed237c44b4448f82361d2c64b832d18ba123c62b474b954e09244f944739cce441a1a9c47306a519d604d8dac88e72f041b9836d17910d4e5a38b3716710b6e2d485ad19e10b4e0ad894882ab1f8c959409b8696026c589839701371fcc4f6847306a6249c33687510e9619a405280a1014e51dc169861f27ce038c07080db2c0201a498f94550db6013c3ec86a32ac6251c0ec809b02aa4f9c4938a072c02515413e8ec105b60c0433a8ab117320dcc62482ab18092e6657f855119452ac655d8551171d026e178818f0ba6281c04d86a5939a32f204dc09b1c922e6427085ad047e42cc20590c68ceb1b049f394551d6e19d455885918b222c3233ac5cf0a2a25fc38043538fe651cc36b87550d461a941a94473850a0e5423987f313da51dc16986b70c3e1df49f395f5287a4c7c13f837f24fe09fc1ae82f106fe0e74ab986190cea074c02482bf2c6600cc76984eb08023b1c5e28eac9da7174c9808107202632f2239d50d08e52e6655d85571711005e3388016957b02445cc892700910d961388abd06c9349e693927e9d4324942a0411d888e047269ac59d19291b760f38af885a70d2c16986dd16271b041be49878d8225dc3a893128dbb0e5c16940178fda261c36b86a3002d0df61cb871f06fa25dc98946158bce510476942d3ac020b4a2f1c5a10b462dba169c2d30fe611cc33686690e961b442f182d301c650f4368861f263e46d425993e728b20cac1ce827f0d0a19d40e996330c2a2c4a239c7f31a6a1b5a169d601287a1b7477393e71dfa1a8c169847328b22c4e2f3855917a912262d0859b194111ce773832b287a58042398eef0efa19b49f38efd0d46251c24482d38cda0b4cb1980a52a7d122658995630c2a3be41bf93f709123bcc7508f3e9dfb1fcc36d46159626185477cc54d0ab22c2230ac3af09123bcc30a92ac9de71564a224b138a9a15645894eefac021b763f986dc9dcf1fcc4f64ed3a88a15542c942d785ae251a741c0e701be076268dcd1b0a8d39b64bb8674886710fc2194da39c2608fc6d14e67a09e08fc8524a079cce3a0a216c08b0859046e503811b1cd90d4e1a989c28dbb34d436e4ed1823e048c0154ecba37a10048dc4d358d461a9469a4ebb85d60bb429542178062085a75bc03d2bea04a234cceb50d32385275ac40b080a464a758d5f51585297635186a514b91c360a6870c9d57184495c4d37a59634da50ec1cd14393a962c485a316813a2e2d08e8a801300240244ea1a8ee173a6b0c1612d1d2a9e5538d611e8902f6a9f80bc97ab2bf457f4bbb95a22f541978bba976f2f3c1978bb69b0b36145ea4e938bbe) (ReplayFast.packedGroup 6 0x2f842a78bdc84c3342c6eb86af06a1075e195875a82db05b46d4911e82db102c0b2c40f227504765149054813728f458784ad1619000e001877d28925264a1e8dd30c1241e4576839c80d3026c08e80691eb9047622984391ead026e7ac9133088e44f204cc37f2b6101a621d91348007026416d943d00d61fcc1df8003073a18440eb938710ba57bc3ad87250aae05b2001c0992c0201ac00187f300d2131c36294190fa21ab43588f81096e270ca36406981320b6cafa800307da00f403493090c3e184c39b88450e4a1aec03583bf00da1fcc0c78f6b0812103c8c94069a36a01ac16d88dd27364dac137800300da0f241f6803d075a02641df95f5287a58043f9873b013601a4741816528da12dc3d48dcd0aee0984296817681330b6c03695f5287a01ac00187f3069202641ce827f050a18640eb86870d020bcc1788f8101be120c25b84e10e720f8204cc28706920cfc16d806d00d60334b00800304fe46d414289f704de0f241b582f305e20474ac587f5063602641c886370cee187c388928b108e212c429886f0d3208fc42a82c30e960f6c2848fee8e9718dc945884d12062284387868b22d51a663888fb111421a62388c03917651a667a78087214119de3208d6c823b1214195806d287a1fcc25b87a928320fb430f802d023a370c33b8bf113da2cf208ecca90cee092c08e8a0908b226aa327c74b055d172e24e848717d50f865979301202a05b216dc003287a0f8411c85650a2e01ac073945b090a57d43f9827f236a5634142906706361a1ca62836b09620e7464282a312fa00f4ae686630c3e252c1e295e31b86319c5c28ce91c9234e416d868b0b231ecc9e1451788d637ac9e044e18fea1d521f0c44d00050f26a198b28863b0a8c5cc423984724fac7ae4239887e08e2157cb37055e0ae45994239888e3d52118d4df05c507fe39d881080d30c7404d82fe800701a400181698efa04de48a83e10eb501a6001816900061fcc034944d27e6552204dc26f0462270a034c7f300d2000c09b809a83af18443048672826f01ac51387ff075a4dac26385590aa2187c553894b120e331204dc13700d6037c3f9806900061d6c48a92f70e4a026a0c7c6770da905de1e481fe813701ac513837926d62bb413787f5047101a627087f3287a01ac034863b0ce61c4430884c7073901a6001813700d6138428b8069019a50f4b0088e102ee063c3fa87cd01362f742a88ac682ef238439c83c52c66515429e804f007a2884af183031b7205dc0eb418f831e0f142a5cef90b21063e04d8c1d177501a609b87f300d6039c001805313f258249f38cdb00d2232439184b1007a528417f830306f23aec0c785388a2f01ac0668f53220e00cc28b84012211145e7a9910f27ce173422f880f22151386001875b0e4a57344fc875d0fea0de64e682c186f2156465e4137826e0b0432780030fe635ec31d8672858304dc001944c826f04dc0018169877e01aa09bc06b0fe6000ca9f8137058201b4b19806b2d525a6427084c702d24d3a270c06d00d65aa41f6803d0ffe13844fa42c180da01aca9f87f32c665aa41e48698826f1fcc2a5806b019a000c28b8a0700a658240348723007a578c09b81d7a24e3d5481a8fc503ae050c00582c08a9701ac001875b0e4a5aa4a9f8517050a0bb44ae86d52ace493c26389fc8a2f441c205910c89c32c54a3d83330b95000e5758c8700050f26275851709c20ae41e495db16590f262a58edc8007000c3f983490792155c3ffcb0f15f20ae456346778aa6155c5968ad105722bfa0ffcce918ca0ae4270416d97522182001c7f306920f24001877d007e41e4a1e95f5168905a62a6855915fa2c8c15c8acc823b405c92088c72311000e1e4806d06920cfc19587f300d627dc142827f06d609745cf861f174a000c08e8bb310ee00bc7a2411da97a01c60198e8880075744066892b023a407c43b8f451b4e4184836903f1b5607fc02580f1000605a41e5864d0dce52540b6891b124221cc3ff8841104a4edc45a80710cee0464098883d06ad0476945884710a6033451386c5050e047445090b92c9e476208ecf5f023a455a495d4bd1256229c4819075292a10048204ba5974a41ac8fd916129e622825d2d4bd080241ca5cfc627173e2e946548baf176700c401a8f36975f28249b0928a974b52f464f4b9fa0ba52f4a804a09a0d2457c45091f8891f28248888409222d0f2613f828506fe0bcc1e4877d007e41e4a1e95f512fa36ec13b43c9a55e0b9417895e3091e52f47a0903b207a40c4a6a83c89733192423c927e966f2cdc5b645438a8614f409c80948e031f2c380895a95830acc5cf832f15812b265648bb5065e2f325a2c97d144d1d2e5a2837305662eba36ac6d50e96314c19886c693fb154c2ab89fc97172c1c2a88cb882ef52f47a0903d20563e840198177299503f607e8c7096d3026c5d9421780ea085a5b0cb6117160dbc5b44b8597122e142a78ab6972f256c240494d929a0a9a5a2cb3706e6312c1558c06966f2ccc1558b54855f2ccc1578b4c965f14bc29585b509d12bae1798284834707040d146678c52199a232cac508c924c60f2893085b7168c16d4aa784ae36824e7d547172d10de2d18436932b16544ca4983a90e260a0b5c60902d523de3f388f692ab2b144aa4945958a2512239c473154d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27560fd801d13a926360fd801d131928160fd801d14091cbe3f0872e9453009c6b943cd8c520f3229cc539294928961028afa934b020c4d2408f83920744047454583ce1512495c22729d921762c48b2a8dff1f04ad646f78a2a1bda24cd56512550b5e16b8c928917122c24c410987ca2172064c6ff02120322509cd5f226d28265458c95057a3352064c0c912b62412500ca01005e00d47a44a019f5200c479c42b794be0adc60349fd857a2d9a119c29d0465255e11489568327096400141878326061c39e49f7819212024f9d11f126640da341c1610d0527b6136875693cf014caff416582ca447a4e9c34b000526f60fd950307e526ae28282be92fb014cacd495d8fde4d5243bc8771921252e43086b8928b1564536493f984e29e2430d34b10c1031eb1780c701960fda430c8612ca6181ca59492b99a6165c68049079d4e49fa47dc1c90d051d5e20a82a08df3396437c46f78dee1d5a463c2bd191513de890912909ee448a45ad34b0c921ea2450ca772911178e56b926f0d7103762f180dc90ef30c41598cd090db55fc6814861a696594c4a29621054121762e381aa908321049af913890832f6c7aa84491eb120f620a82a48a9b2ac42ac854d1571032606280c89023526c09347ff9d4a3a321e8c7c107a117f6ab884ba832b37342fe4189832a06240ec4757ad0215b46ca8756811f023c49247f38c8e14ea3abc6f726091d4e3a985ab0b522f923a9cb470b4e2cea362c6c52b851c263e087088e97166c69a459382b215f21b2c3650b251c3e00796868e131f243e88d1a8de3025c06946c592321b2235dc7bf0be51a660198f488d2b11044364685992257cc5bc468392fe160a328c37326c5193e30a8aab19a50a3e3b487a081131fb414786da810b021404443f5909218b4a6d422187ea0fdc30882208c3f007415645fd88de07622e5c9d319210c76046831c8b1b06749cf457983ba291a2a2c1eb03c228c223dc5c108f514ae5b98c8b06da31d20facd2b0c4619440fa452584e2568a1ebc63d2d2d0c961928abf16060db457b433986720f5c10744e9961e126651e84991609138e09283028967081c21689c2891f007425c447d8ca63532239c7392a61114635980cb055110ee6cb855917f110b634086850bc90fb657a87c911910b8e08082e2846f177ca9441278e1e17f43844121824e048200fd013003e140c11b43bf8d162daa1bdcc7b192a0db45be435f86be2d84650837118dd0b6e49f86f105b50d7e5b0837306da320216dc45123ea114c7b942d794ea126464442ab82c210b20d1cde92089063e080830082ef4f5421d41058392068a001c0032a3e014c03580e3007604143ec89e7029a0eac3ea83ad074e013c00e8177144e063c23985cb1d6639945de8ac915820fac5d88bd1060e1514a568e4a831f01ac00e8105075a05dc1d380032a3e289c02980e300761f644f38091031e1df4a3f948e831f053415f80630092215c31c807707b60bd411f884d0b96240c72594951e0105de0828d9f0006547c0298e1b00d6038c713814d0fb2007406681770efa5aa471a824306f505de1ff82be820b05dc001806b01c2547c39e81851d6e04143be85230eb601ac001801d031e547c08282d701c605dc070873d030a3adc28f81b70076014cb00943d0a32284c3be80db07da0b9c178847b04fa0aac18e924908fa3614500861f0c9e46f20c7c10505ae000c035817701c2547c39e81851d6e148c3be818f0eb50b5e001806b01c2516a0c7c003020a547c01d806b02ee038439e81851d6e147c178847b01c606dc0299601287a1464509877d091d04160358105077e041434c8177000601ac070951f0e7a0614027803b021a051c02980e3003a0fb404883272d520aac08d84b316d22eec5de87e527b627cc59c41058d3205dc001806b01c2547c39e81851d6e13ac027803b021a051c02980db01c600741f695f5287a024417382f105ea516cb1986830b1a1d4c0c7869519c2385476582d7020a1494274857902c623ec16d4105800601ac07180e10d2a0074a8f817728b61cf40c28eb7021a50f4048827d09c620e4351835f0209138e0a385cf02c60b6e5b1835316ca1eac9ed82b90ab22aca16bc2d705b50e4624d849d18d5063e23e831d04f905de1c8800300d603840bb945b00061df403580e32d5200749dc803b07da187c0c74391800601ac07196a902ee000ca8f80530efa01ac071801d007651fc83c89e719c244ec204912c82ef000c03580e32d5205da155c39119c2126ca19934e831f2eb4155417780d6007434c86830b1a000ca8f8053009e58cc070873d01c600ec1f695f502ee0efc19384b3031e1c94271417780d6007434c86830b1a000ca8f8053009e58cc070873d2bea1d44271945b00d600740bb44e38a5e138c295468380061a0c03546998006547c029806b01c6281a341d51f00a6038c466467f92fe15fa33bc197031607622b2c3ab0202507a19dc27905f10aaeaf7856515ca0aac580410182020cea30fcc03098d15be3fa8cde8acb0ae4aee454f8faa1f1c3ab452d9102186472e44e38ade13a226dc4db1eaa26f489144db89b6115422b8f5c89b7451c22c8f5a847308e42b2443ba0ca28947a443e18cfe1a0a1e4c4db18d10e46513943319c1093e2b584e28493093c124908283df07bca1b42db8ffe) (ReplayFast.packedGroup 6 0x41c0a0812f0a721a0c2308db30b91050647085cf02c24e92045c02301c6000c337866b04ae017c0308259004e022c072814112d206b61ef90670301050615f8d21298a110473140e5ab1e008a045c02301c609fc01380e501161f64a6288e48117000c11e808b04b2095c335866f0046018402f80e3004e03940a0893309d6081c00481810f96256c2368d7b12d61bcc1bb86f68283117c06682bf1eca00c40c0846d028246520c0c20711ca12cc0468687261e241c324802b12e61dcc17084de81cb022c01180270006117c12c80e3019a17340728f65232a00c40a0c80f233d03960018009047a2734499408b8046009c22f800304b2038c0668f43209e00cc04585cd20a6203c82d408b80060964a0a40278046002455540238012008c9f380272a7e09fc59496330a95009e045818101c2036c001945300121c7c392802705ee08dc1d482bf064a102c73a402781161c9438a871f0302038406d80910006514c004825700be096402480270206195ca7680e51291009e00180910092036c337825701161c543bb87250e3e1d343a3818101c2008c9f394530cd6002402f806104b208f400e814101d6009c08089c305f20f843418d9119c213740d6900b21022b044fa85608283000c33580231416087400180910092095c04587250e3e060407094530012017c0308259064605043ed80e500550876001805f0851022e0c0802327ce000c335800904ae096404580a104e5022e37c821d140e000c03088e101b6038437c94a1046e14542ef805f0f8a108404586c105f60fcc2c08d108117000c11e80e101b6177c02f87c505d60c8c0a08ac30fb6022c6bf800d0d2a29442a544218a2a1ce4a2388c9129206b4879800c843b036c0708003294208dc275823d0842282c06d80e1046e13ac001805f0bbe0874214c20912911086957913f206e447c2109136843b038406d85df0006017c3e2823d064605043ed8d7f001a1a5410e90f884e7038406d80910092257c17f421d8c6e083442689030e16525437291768303036c97f4023800619bc02f8061018210a404880e100461d1c0c08021004e28a47508cdb0e2a2e5a0c0c429000609640c089110e2659ea0c0c0230182000ca29800904b21b0410e82f70e3e1c9497f80e58ba609cc26e80e5235606044ba40e5801a039430a82b3145513762e9824906ca44e2139c01d2bad008e00182592942008a0c0c00d056626320bcc32f04e5008e001825928a6095c335842909ba1c04191806100be0384315802b0c3a19bc00486631af62384b4c835119b627e43ac87dd004614e42bb92b880471b04310861d0a8207240bc81a11cf2008a0bcc6c106d6188430e8091108a008c086857f0b0a1f5c0c08835258e244c47a8179001a0074aeb85e912ea1b3451547d792da15644d0470184122444315cd7b2cf5137600180c100be10a40708021012228a4030866f004e1374b4c862b19b513763e889650e0110a60018259145a10a43eb8d7b000610a4b4c8cdb13aa137431549d58cde19ac1a8930f04fd1f5e01387470e9a27541a887d707c226024eac0270e2510a600182590cd6543448884291386000c488827f011a35ec1a8498d931a0cbc4ea497593e215644ba45e1857e24cc42b4273a20e24cc81941d3a0ae24cc8cd4009ad5212c49f3877d00060964335866f1606074c3fa84b1003a17f418d80df01c607dc001805f00c221645918273057e528400482f7016e2e2c28384011add09ce001806100be07dc591831b040e1fd400e8b2b122209cc13689730bc251b2595c1030d0656348da85d09647081c3fa81cf04e600aca9e87250faa39620e9c20714161ce4b19946d03a61bcc21686229607563cb544aff8fc61e52528ca5115fb47ac8ed844323cd294642f884710a62bec90190f71c32294442a4afb88aa3c9a57bd129126640f24c7d3e7140d1bde8cc919b09de46ca1efc65307bd1b4e36986d10ded17ce2da84d1131e17cc3e495128f53031c3d44aed80a650821fac3f5041527be26881ac8d27447c899913f1f9244f44f786790d252b462888c68942f285c45f4acd8d7e0b0a564d51905851be600e8ce08a5f14bc57189250df121b64368caa958300742ab85532ad52afe3e187cb0f412aee3048b96957318cc9bc960295673a64b084ab1abca4192555c01d096d2a9e6be92d094f7081402e802a94f354949fc895a8d2718bc349928524e929de22a89328d2b40bc8118289206d0d8634a844723bd0aa656b82a908a255ba045c08b0aee0d82382c6290e090abe1578a270b464d3a377c6ef14ed1d2e377874b03c629ea2bcc1db0af11d2e3778a7715fd0926124911e89ab008426a8ea08913089ca0c40e581ca1224645874b01c929de0f58c4289eb142c27a9144849b38ec55942498a0e3f2208ec24d04920472126d13b206e0934886470d8e1a08ea0adc02102b609da53acaf9161e0af451e40d183c6034221bce8b14ea2d1a0d6c437035a2de45cd8595172929d62d18c04937b450427c9148929b511455d4325864a0d7c2aa8b62848f091c72244999baa26f221bc437093107fe19f81fe8eef2b144a6423380aa08ca292c7770a4907be05381ee879304e41e4416b958a05aa52fc33d000528ae0fd801d145528be0fd801d145d268e0fd801d1345283e0fd801d141d277e0fd801d13bd)) (q (ReplayFast.packedGroup 6 0x8f400e808b0122249c15f8857154e217c423884b10b6242c26e806f0b0a0e4a037c01d0d6e053403794c71e3638dc2c6808109863832037c14d1dc63b6470f858d00de020470382891d9d137630d94c5033609f21c9c09110ae0afc42f884b12162134481808b154e018c00e86b707263cbc72a8dfb038e17843c5843d1cf63b8c0cd861a8727531c22a869125123ba4a628e0e82530bd4709408b800604a417a808a82530bd41c9819d008204a426e94dc87271f640ea80410726038c032805305ee137c25d94c90905137e0a682150ce2096a1c9c7d90f8e1b6c46a84df038a1f1c2fa82bf09c23bc472b839309bb002426e44e18892115477d44df838a1f1c2fa837889bb038406d94a7046d133eacd805105c112e628384ff1f95123e2478c050b2a2f82247c5890b0d11ee063943287f7169c68643ed8b5a3432044c08907da0db41bd8af887db2bc41bdc37b0ab21a121bdc36b07f611ec1bd4089956a123c1fd837b0112294c09f868505bb156455a408996ce02242679517057a0b741fd837b06d612e41f642dd87f60dec38f848506d6583c0c682dd19cd133e1fd837b06d62c4a16ec58509c20cac4a0868481130fec1bd836b01120dac1fd837b05ba2f0c38f834b051f0a3c59242dd96ce0fec1bd84cf06560cb416e44cf96ce545c5af83fb06f60dac33284ab0f7a351c5b887eb0e3e226c489889d11261b345a7847f2c1e266420985850ece2dda25cc0cd099e12e425f44cf87f60dec1b5898684a307943f3866504a2050225cc3fb06f60dac55a847b8aae11ec295448f8aae14aa16ec99f05b90fee1fd958316cd0fee1b9895887df4f0446642218e1214f20bac2530005011eac790ed0012104487740078a0605d408b4001800e462c000841122fd001e2478001081645fa000d10507de428c825823f231a00048ba8007108e01dcb0191631ec6249c0ae8e9a800f00048ba83fb2096463431983ef214608fc42d8853119e21548b6815d296211ac8b190df007219ec76b82651ec6001c00592cd0a76157411086010a62133c8c1856b230e13fc53b400187f6412c8c683ef214608fc25c8f63000210fc8b189270086462c26e88471096214c4378e47159a011ca7744dda31a000421f91630886461c825863307de428c11f92d729263f72000c4b91ec60fec825918d0c660fbc851823f09ba01dc10791630002249c8c594b5250e391a26ec4b91ec60fec1f790a3209608fc423885310aa209c8b644b9a31a412c31983ef214608fc0189603108e213c42588ad102a242c20b43fba096463431983ef214608fc1fd8f63010e580c427884b102a242c25c91751446283225cc3ef21460a2486f94b122da39fc200916287f746341fd918b0d7e0fbc8518647209618cc11f84b929b6212225cd04b231a18cc1f790a3047e0832219c633086601da1fdc3ef21460a2486f828720964634319892722c601dc425890b01c609e418e9175298e10fc35b82b5097e37bc13c92ea87df12dc8c5910507de1afc8c643efa31a0fbc01f83fb019a359a1f7d04b220a12dc8c5824b0c5a458c42f884b1216531c201917522da12dc8c5840d07de45fa1fdc4b7231644148c680512096000c1fd84b91ec6038cacd44b98d7e092c316808708f90fee25b918b22fe0fec203916c87f7094c25b918b220a463435f80512096092c316865f07f64a04a7e86b8896f095c00144b38ad61922247c77d22c511f6b0188d7109217fca6d44618eca0dc44944429857a39043de41058a821b044ce8104873704246734393890a3384b1b8e56834f0e4c20f863f0e52069a1c9c39b07260a12210cabf1ab10e4e1cd961527710426084839b0e3e0a3e36087eb0cd619bc14740d581aa26cc3a541098e3e04220c6c7c10b8904261cd827d083e0e6c3d3819d256e58540538109031a054c32483930ef612fc72b86930a6a155c2624109a682249c31e8108834f02a41f3418d803a054c0c684b9073602220c6c39b050a10840d385c726821a9c1cd8091009206342f29312831b10840d385c7268202440248199031a028c353839b0d821dbc3b5825f08520764241899d08f910a606594cc83572a042548cbc834f1a9c3f692bf07361b043d387a5035618ec3b489a50ca6069c24144218fda0e6c360842112ee1e92210c19d083d0dde2ed85d919850c9645283dc861313dc27a89bc85c3096c00140f981f234f215cc031296e4b72139c6b308fe1924152421d8f9a36ba10dc1cf061212ea0e7c48f096d06b618a82152831060639d940682830ae419983bc81cb017c001408b8e4a5282038c71100e1009e41992648013000c030866f117e000ca2980e5001205042ac8af880470acc8e186cc80130024072854b01ca022c01184850006514c004825704b2198ca7680272832172c0d681cf03020dac42c41cf803a2c8458741ad98120cbc56e418185661b3448c936682c3058464881e5161905860f686dc82830504001825704b253b407280090a950506072808b0006514c00485ca81cb039401180e302820afca6280b7816e086c6984141840e000c12b801d0012008c25b866f0cd6017c0308259035a05040b0896b1af50586103801d096e1aac3e180e3020e46d40e785d28283000c030805f04ae19ac3378023003a002425b81ad040e039c0718259030212cc66d89f90caa) (ReplayFast.packedGroup 6 0x158a043c33f064d0016002845b010e067c2139206833f03ec0028453010e116c0ae84272459021e002845308b603ec265844f07ce067c0ae922d267a147c5499083244e1b942789339108e213446789031f16021c8e4419f81f6116c22984cb089e0f9c903933d0a3e2a4c838920509e24ce4372845b240e211c42688cf12063e2c8df8087833e0bac043807b0ebe071a227c45308b603ec29685ff089d14b6296815d240e004c902452da45a004c91344cba46a0574906444fa106057483843e7a01a05747ff40059e9603ec0028f8d089e3e542658f9300272a4c28883e70022004c29644cb800a3e342278f950c42132c2ff8f3a899700147c6844f29263e521b0c633295e2362002c0fb06c23cec0ae8f7f0a6623547cd8d090c6613ac28f85191f2a3e4c3c386e50bc2246c49188cf10a2132c002928a8a6714c42998f930a324c14305969686c34fec2758dd31f36247c426890306c23e4c2888f950beb1e1c09343618c6653fa07dc0fb087e111c1328f750bea0d8431985f929263cea2fcc5f90c43109c7cd45f9923e53fc2cf8f9284cb03ec21f8265087247a42fa80e3057e03d2132c0fb087217d492285f9246a0d8431993b90a3e14448068265244d17e62fa85f9248a3cac13345f98bea0d842fc93fb0a2217fc0718f0901e917fe31982648bf317d4a498d8d04cd17d607d843f088647cc9fd80fb0886111c7ca843f23e617d4a3f923c8beb03ec22184471f2a10fc8f98439245a1c0c07183532a0a566c10d804d20f2120a2dfc84f104a045c0b3950486c303ec2218361211114762e385bf2b410d8607d8439210603ec2238f4b1b8a099a07dc51d01f63e1422d921d06c2109c3ad451d81f6321c28e45e189e2577a28ec0fb1f0a0d8422d921d200641ec319851d2432167e28893fa8a3b4fec28e922304cb53fc48f416f8bd61e6c2e940fb81f605bc8ef8455243a3b7c07a40fb84ca038c90940f981f603e4a81416f84ca484c0b7900303434ee407181252a0905be83d93b902de068490e859f28fe488a2cfc4eb0f0e204448f41a182ce491428881a1244648648e287891abe41ea0b7c26502de484a132cdf7090a09942cf93b8852b0a542fc45cf8a224ee22cfc4391bee113c90e92452446144490c86e50a3e400c275907b006a20fa132c26508a63942132c2651f19166e0318d7e851f1c7c147422d8f0a08b215cc633057105060f281408b17112c57d44d58026135200cc063003114ee3f7853a80e30f6403840c5818a58e22bcc74b0bce1bba0f0c1e10af116260c8806313b1161e2eb872e8b07018c55e40c9841203222c0c1630ef2568a2b0c1f70b6a58b229dc76d2b3d0a3e1a58397051d14e6053841e845b1cec11645358e6e1d72295c05f09ee096a0ffc9c3047607fc050867489ef1fd43ae856f1aad13d62d2893b111e23d412e92c71ede09fa273c67106962972270c9d10ce2137e1a5889089bb076c0ee81df147511469a5825d1af1112605f895487fb15041fe853e882f24546cd83e687ab10347f5434f869e1f9c3f18cd4869f324c3ef8c9485ab0bfc16a8900855f37b42b586190402139c7478102844b08947fd840f055d099e07180f4846311ac9e04225844a40641188f3d04ce0d3c1c9c0e306a700fc9f042318462099e8088411203108c67d68031203218b480d82312c06211c427884b115a205448582672002102480c42b9888e01d4b0181830cf2111c15c8599157108c680c82311f590d3e2049000855f089480c423184963f3a112c77d1ff608942059010844b08943be8ffa844b0024154823d04ae09647d68fcf1f6e3f8403b884710a653749e982af2002012c3268855044a34941438305060e3f0400082d504610abe1548fad1f9e095c7db8077108e22b400480530b9a4f9cacd900708be3cf41ba901a85530024035426782ba105c8034265888e484a10cc1d50fb2120a0e6c3f109a503d6acd9505009a013c571405795ae114402b82a8813f167c2d0885c811706743d3406f9bde37d4554406393a60e4c045806f0122018c17d406f80de022c3ea82f128d901be3ea808b00de1f1c178875880df01bcaf0814d04320e4c15f809110ae01dc42788a90c7200e4037819d00c6022c3e787c7039a099413380011cfa03d41a78e0f298a3cbc3d08ee90b06027ca7a426780720f52132c393057e0244031808b05f6103c0c98f088433022c71e8219072626aa10cc0910726215c0458e3d01220e4c0318e110726086415f406f81220e4c03182bf0116215c01c806f1c7a384471786e7100e38da037c35301220e4c42b8265033601bc1d683a7055e066c0a6821505e2096c004950484cb09e40a68393057e01dc423885b0072130c048806301163c847278e0905123c6c178867b1cd20994183800b04cd0d4e04584490726130c0378e770122018c79087c70f9e1e8c1d683a706a624fc3c48f1a86a7029c73b87c70f9e1e8c1d483a7061a0d4a224c7c701161f3c3d180910726215c26182bf00de0eb41d384df09c2112443680a70b5a2d4a224c393057e138422a8449074e0eb403784c30122215c3e3808b0f9e1e8c1d584dd0b46166c6798125129a2d745ab8b6f12622e72270c393057e130c04884ff0bc1137e536893f09bb16742d08932898708f4001439381161f1c3ea858a80df1f643e386d70006))) (q (q (ReplayFast.packedGroup 6 0x2be1c583412aa620141c491cf23ba4e7ca8186f4815b01bc00180ad00922b14057816b04b619ac8da89c329ba02a4acd9507082a013c0c2819103b102be1ca8ac5045208ac057826d04de3b444e19506815f566c13d40ad80de56dc0568a750006156454385570aa20ac41238a82815b29d40568c93035a09d419780ae835b000c0378ac5035902b6001806f158a02b40d6c029044e549c0b58980815b0ae415e8c6d02920e8453a837b00c6000c0378275026206b441b80cf14120e0c25582b1049a1c943fa875b13720d543378c8d12aa176c05681bc84eb314415e8c5e835b0ae40a483a114ea0dec44680af00de0cbc6498277019e0d3c5048765279249ac12e830b269623fc34d8c88819f0a3c00140af815e29d42a88cc70aae156439c82b12a763342057c2bd18a20af453a81310746278c15c81e3000608f403782a7028a0444087827518da052415f825d04da569c05780cf1116223443f81ad0379033e9e4958d192902be06780af016226447a141ad80de17743dc81ad19110afe0a481e300de4d2c16b8c890bba02d4404881926860342153ca7502620e8c15c81e300de20a4415887d110e0b34153827586fe09ac13a82be854f04c41d1806f06f631b40a48277101a02b49dd82a70f624ea213bc06f0bba1ed413b8c88859b1f2c3598c890bba02d44068147029257c463642bfab4e09fa15ccb7b13fa294a159cc7716f24f246694021804227b2158ccbf118e2a02157c4ab092229fa156c697015a595a148c957130509de94a934a849b324464a8c6d01122d9c06e8149111e4d1496442438b4a118a0c7c5e911ea243c96388f3110e0224636876502921184447926b17b249c497a83831dae18c4a4a40dd81ba3242037cd5500dd04ae02486c10b36036c070818e80df09340378009025507fe2ab8c8a825704ac1268af903fe1fd42ac887683ff090c126806f02560d2c030805f04b627846b181ff0cba1d72126c4e1048504ae121834b049a0acc0958a1d00de564c5bd412b849a0acc121812b09c22c3a095c24d0562090c1a5812b143a37ba095c24d04ee0dcc0ef8243056628141a5823d003a0a44a688899113a225443f8893110e04ac62f8131055a31e41bf8e5b209a0abc870827123224e8c04e867926c24dfc8c78ccd27ee2602157c3a504ba0a2c2c08f1f03790ab61d2814927920a2414583150f7206f2095c34b0e76071c0958c78852309341598243003a09dc1b981df06960cbc62f873b0ab221dca9e8cbf022616ac0e38c79004a04ac41841c786960dfc0e3412b910e05249e4926b0eca0a2c163812b2502176c6634277849a0acc50282b1048609dc6f7837d151509de00e828f19a909361218add049a1564618424d95ba155c2a88c2b185a091e39c953c8487187c513421f8db22a4210cc58b242a10f4917415b84323fac0ad82431fc5086610c84091fc908660ad8fe3043e0d4a0adc219096e3ebc7f68fc302b63fac35f84031fca3e9403b8433108e3f9c42d8853048e10347dc94b11fd1091642d8853048d056e7e1815b04b201b4122415b82b609162008fe482b73ebc7e18fdf048a3e9403b884710a60934a6c865307823f0c7d2821f1fda09f4142880b1ce2056c3438fe7087e10cc35b806e82b71b0431182770ee6056a126cfaf050e506442a93e71fc9087e10f8fe310b200241ea8fe8848718f49338284843f012436082850142036c00180e128fe063e0c789108433103c7f541d58e4a138a0e3c6c10e760c84653955b045e1c8c38a874282ff09ac15282a104521f2c64182d306cd042e15e926481e716643b1814b03be227444b88371126243c3c0817f26fa159c57f80f30215071654d8a990d162a020a6c2290ead04a640595a7050902de319862d2295018e26e95ab0499012609480b700921f640ea8353029a018c93385832a0a182425d84bf072a136495c8482829b01240948353016e1f643e3814d04321df436b84ba829b0ea41d695b082530124004814d293102de001812903aa07143ea81c7016e017c0748009043e1be477b84091d66551c685823f89aa252210fc049007e1f640ea87d509022414933860f142e13541f941c78f8e503205bc0b7074e0eb43ec87c70db6251435e414d8c7e523a094d3fb009102de0a68d9f016e090c0e340b7816e384c0948e3d0ea2367c0948e3d009218fc71a84090822386c713815d24ce109c70f8e371a3a0ae47174129838e367c0948d5b0c6e00d40a6824304222134a7f89031c56378ca568e10825304a410f8e3c825302dc094421f9b3e018c68e80b71c260b9c70880490dce1a3c28094931c5d02de05b81c79c6a1df402440b78cc60caca534049975601241428091055d012610f81c7009200241d683a700de0eb400483a70ce20ab2024c23f0092024415f83a9075a56c405b41c7847e071c02482bf01221fa20e3c23f1ab60afc6cf81c7297908fe17882f72941087e10f82f7043e0bc42a7421f829a0afc71a8dc500ee211c4398d8d079600cc0488395072e087c795835b2975087e0a68e351b8a08fc687821507560e9c38182ed05e6394c12d8e6b01e20c1c166821f059e2cd45d88bbf05221ba40b983b32a650f2e6a182af80c60122097c0a7025e352a100c199010615ac6f682af040218642974327a42e48dc2238f90838f141c15f419f8796) (ReplayFast.packedGroup 6 0x102476640fb8bae32442ed8c8d0bb2323c57c87f50be607fa06bc0fb2465034e3fc86d6801b00340698d55079d034e00680291aaa535c4e884df001a00a46aa83cf0ce2535a006cadf01a60cac06b8c1f065e302c39d800d11923102006c1350cc6003461f802914ce035c60f8adf01a60ccc5d3832f181609dc0e38c150592226c48982670d9104d656f80d301ae307c1978c0b0e7e31040068c3f0fce0ccc5d3802914ce071c60a836f05921d9444b890f026a1c0c1338790826b075c069400d81a62b7c06b8c1f06662e9c00684e70df9035e069832b1a2a1fdc069832b25e631041958adf16a235945d38331181604d460a83c7187a1c6c1c482c70685034e5e580d3183e035c01485f708be07e425d834924d9035e61b8c2b01a6307c56f81f910f230fcaa88c4101ae154461c40d781a6307c6e885850052299c24f87df0d16035c5a886f1103a245c9b7814481af1a2c0698c1f1ba216140148a67093e237c61d8763028a224c06b41458fbe245c49a86c90f1e198c381968881af1ce40148a67093e2b7c0698c1f03c620b440e816b036a06e42b38145098204341c7810481a700a45338adf03c6035c1da889d112e20744878bcb0fea09dc95e80d3186e30ac04b8b5103e6054cada8879046e310213bc02914ce127c61542379876265461f40d784ee227440e889910560ebc0148a6715be078c1478c3f074630f411b84ab01ae10a40dc8091028a04340b88b5103e650da147cadf174609dc44e881d075e00a45338adf03c608dc1478c4106e62d440f98c2b093e4af443c8c36851f1c7c1e9427786d60ebc0148a6715be078c1de92a90fc630f462082370ede2bd2126c98125ed08de60f8c151e8e0dbc0a98c4082ff16144ae412b894e1942014c003074e0e2c1d7802906d605fc05f959306be0a14050812b0e4e1c5c4aa4121820e01ba014c28f074e0074006823700522c6c2ac8cee80530e2c1d3800d046e0d2cac98121005202fc12682771c920a8433789550e2a35ec9b5825d0ab22adc19a8af284ef26b458c424dab260ebc642812104ee09341bc42a1869624543ad871512a909deac98364849b1f9cac4889d112e4aac48785fb171233c41df8c7e846f02fc0fb834b046e09bc13b82bf02020a8412684c6874f00241d18c3d069614aa1d1c55915bd0e2ea2e86c70716156464e438b8d8e154464d800913a615ca133c68b185500a600480288093012413342018092080207cc04901f10b8e02482e28707012474940f5809203d20c3c049030d0216024808484430124110437d80921b4a0c4c04903110656024819483eb01240fa437b80922b8a1b4c04908590406024810086cf012433b435b80920f821a7c0491cd90d1e0248ac2868301241fc432180921d2218ac0490ae90c460248936861b01246f9430b8092204a173c0490fa50b5e024898485a701246db41038092040a166c0490f050ac6024873c854f01242f242a18092177a13ac0490a8d076602481d8844f50ac26895fa83a7308c2ac8ada835b1b640c7c6710005016e02481851da2064402d416b83c6035a07ec76f0d4503762cd80028043004401040af8c5a1fca056c38504d609f2037c003069602b4001806f13d205aa056c0af019e03740d68b5918a2318405694d1112a221c07e40ad815a0074195822681fb03740d6806f113a03f4adb8c4c81fb20dc06780dd035a31840568b5901fa0a84037800302924f241c1825d18b24dac3e885592a7a317207ec0dd035a2ba206ec0af015a037455a827b019e2c444bd8af9003a2c3c150834f000601bc143812115e20d2c1139589113a225444b8837110e03f448793c90f6e09742c382b103ee2c32090c37f02fd03f6443806f279209749a5936b160a1a5caa640dd81fa02bc5b381db019e3254056801d19260d3c001806f050e56dc1a5827503ee324406e95bd031d03f603780fd04de09b412e8003015a0cbc00e80af019e0d3c0f282a10772226443f82a7112a221c11e8ac5069609d40fb82b3057e131c10a822904560c444e182c705fe04842e98d090c2a15540e942bf803a1acc35a82b98012096a07ec06f015a4dac9ec88dd065e02b400e80af019e0d3c0f282a10772226443f806f27b2085418882c7000608a49b586ad0d621f2c05f81312cb22b1405280a10696270c9fc874f061a112409080fc85630d2c11b42a7958a09ac9cd93d90f96085418882c712c20da2150c0ad015e000c037836b02fe0222056c2a100060d2c05642a1800627a4037427b83be2be2057d45d00de000c1a380ae82ff02fc562817e84eb012403780ad017e000c562827504de09dc2ef81010012093412d427784da2b144884275800602b40378237809202fc150822926d61ab43588ac5138609fcadd80a5129225945f14227809205ac03780ad017e000c562822703ee09d49b582a10fa21ac43568229138654f413f95bb014a08dc4b282fe84eb0124113806f000602b40fb80bf158a09b413780091222177c080825b00de000c562824d84561d3a113c06f015a02fc0018ac5049a501411386df0aca09b4488424d849a02b4a2e85590b9509365868b0f094e05ac056806f049a131c9ec825d04d6573c4a3424d961a2c3c253816b015a000c0378ac5045609345d0936a849b000c037825d04d60a3c4a3416bab2602b6056800300de)) (q (ReplayFast.packedGroup 6 0x3b6c041861b030a064408f82cc8543078c78e80ff006e08dc76d80830a2e0a82120c0ff061a372c2078f29096e064c2008df91cde3b2412085cd126610f4772430d826a03fc192830d081e239c01c88ad028a10046e38db50b9a36c218fc13503c6004469f850b063e0e2601c8d16857f0afc1c480e301fd0e26008800904ed0d866cc8134861b18d4186432588aa16ba18fc1350c6a00446a48d3f061b115419285ae857f03fc00880e31a5101e6041808100f10a5648f8daa83c703fc02480ff002204d46a48d2903c6344c01b850f046e34cc109c40f04263512127c2951a2d08de0a288b929e9078e0088d17002204d428281e31a763524317824f1146229c4568903028a1c2c11b8d32849f004409a80390a0a103c6a28d4901fe53d469982138802173469641e3807200446a4813509f20c3207fc13501fe078c282873283c7004430680ff09d64ee207fc0ff0022183409a81e30e66084c234928311b221449dc851f0f32247c32c421381fe004430681e30b9e1cca0f1c0ff026a125c31780110c1a196401c81e307ba22ac428821283c7093c23480f5087e12546f6861d0c2215ac96683c3018258d41bd81e2849f00e418641e3887e1254041849901b603840018103122103fe09a84970d960e8c07f873308aa16bc47588a713b6196207fc6cb0746125c09a80110c1a010c07f879907c6176493386070c1218f4398865903c6110c14a849508d24ae426884091bae10620f1c7870b5e23b4490812681ff1b2c1d18497026a1e1c31793fb0a3211a418f92828023004409a849701fe1b2c32c8501049d03fe0088135092e196407f87330a0a00cc31784591f0e0f7207fc1e308d2004c24a80ff0cb1078e278928311b2214499c8658802304d41c781e30066116499780110759099e2ee85d9196610042358eb8802300440f18135071e18bc22c82bf04ce0d841c48d77006618bc22c83dd1156214415f840f1dc21004757803d0012586c6da823d10bd0e262ec856b06be32ec2358515080235c21b0c0330c5e11641ee88a711d60e24455885126723702133c135071e00440f180330c5e11641ee88a711d60e244558851123e370409a838f0022078c13387890c5e116415f836100de38821b0c7bb0bb206cc0dd87af0bae15ac1af8cbb199617ac2e184af09622ddc6668a8505762f7c207806f00ce1eec69c955301f5099e019862f08b20f744558851123e229c47583890bb2175c1338dc10ad632ec66785c11995099e019862f08b20f744558851123e0afc6da41e3877e0d84008838f026a167c1e081e31aa63624127c3890a1a23ba0f1c135071e00441278361077e167c1e081e304ce057475e84090efa3c62133c011071e04d42ed85d70f0e116c1c488ef11d62144486891f1286367432483b50a76099a0f1cdb51db635dc1c481e3123d0f0628c8d08877f0d841278011071e04d41df8ed525062364469885111d20e2476d94931aee247c6da43bf86c20e3c2ed85d702ba0f049fd83c709a6331422d83bf1d7a14a468c83ca877f176c2eb85bd0b760efa1e3c15d078e511c3e085f2878f14ec008838f012204d41e388648797102478c43c78bb612bc25883c707962a0c551868b15410f2e3dd81b303761ebc2ed83cb199232e466387870b6a0aec7828dc10cfa580a1e5c09717261a2c5c843c78b7207cc35d8e78878317742ec85db0bae0f041bb8cf519b212bc2588cf7153a1a2c04b8cf9034e2e321e0c15d09a50efe67e8b8f0d16025c67d801d153d0ef62ee85db197232bc1dcc46b09a50ed666084d11991099e1338cbc86c304d46d5838f0022093c743834306c23a4422d8e97012212cc13f436180620c361b09282849f004409a838f088e093c1a142678bb2176c2eb8cc509a2332a127c5dd06ea22f445792831182214412793390b3e36f2127c4470bba0dd445e88eb0b5e370407fc5dd0771004609a84eb074600442828a1b1a123a5a008c4eb071e04d41338505076a524c07f83bd1d0e15ac962824f26b6186437d830d110217ac00895810b920e6457a43bd8bba36ac1dcc3750a1a23021dac4eb0a0a14241d9d3fb1ad5099e68f850504cd0eb60378e2c8757176c2eb8cc4875317742ed94f6874f111c22c8e868747140409a433180ea17742ec84452ce20cc21c7c38f1d460ea41d38ec908123ca431e83a2875304d428485011b26524c78e43a7871e3a8c0ae8ee5026a0e8c31e8f291b9638e442388ad119e107494184451e1e4fec2888f1c87470e3ca4c8ea2871f04d431a8505081e0afc7948ee5071710042e68ec88713116c2d7435f8bba17642ed8cb11966134465740799c0601e4743434380de385a19ac06f0e890cc62ec85d7088a59ca15fc441083a22e46d242a188023af2147c4011a5909de2078d4484cf13c474842378dc24b12100c63729fd07fe42781f991da16ca0f1c85111dd075e3fa89b8826b04d4798416b839e19142f58340826b04d46e74145887e59e209ac1451a9e04d4754845903ad04d6233877d1e5a05ac09a8eea82d705146a7844703ad05160b58ea9028a3bac0f18f230886075a0f1c04908cd05ae01d846701c607ec1ec816b1dd6020c24c81d708aa3c8c2c68201044a3c5408a84fb108e233c26441d780de38fa0b5c5dd0bb219e421f841b1182214408a414588ce249c796813582ba) (q (ReplayFast.packedGroup 6 0x1e4c49688870566097439587190c4625fc344416f8022090413b824f0bb6175c0f18cc50562177465a847105760a542e9816f0ad21db439c88628577144c2b6853702de09d2158c1e3049e09dc12080110562144c2b685d302de573c2eb85db198a1ce413a42b1852a17742eb81e3196a176c662888909060744b1942958bae078c2ee8cb50bb6331412782410ad60ee20f1c24103c6073a147c24f04ee090409d80110bba176c2eb8b79171e2e044d083db1712144c39084d318d2073423588fa849f09dc2eb828f049e2de2147c0c50092093c0378e3102e63572113c04900ce1eec0b981711d7a089c69c4277818a2b4c14785d7044216f435281e3848204ec0f180488443090409d80490bb2175c66581e388821164772846b0561031606281e3009207e409d41e383c6175c352822103c6031400885db0bae148428d82670af615f43e481c928563312110c1e3018a00442ec85d7044214841338cca844317642eb81e319da04ec1ed8cca83c70314120813b002217640f185210a3637441338277095e03ec037822116160ddc666926f061a0cbc62d42218bb64ddc2bd81850f7e08846634277818a00440f1852104ce17742ed8277030a32c213bc0c50022078c29082670bba176465942678276012422084571db5078e062813b0092078c0fcc44108b23b920f1c2410bba078c2588b050aae32ba0f1c1e303f216e413b41f9818a09dc165938283c717640fc40c58bb2099c12781e303f20314008829505ee42f214ac1e3018a090414a84b104ef1c3ca1040c584ce093c2ee85d7196a0904235846d04ce093c1d580110bae09dc78980c514061ce401e945484ef09042358267049e134c1d541e384ce093c12080110bb2175c28d81e305760b3413b846b0a7a14fc3e481c90afe332a13bc24104ce093c008851b03c60aec1668276861b019c3dd81b3081e135a166c5dd0bb20afc2358cb3030b17cc3e08184857f14f437f853e857704ec2ed83ab198e0ddca3887f5044337442ed8c8d00de019c3dd9351154a02242078d3883c7099c12785db0bae088466287f903c50886133824f048217742ec8221095e1fe42f98cb2844300740fd80110a36099c12782410bba17642eb8cb5199611ac212872b0441078e00e8241009217742ed84af26a2078a133c24100221484700829508da11ac15d8049027611641208011077a13bc1338eb90ae2089c1538f0a8577090414a846b02760ac62008ec8852b004418d82f705050a3e0e78240850304ec2078f2884ef17742eb8cb4849f04ec024845908ae3c72120c0490276125c22c8334844f100c09d4213881e1cc20ffcdc1066236d209dc0ff027506163df82268277012409d81851d2d04ee7518733009207fc00e824f048204ec109846d2ac5084e00e813b04be004415382131d3909060248dab049e08f4b01884710021ccc0b58e810752377c12b823084271ccc0b584091d0105ae235805302d507fe02481ff049e1ccc32281cf097617ac001805f04260d0474041ff809207fc127873308d63a04109c40900123a720ffc733009200442ee81ff042613ac29085131ad63a4426488d111a621d445d83751d0e11ac74080d988120ea406c8e9c842701241098241049f3a1c1d38dab0bba0dd445689091182214440b87bb036606ec3d786332c06283415d928e84831ccc008846b08da15c474082a70463102474e4213802217443ce80490bb207e414083a683ff1ccc25f85d90bb616e42e181ff19ca155c58f41ff8e6617640fc83a708d6004439c854283f332ec2ab8b0a83c72dfc6588097151906462dc815903e606920c2cea308b60d0a0a2c8d51d01036625b8dde809300440248d1301b2235469440d9880234b406c81851a7d036668b80491a2600442908145080234b41ec803901b1051627f8d3f09de34ec2008d2d0092344c00881451182214430682f51a46345c2af885f1a8a08f431d865306fa19ca0c2c4ff081e35141c48184828b012468980110de64b1469981451a9104d637680f7129d01260248d3301fe34a4109860c809303fc6948037009213ac09a40ff9ba60042024c0ff1a5209dc07f8d29006e012469f8503051e061630685cd1a6604d611b8d4881ff525c0084049802201242138d288093141c0248d29006e0a3c06ccd290c1a279c2ee85d71a9208dc699823108d6196c66b86450bd609d2024c427002303649fd80110092352406c80ff026a13ac0c88d3b0a2234fc0c28d3302ba34b4204877d1a89064600880490322344c09a85d9049d064600880491a92036409a81911a761b940f184eb0a3e4a0c69f88cf0f0e246c3828d191a89078e68480d880930364021967501b2010c1f180d9009214440f1840903f203641c980fe83f303fc09a85d90bae3af476480e30f0e06147578499024e059c0fc892083c7078c07f80d9124e04d42ec85d71e52363c78c8787030a3b8407184991b8e059c0ff891e8093078c294804901fd078e07f81a101b106461e080d9857e07ec0f18011026a17642eb82411a523a8c74b8787059a0614743849902ce03642d98d6b11de214414a4185888659ba06cc5d90bae059c0c281910b660ac447388ad119e01e494180d91d210b3612081e306c1090609a850504810a86027804d0b11090618f82bf03f6078c1208f1d054236246e08039046e) (ReplayFast.packedGroup 6 0x217c503823d2c35019e0e8911f0802019c89641d183a244e4290863b2d2d07d6a5f913883a3002468c911f03c644dc81b858503a2598a0f1c1e30a320f5a0f1c00915da281a0e8c0791081006600c859a838b08444268903292a0b9488041bdaa36102c208919c8377244406d81008367063c21541ab95f22c3c51e8d8b1609069e1228846830b16d40c241a58fd620e20ceced10349035e89d80d700dd04262478bdf021230020cdcf99180a169c5f84199a932181c6eb40438086565a0cbc4e909162c5c2468a48832348dc7c8946100de0c9c54a845b2462004c9158f91006248d4108884f104a524c11281910e0e46c20c8d13f246e1afc7c880310006094c86686470317092c1fa416f86e60ca20b5cf391fe21164807402180420a8a0a2cdfd00dd05067c0806e827748bc3c49230826b0b740378b79156a050400e8a53028a2df40b58b71092602d409a86711676552c5b387e30666519a09ac01d14a605ac5b88493016a05145be8135156a01bc3f19467065604ea0b5cab50fea12bc43c86a70382070c705963d132e19b42a88b750e720d6c0fa41458fea265c0a2966b02d619a433689770da20a9c519416b956a155c2a88b73061e2dd20a2cab50b82155c5b9414196f22ad45bd954b028a05045298b7b16ce1f9c19981e500de20841288f9f169e0854a0c8b708283552c5b387e7156a050444d891311ee09545b8414596f22cec55a85570aa22dcc1238b7482770cbc2b78b58826b552c5b341098b422ff207fc4e1000503ee25c85031f8903e601d961a81ef013424140d9a9461544547407980f25412062c27d072a5412051d0eb21d213f47dd408b84322bf2043c25b00a21c32008c011037901f6008880880ef0044417405b8022210a02ac485043d010638f80410735013e027942080830d2c20f80410732042421040418732016c18092b50a3a0664020853902a61dec0b38d81031a069c08480a304fa539c03b8aef0ede0b8c9ef82331cae07ec13794190c4612f4330806d00a901de3098bc680ab40dc7e48a13227d01061cc853903f601dc020833f060601f41cc819d1da20f4402a896e808301dc0e8839900820c6404340778a7207ec05180a9256a24bc1bd405b8336022a024c1ab0936127c54b40339aa2252a008c05b0022084c01988270091016e019803b00124f84024c05b0022141c02480330832038c2078ec3096e37940628e1d1b6216fc03b40c5809200442078ec300b6050c0c98e60802301240198011018a51fc74040c581fe1ccc413803280b700cc00880c500b651fc6b5405b818a00cc02d80a30066020404180410022555c07b852305de0bdc7488e871c06390c1688e7280b7004402d88d5002200cc02080f71d220bbc17a8e4301b2397a07bc51b2b01036639980d90066010407b86ed026a236443d82cf060e03e453d8dde80b70364019819b0d82016a06cc049028a0042062c049006603146b8897d018a1e640718032818b103c06280330012038c39840c5809250840298419006649e4ad3807985425082033c00915d90126200804901fe08c2024c04901fe3a8c25b8df9075222dc42881151b95012607f804900ce1004748406781fe019c200873280cf019c004801100f2537411a407980124f4c00481fb006600ec1f4873928a9019e25b80090802004428984eb03f600cc01d80ff0bb2175c6ef8e97075222cc45888eb117601e4ad38167043616c42d984430f1a3a1c739846f06ce065c0c58103133a24bc1a340498802004403384eb09e60ecc06281350091019e200803300ce234443a83a901fe1ccc6ef803b01c6359a062c8d110ea100400888d501b1019e20084c9026a102407d80c500cd03ee0198d6b124e363a062c0110a460bbc721406780220ecc024c2ef11aa390a019c033080204ea019c0330482019c0b780c5027601240b58d710a0e06442da856b01f60ef20c8c13b00660904033816b0092088407dc4591d91019e01980c5048204ec033840f0802363c2e68d7080cf012409d81c508b205bc12080fb095e12c403340fb8366031409d83d90bba32bc1af852680cf012409d81c508b205bc0d980330482176425d846d08d603ec15f806719761fd439c83c9062903ee024813b038a11640b78dd101f601bc06285db06ee331c0c8822716e9019e6e880fb00de019c2ec81bb0f5e0f140c28b0b18b62a141979466838b0a040198241071604ea0d9c0c5038a04ea019c0c5027600cc0d981c58a0e13fc6c441b3809200cc13381b3083a22b445180c50276276c0ff8d52836700cc13380c5027601242ec85d71db635dc0f181730b6223ac45389db1b6900ce0b781f90b6e16d42c280c5027601240d9844100de103c01985071ab900ce024813b088201bc0b782410066004438187bb0f6a177411b8caf1982088c2578cbe836705bc0fc85b70b6a03140c882410b0a04ec02480110e06019c3da85dd036606ec3d78d7703c63b9422c806f16e632bc6608171095e12c43c981c51bfe24d20fcc049027607e4110c16f048204ec03387bb0bba17640d981bb0f5e01bc65984af09623334542840f267d078e062813b0a0e35da0b7c5d90bae17740b7822119b905be2ee85d703c632d42ed8cc514060a3c127858504ee090400887030f6a1ebc14a82b108e20fc415d93ab18ee05bc2dd8cd306e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2406d805f01c603840258253054600d4057827d00f60bc4008407b8106040c4a486170c3a183c21888bf0aee0764b1a88cc806b038410481ba8023010c24c80830006012c12982a301c6002411e80af0022001c20880b703fa452c86b90992206450c7e694830cf61bb4423819f119e44bc03d84eb27f65642008c04301061264001804b04a60a8c0578009019a08f40378011093a00d420891891fb6427c86e863325ae0a24564403580861264001804b04a6004400480cd047a0274208806f093a00d491c80a3219d00d6037803510be0ffc22583db108e482c467807a806b01bc24e8035202e3ed4051c633051253e201ac0350416212c43782c30512434485a863328fe53fc869409d80de010c24c80030106012c12982a3002202bc13e8009047a10447df90fd21f6027422588470146233c06c40a389d64fec17980a28023010c041849901c6000c0258253054602bc004801121ee43d48498fbd0d7e191c01a818a8023010c24c800901c6000c041804b04a60a8c05780ed047a07f40089227219248cc80686ed0c6619ec96b8847119e067c90084f300f5004602184990012038c00180830096094c15180af01da09f411e862d041a010c24c80e30006012c12988470022403c1228fb2802318b402184990006012c12980e3019a08f4078922900220bcc91b40f181e2212c485886f108e233c43986bf0cf6091456682c50d1a431414687e30dd61bb45c383632946270427593fb216103b67eb917b213a45f486d8035034e23c2057c279173101eea51807b0a6215747558dd680970384071800901062d6c0dd859b17da06f2021d505000600ec02f80e3009609844a8804307c6499c307823e8087038c004804302da038c004806f0156035a025c043009502ae1329221086a47da025c0e32af6002400e80d72d523382023c40d080e474421c91d68087000ca8286630086038c07089d300be469412d82612ca60d4423f807f2ab9010e01d8dd900760f8c02380430006038c02584090822001c8d1806f0d7e094c2218eed031647fc01a851f1ff9012e07192670c1e181c33180ed2781011e055804701c610242089202808f375483e40438cc6000c11e8047022e0464ad3808123fa46a48788253008644d486182f100960a248028035015d046607184112429045e93386070c1e4f041a980e301db03b41a84047808e02ae1a992670c1e00ec1f1819900a6038c4a8823e808f000c01d8047040e0204055827901c2166c0dd947f0601011e001950501c6011c8d384072341011e023823d04a6296c5938847048a42fc20390ba81f3354419140f78fea25c2077c687028100e67428ff90a1247ea017c02f007200c47b8407193a6366a017c69920c900b64e98071005e00b420b80710efa00ba076d0790d561abc23b9496805f1c447a2802f1f4d032616d806e812b23243f5871f072e1712034c2af196e124c544406792fe3a7a02ac7e30776175201bc31b0d0e065200ccdd300aa006403c828480334fec02a851f0a3200dc001805f00320ff4033953f00d214643e0853d25260f92034c01d0bf9019e02a80670005006602a816900061b0414280190b360cf45f440558efa4fec2758055012a21640344095806e01d624296a90df101569fd805500ea50d40944075a7f600dc10d812880ab00dc3be93fb09d601540e7806982b62acc82f91cd2392001c01a818b0c0220fa033c6c11016166a01bd4990c12019c01b82850342038cacd950527a6002c21884d901fe12fa033d4990c7e01a201bc285006e019c93380698c7a41e2033c2852cf600fc36094990c12019c0298199005624941a980c106a2038416992b880cf1b04b4c94dd13ed00dea3f8284804f01bc00340138c6611f2008d4ff1429002e02980f6800f002c89f8dd300263f240b680070286000c12c910c800f447c81b863902da00240098249001644fc7e4800704b20ba41799101222603c43258a0701f23d62003d037001644fc0b6863b00263f2488f803704924434008882302321c1c08b80eb01e244dc88082ed2226001c0b891391eb2025401d80c9131d0046426885f047a06cc08d400b8986004400580131f9214244f98165140e002412c80f908990046005911f206e18dc0098fc9006a14248868165028600444f98a150672213c4268a07104a236c4818cdb2d0a049c29883730fe2156a008c00b02ca12dc08d400b80ce002c3be811c8017004c7e49037006a019c88681430c6e259c89b870305fe0b1c2848e25142a0ce4a548847109e213400580ef01da216c4128903110a045c093870b066e009c0ef92650c061b8c1828899113a0b5443f801121aa0c5c149826880cf40dc31b80131f92000c11e8a15109a240c01a85090efa44ec0e2812722261e2489e401380ce130c0099037227618b4034913f00ea4404a4a892310a22c9a03ac069227e44f42618013206e0bac889878910220272034c8d500ce05b2009c06702da13ac0228013227214049e2913e8027078c89b806703a2047481b80131b06182cb40855d2bc244cc89e8f5900d2580c03a818283c713c446a913e83a3074489b84ed09e244e4213913e83a3011427582f52b0244fc28091392bc246d2033c1e3226e019c27784ed03ea447a033c1e3226e40dc033913f0dca18dc3858923007a00243be8851223e) (ReplayFast.packedGroup 6 0x2b3c214832b065e3e5c5dc411b959e07ec25d855117ee1c740eb968b0da20d3a08cc1171686046459e858f16821c7c29d4119822e2d0c09f806a822f168c6c34101967e06145a040f3980206145fd40f1a4fa4dfa076c73b0e4a0cfca3640d98b5a53441b993f081af061c38740d5801212fa05bc00f029900d601a800281571c740d2400d80520032051c21d04e9027e34585a70b2257aa04ec5a12af9026e3f095a8812b1c543918954809701bc0258b0f012a2c4402a8b0d1aaa2be404d8135288a04aa04dc09d012a2c446aa8af9013e028c1b78af104d62b7404d805502c22c340258b0f2cbe206cac98a3c813f026c6aa8af900aa2c34037809d26c5026e04a8b1100aa2c342ce8b070b0a026c04880b68137025458880ab0efe1e3402a8b0d013e05642c281a900de355457c8055161a4d9c44a8887113a2074051825d00962c3c51e809b01aa26bc0da80d915b902ae0518d5515f2015458680951622012c58780d7147a03b41b780ab15e20244135834d15b903b602a804b01ae026c51e8095161a027c076809100aa2c3404a8b110b3a2c1c2c280b681db355457c8055161a0254588804b161e01bc9b389af15ba225444389530f66028c12e87df270206d406cc3571d8a2bc206bc09d00de355457c8055161a0254588859d160e035c9b3889b1226225c487809f02c2012c58787df2bd61b243d986630f221c0c4db854a815702545888055161a1674583858506d629ca051c0a30096015458a806f039e001a051d5930156028c1b58282814701540258a3d161e355457c8b0d00de4d9c4d780a2816f0e5453940ab9aaa2be402a804b161e025458887df012202ac0538a3d013602dc06c93030145036604880ab012a2c440258b0f014e02dc51e8055161a1e346ed80a2816f28f46aa8055161a0254588804b161e01bc58281ab27a21e347a840ab812201546aa816115f22c3404a8b1100962c3c03780ab160a2c5434d82df25c657ac2ce8a3d01ae2c1a055c09100aa2c340258b0f26962b741a680a71479027602a8b0d0096129c5874055aa96015451e80b7026a000c06c8add01da085457c804b161e02ac57c81e900962c3c4bc806f26e21ef4195809d04b6055c1c08525130103b60258b0f0d3a2be4255806f053621a440e8dc92535036600180b7026a07cc025805500de2c3c51e84ab000e12ecaa58af9012a2c444bc940328324d2c14f8af104520974136876506de0b2444a8887271e1b3c9dd8b0b291616e4048819c816f012c02a806f161e28f425580070976552c57c806f012a2c44932889d103a238c56e940301e21d94578405580aa01bc05b84b12b164ee4004816c816f552c57c8055160e0254588804b161e01bc582869b0922001cac981350b5649941b98897098634e44878ac70cc61fd40fb806101be017c9fd83832bc61c0c97a87610682573202dc4890976001a02ac05b00aa28f4aa58af903d202dc0258b0f012a2c44037946b026a49941b98e23160a036456e80cb01da34e43d980f180962c3c037940308a22bc2076c04b161e198c332875b08ca2b1a06cd54b15f20254588946b026a01bc9328055147a012c0558b0e80b7552c02a80b728d604d457c809516220dcc51e804b161e0cac0f487df00de0d2c56386651042519c4ff8d39055a2b7202ac0551aaa2be202ac05528d604d202ac0d7073e0ebc0258b0f01b212c4582869b016e025458887df00de09ec9328d39112a198c3fa856126aa2c2c2c2876300aa016c381872d0ea9036605b802681af0254588836f06e62bc409a812503dd02de2428d5515f202dca1a8134816f12140258b0f095628f40fb84eb012a2c44037926506e603cc58585b50be1028e9a58adc812b1fac05183970e3e2bd4b0789990ede2c2c5788095065602dc04481530b8e0de205bcaf900962c3c03783b7112a221c0a8938e815712ac44e881d11c5028e1c6804b00de4b94975809b00cf12fc003404b80961fec033954b1619019e2f38ef906f20d24239404b80962c340c78af9003a28f44bc806f0952028c9548941113a3be41bc858511965a2c39c87212c76019ca22809f09a2511c2c981cd07d2104c7268b048147012c586818f0656220c77c409d95f201bc578808905920104588404b803a28f457c806f035a12142578b05013a1ce439d8b0915d20fac02589d1158d027600e81ad095e2c14242809d031e2be451e80b500de05ecae98b10813b02740c7832b0ae62c244eb8549160d02760c7832b0ade2da2033c09f00ce5112041c2a70f9a09d439a884480f7193c1b2405987d647fa025c0b5065a1ff4a3388190f5a4d2200fc01f29ad011e0018011065600245ad804b008e02842cd404b865600245ad80e100be036c0808948808f0044195833b00060044195800904b6010c0198047045e012c1958bec8097038cabd800907dd011e071800300220cac021800904b600cc025803b00be08f411d86070c8622fc313820d1092200c02c956700de011c0554059847a001c06b94e31c51012e001801106560024071804308fe0cac12d822b05fe51fc1f740438076020c24c800901b6017c07180e1006a2d6c12d802b0b36010c324831b015e0b4c09c847a808700cc02186a10549010e02186110c32289455d82aa808700ac2178d612d3227ac02c4011800600ec02180830932)) (q (ReplayFast.packedGroup 6 0x199a018c0b5040200c2015c011016a004c933860f0c4a181c9dc84eb124e51fc05080a709860064070800301b6039401a8911000e011c07581032106505c7d49087034641fc2048073079a41bc2ae864703324f041398045204500461ec802701ce00ec070800301b6039405380a1002202bc10282530056040c02140af87b2130c0738011014200d405a80070006002406682a3015e096c19580f32106408c34a902f210a03545664011816a029c001800901d22ac4008825a81d3029c07280b5040a011c55840e7801202d41ec840f14d1009e05a802681c7002405a814101bf02d40b640c78d660bf2062c18d009236fa04cc06d15cd0236345804a80f70d2c6cd4073a9f6108c266406d865e303a029c9ef00f501162f1853d24de14fc3a081c905cd0066036801309862354029834b008a496c03988d52c262bbc684851f003234bc50f813a80e7524c47c4053808a014a036c01311aa01141788053a4b61d6a017c6291335008603993ff1dad004e05c8013000e01a40364013800e1b0c06f80990026001c0a080c504a60082009c099017247a406f8f7110c209bc06380c5047a0a1c04681fb000e24ac832802f04b620ec029822b109e212c412886f058647aca10801313863fc416a809723da49cc8f2409981320a1406fc0b9011a25f204cc00701be02640a040dfa0ca47ac062823d23d209e487380df0172001c59388471142091485840df84f2031405c825b00660bb43ad40d5848a21aa062c0b900da001a05cc003017219c446640b980162332046c0b901c200bc0039065000608f400491e90422212c43780cd04fe47ac0a0805b011a0ec456640b98006419406280a7017200461958010818b00248f49065000e3dc4786953f10760b5c466965305c204249b091ea8173029c004805f16b6011a05ac009000626240718aeb01c609fc05a8dd30006018407180df01ce002439280cd2b260254142837f070649fc11c8017026a012c0898f351f9a3f1c10b8fa0816b1c7c6e987250006002402f80e301be0254ac9828506fe096c13f927f024213dc2e94089a9a6139417d405b81de09fa024c18f001500a63378914804708aca0c401780060d2c0258169018a322c0118a81002e32fc2558003047a01bc014805b02f23162014c0c51916008c5408017197e12ac0148135001a207c08b866319ce3302014c9d300462a040628c8b0582005c65f800313f615447838355197212ec2b981d70cc6260440f836926960032011c9d30052005c65f8023092232bc0608485058207dc0628c8b000627ecb1b8061057203a409a808900a202841b9815f006a24746604029802e32fc0118491195e030424280c51916012c0f280290d3a0b040fb800300de4dc444a886700c20ae407483e3042a12dc05088cd052e00d412e8032804700a4160806f000e12c465780490172008a024c0c51916033c660959306e604d2011c2c100de001c2588caf018a322c02581e50052005c65f93710046227433188cb252215cc65c4017803a2a040018671002e0124249963d195d005e0628c8b0096000c3388017065e379c62c4017803a2a040628c8b00de000c33889fb06f258f465780b502f6005c66040c58006020ca758cbc8117598409a40838ab2012a040c4b901f6448a034c67100170204005800901ea51a4a82400b810200243be8069011600249e9827f096e5064142835d29ba064c508800b0fea5084041408b801212dc3be8069283209fc9e98681073901a613f84bb00d204040374069897601a40034081810219bc0014081896e046400480c50006002408c80812b4e035408d82790efa19ac08e808b00421a1c4e58d26823b002407a4119823203543be82a904ae3e0413f8b29011a1a1ca0c839c8237002472b41198012395c03780d5000d03c60789264822f0ad405981dd1c0a4992034cb2900d10456593811529063fda023c0db01c22524081804682130cac0798101965209fa079c0a70021022e003808b00dd00e63b88775049900c68438191000d00068a6909101e63e740188001001204240808117154e47ec1078401109e483c454805307be48946d294210071045e3be80008213000411e82a8820348dc000840b0efa47ea000d24102021d6c92081170212000c030805f019a42440798f9d248220ec4278815108e233c20791fb02ba48945068445142e4fec91f853109d61444142923b29460b940004109a482103c20491fb06a6483a079c0f324820424acd8053022f1024907410981e649040718101882248da079c0092b36014c907877d080247ea068d557007a08b203dc615143201ea055c0ab008202ac068819b0b0a51a2068c0ab0b0a034408481250e4a514421d40d1a8d602ae08080ab086e03445a3859501e62d02068c101015616b42cb80d1180104060558753167a16b45fa40d1815610dc06880f3955a15742a8810081a302ac2d684370aba03cc2a88ad48157045c08c85a901a21ffc0558bf081a305fc2c28dd10b0a04642d4859701a2046c52b8097093e2f3c5f984290656267c36a411b823216142d485970239034608d811d14ae025c24f87ef13ba17bc56581bf038612bc9ac8be708260c6c05a80d1103223149f286a90019047608d876d0fde1c743cf411b97de296424f809712c6296408d84af17fe0474aa78bd2823b) (q (ReplayFast.packedGroup 6 0xd5c3b38c69020a097420980ab0246023a053c549007d00ae056800b0102011c050869d0056012c2d380a7003e127497440a7870a16e488a402b8102011c34e80a1008603344c5804a8017008c1b780750102012c015800a8113055ca1687cb127a0b6413592cf107a02a40e5402bab6e028200dc0810fbe008c04480370ec627940d78147029e313c0aa80750142029c195826b00564b3c1c2801b27ba08ac06180af01ba541a044c37302962792027c081008603344d3404d8942012a012cd0700950086010810f0405008697088f5258e07ac01081110049000600094fb245100f607080fa800f001c001834b28d600f402081691e0e003c02681d70aa233aa003c00328d600f402080d3163a014c2558007001e0d2c02693410eb5013600781d728d6578c0598031009e01340c48089061100f6aa28041017e036407f803d023e0a443e186b3008a4e1207fc3950fea0d2c03e95071dea02ba005c68b0015037e07f80de81b303fc06c40bf81fe02fa053c0ff014d040607f87aa81f703fc35a40a181fe0282043c0ff010d020607f808081eb03fc61240f381fe2b92078c0ff188900d607f803481df03fc60c40eb81fe311a074c0ff16a9039e07f8c0c81cb03fc4e440e381fe2712022c0ff0089004607f801081af03fc61940d381fe2cc2058c0ff1895001607f8004801702c48a5800b01a6102489840b18efa002e89380ff081e002c8a540938d561a2203ec66b0a6900e60258559192100862d292e111ea243c96388f3110e23f425687e107422dac935814917b21d9444780930f261b9c096803900fa02c401040c58e3e031205bc345030100262cb80088037006c05b409d89420272059c0d7006101de9578af7107e1c2c6b4903480730e940598076805f0a744aa4005800a00ba00bc0170071038600b8a7880f3001403c404f800a013a06fc005032d018e002806281bb005c76840db800a542206cc005056d035600284ce81a700141a940cd800a15e2063c00503c1023e00b808e81830014a6e40bf800a24fa05ec0050a8902d600b8a20815f005c4e140ab802e2672053c0050989029600b89808147001452740a1800a1af2048c00527a5021e0028e56810b00145204081800a292203fc00514c10196002806480eb001451c4073802e188a038c00514d501ae0028a4c80d300145384067800a2992030c00514c5017e0028a3e80a700145254047800a28d2021c005148d00fe0028a428077001451b4037800a28c201ac00514dd008e0028a3a803f00145224017800a07ea007c00500d601a4392800f13a65132007c0d30086003c002806b0fea53749e98045002e58b400f803502ea13dc2b987a8803f11bc12f80a30f9a0c8401b82a5010d005e0228043007e00ec01e800529ba01ac2f6801f0102136c00b401f8bda07040df806f003e11ac083401fa9d607ecb198235003e0d2c48a80230cfe22d2022c0050975010e002806b00d20014032805100d600d64e9825a803b336c00e4031800a5082017ce5700cd004605a84be8013077c13180f106e6111c6274005800a000c004802f04fe094c01880e2801302d40088009006a4feca4c80430df2530c1a84043a93218249fd802f2a1a000c13f80b500c254fc0fb81b725ce0214a49851106b202f201ac003005e001413f825300630a141bf8906800b05a4004800501bd00be00180a1006a00c4004802f16b6037417f402f80220014004832b01e600ba018c005001202d46e9816c805f104481c4027804e00bc207818f1f1900be0058f8d081e009e7b8877d004e3e342048f7c804f00441a9401d95ae096a002c005002202d401380bf1d7e1be4a0c81750006031c030933b001200740378391082e3da2013c005016a2b1405080a5004e50649a5847f286611ec02e826f124a3584185402780ea0042002c027016a000c0308009000a032403883e2800b009c008806f016a000c02f80612a7e0024208840514d2001490583e315a2285a013cd55004e0074008806f093a000c0538091016a03840188b0116da30940ed83a5005e0dfc1cb8c73195a05242d68bd91062221c9e4828b00fa04c40998c5500fe3292018c01100de127401380a70086268c0184043804e0024008806f093a000c048802f06fe0e5c01881df16b628bc4ef832b02920362018c003005e09e407080a1006a002406080a7016a244408189d304b6010c019957a805f028401a86c101ba0d2c17c4027803a0044037849d0006121c05280a1014e024405a8ce11706326450781f700be002406d80dd122206ec081802705f20c040ba947f04fa0c74466895107ee273c2a0402783be0dac1bf839718fa338c0a487650fc616b406c8027027900ae1358e952b71009e19589be8023009c05a801109860064009802b14021df49fd949909d6189431f802f0a2200c4107884d1092240c401804700a648b48059231008a21c2029c45b0bea3e42023c0b5098600640098a01293218949fd802f0a2200c4107884d120606dc31f860f09d63e3c000900f245e02ac0b98127025e15343bd805280633d24842845b210100be05a80130efa00bc841840920de0664a9f8c68805f02d400994990c7e18949fd84eb0efa006450084c3041e00c4806822520121b9401740319092200c4268903016a00c4914922724561c2c022c1270d16) (ReplayFast.packedGroup 5 0x168404540218042033c0584021804203a4011946b001a155c079402381e603ac012802101d21dec0058385007e000a010c0f3006a0084073832f006603ac0118242806703cc00185510aae03c4123800c8043297c01080eb06e6059c07987e3006a07a400180ed001a16ac08981c701a200ac3b28149281e295416389be80431dec00181c70017002c2ac8ae6801700ac010800b006a038c072803280173554aba802b007600dc4d889b5169a0dc40058ada806f1d941b79661006d00ee6aa957500561d940518042804300ac3b28d55007600d4030802106de010e04e806680773554080802b007603d41b78043001a035c25189c7065601161ca81d480870dbc3b2859d03d6035c251809b138e23d4195890f0f261c0c8da80792a0d00ee0158d55007600342ce80430aaa2b6a021c36f24ed00ee0f5802b0eca179c6aa8003007600e404e836b007f0d2c0ea403b86de0af44dd8082806f027409a403381d2008c34f402b8056305c2ac8ad88057033c60d954b00562d2ca35800d0aae2b62015cc1101de01fc6838c12804b15540064023894612b406b402183d6079c004401f95ce0094557401b8066017432f80f9005e08ea005c1490fbe12b42d28020801300fc040804b0046010c0058037018e006c00f80091aea0dac6a04023819e014caa5800980960204345803b0036007c005803700460dcc0049395014200ac02f403b8036007c00580370b3200fa00dc045090a006c2fb804501020134021401b819e014c0058037003602840119265112e243c44a8867113a20dc44c887f06e6018c04087df008e1a7402780750b020dfc4d4847904ba00ec1638299036a06e4025868b0b5a1e5c0be87950e0604343d8830306560c4a027c0cf00a6002c01b801b0142008c9328897121e0dcc04083ed0095011604080cf00a6006c023800b006e0114021954b00460dcc0469326808b006c06780531aaa002c01b8023014205ba00dc01b007f033c029401b8112002c01b804b0b5a0204345804f0036010c3ef8bd704ba02140c285b5007e015c9a5805f008a0162042c00b006e0dc42d680811a1a24d446187df0d162f5c12e808526861172044c1b100e9013e00580370102012c06f868b0b5a00ae35980cb01021f7c005803726964e6412e8bd700e9006e040804d001602f401b81b109ea01d2005c00b0082014a005c1f10096002c02185a101021a2c25083950046013c47a890f017601d40158085024a1c9400d89410112028200dc32b2a0d002e1ca804b0102033c029868b2a8a1fd4a358085014e169c005802b0e7201d4ada876507f6007c49a892d0036053c44988870982)))) (q (q (ReplayFast.packedGroup 4 0xc00b801f00d201ac03882430656058c1bf8525050a4fdc05280da803f001c0f68021094e597c47e889f0012000c3de81c7003e2d241978aae803f002400181c70042001c07e96610131005e00381ed0042129cb2f800901fa0dfc00388f5258e005c2a9800c802f000c1a5800700421c94181810d002e15645739661155d005e03495c500d5002600380cf0015001e0048c3100120154003946b0049001e0048c31006600840038009026a042c44a888706e61fd4001834b019e0d54014807d00e6005c9e4802b06fe071c1388c0921c20cbc00f401780060d2c03e802900e600240198021000e0dcc25a8c2902162274449825d0c0a4dfc6178017084a024a019c0670013000c004800d009201ea004c0330aae0022019c021057a00cc00240358696011200cc003001a0f6c0098019292e0d2ca8340338042001c68384a5057a07a434580cf000600cc01a800d003e01ec076866316920cbc3624035800e00cc0108d070aae2aba019c021094a0af40f4800328d6003404f836f00560d2c0ab83810a4a02942b980250a922b82012c5570019001e1d780cf0042009403480bf189230d40f493710956227440e86f1000e2d5a012c36b018a312461a836b018a2b9c003836b018a01a401084ab00062d5c04b836d085200ac0e3806c8047) (ReplayFast.packedGroup 3 0x164c987f501ee0c42000c049026e130c0248115109a240c00880870026189c0018091000a035402d806f0282032401388cd073a0514440816b08b211d404a800080134c4403b40079aaa001c0048003002a155c006953d0e72002a00ac00715b5002e2a88c208013005c004801506fe002a00bc009000e355403080f50fca00541b58041070e2d340158149127200e200ac003002a001c0e94009800e355461140078012000c01a80070bce004401084a7001200640414009800e002407e8017003e0084012802316ad0096003800901fa005c00f80212cc2168c61a401f80d216940354017800e002407e8021094e)) (q (ReplayFast.packedGroup 2 0xbb400d400585c201440188137018215cc002801d001e02e2003c0b7000d00560178006802702540034001800232a2008c28714f9003614e800680170004008817680030004024803100f2014464382e08003274c0b4800100920304005830306fe0012005c00f0015001600282fe801715cc001801d1199) (q (ReplayFast.packedGroup 1 0x6170823d06fe04dc048805101aa00c4032802d000a002c320827f007a00040068015000e004c37080b500de0022000c64106fe004430c80010eb6) (ReplayFast.packedGroup 0 0x30696012400080d50509)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30436 : (runProg 6 (evenMask 217) (s30436,get4 s30436 0) p30436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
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
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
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
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h68 h76 h82 h86 h88 h90 h100 h102 h108 h118 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30436 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,Z7144,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4602 u102 102),Z7779,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5306,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2515 49),Z6310,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3579,(R Z7274 u82 82),(R u65 Z226 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z4869 u102 102),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2028,Z5692,Z2028,Z2028⟩,⟨(R u113 Z2739 113),Z6535,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3771,(R Z7494 u88 88),(R u65 Z446 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5009 u76 76),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u44 Z2148 44),Z5865,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2961,Z6650,Z2961,Z2961⟩⟩,⟨⟨Z696,(R Z4096 u76 76),Z7620,Z696⟩,⟨(R u90 Z1532 90),Z5168,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2345,Z6146,Z2345,Z2345⟩,⟨Z3186,Z7009,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3412,(R Z7180 u82 82),(R u65 Z28 65)⟩,⟨Z939,Z4684,(R Z7815 u118 118),Z939⟩,⟨Z1896,Z5458,Z1896,Z1896⟩,⟨(R u113 Z2538 113),(R Z6371 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3620,(R Z7330 u118 118),(R u86 Z276 86)⟩,⟨(R Z1176 u88 88),Z4891,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2044,Z5737,Z2044,Z2044⟩,⟨(R u63 Z2826 63),(R Z6562 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u90 Z495 90),Z3848,(R Z7525 u88 88),(R u90 Z495 90)⟩,⟨Z1388,(R Z5043 u76 76),Z1388,Z1388⟩,⟨Z2181,Z6054,Z2181,Z2181⟩,⟨(R u124 Z3005 124),Z6698,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨Z717,Z4174,Z7652,Z717⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5211,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2362,(R Z6182 u82 82),Z2362,Z2362⟩,⟨(R Z3225 u118 118),(R (R Z7039 u82 82) u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3464,(R Z7218 u82 82),(R u65 Z66 65)⟩,⟨Z972,(R Z4744 u76 76),(R Z7852 u118 118),Z972⟩,⟨Z1931,Z5493,Z1931,Z1931⟩,⟨(R (R Z2593 u82 82) u118 118),Z6410,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3670,Z7374,(R u79 Z335 79)⟩,⟨(R Z1204 u22 22),(R Z4922 u76 76),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2083,(R Z5801 u102 102),Z2083,Z2083⟩,⟨Z2875,Z6590,Z2875,Z2875⟩⟩,⟨⟨(R Z562 u76 76),Z3885,(R Z7553 u88 88),(R Z562 u76 76)⟩,⟨Z1425,Z5068,Z1425,Z1425⟩,⟨(R Z2238 u108 108),Z6088,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3061 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4350,Z7705,(R u79 Z743 79)⟩,⟨(R Z1654 u88 88),Z5247,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2386,(R Z6219 u82 82),Z2386,Z2386⟩,⟨(R u127 Z3249 127),Z7081,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3522,(R Z7248 u82 82),(R u68 Z179 68)⟩,⟨(R Z1044 u22 22),Z4801,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1978,(R Z5624 u102 102),Z1978,Z1978⟩,⟨Z2645,Z6459,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z390 68),Z3738,Z7423,(R u68 Z390 68)⟩,⟨Z1280,(R Z4960 u76 76),Z1280,Z1280⟩,⟨Z2130,Z5832,Z2130,Z2130⟩,⟨Z2912,Z6619,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z659 79),Z4028,(R Z7595 u118 118),(R u79 Z659 79)⟩,⟨Z1494,Z5131,Z1494,Z1494⟩,⟨Z2303,Z6120,Z2303,Z2303⟩,⟨Z3124,Z6962,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z762 15),(R Z4518 u102 102),(R Z7746 u118 118),(R u15 Z762 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5281 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6256,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),Z7117,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3325,Z7152,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4628,(R Z7792 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5434 u102 102),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2526 113),Z6334,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3591,(R Z7287 u82 82),(R u65 Z237 65)⟩,⟨Z1130,(R Z4873 u102 102),Z1130,Z1130⟩,⟨Z2032,(R Z5717 u102 102),Z2032,Z2032⟩,⟨(R Z2750 u118 118),Z6540,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z452 65),Z3810,(R Z7503 u88 88),(R u65 Z452 65)⟩,⟨Z1344,(R (R Z5023 u76 76) u102 102),Z1344,Z1344⟩,⟨(R u44 Z2152 44),Z5891,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z2988 u26 26) u60 60),Z6662,(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨Z704,(R Z4106 u76 76),(R Z7630 u118 118),Z704⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5174,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2350,Z6155,Z2350,Z2350⟩,⟨Z3195,Z7015,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3432,(R Z7187 u82 82),(R u65 Z32 65)⟩,⟨Z949,Z4698,(R Z7821 u118 118),Z949⟩,⟨Z1913,(R Z5473 u102 102),Z1913,Z1913⟩,⟨(R u49 Z2543 49),(R Z6375 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3639,Z7336,(R u86 Z290 86)⟩,⟨Z1181,Z4898,Z1181,Z1181⟩,⟨(R u36 Z2048 36),Z5747,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2841 127),Z6567,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z507 u76 76),Z3866,(R Z7530 u88 88),(R Z507 u76 76)⟩,⟨Z1393,(R Z5048 u76 76),Z1393,Z1393⟩,⟨(R Z2185 u108 108),Z6063,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u90 Z3010 90),(R Z6703 u118 118),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z721,Z4238,(R Z7665 u118 118),Z721⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5216,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2366,(R Z6194 u82 82),Z2366,Z2366⟩,⟨(R Z3229 u118 118),(R Z7046 u82 82),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3489,(R Z7224 u82 82),(R u1 Z102 1)⟩,⟨Z981,(R Z4748 u76 76),Z981,Z981⟩,⟨Z1935,Z5505,Z1935,Z1935⟩,⟨(R u49 Z2607 49),Z6418,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3684,Z7380,(R u79 Z344 79)⟩,⟨Z1247,(R Z4929 u76 76),Z1247,Z1247⟩,⟨Z2105,(R Z5806 u102 102),Z2105,Z2105⟩,⟨Z2882,(R Z6595 u118 118),Z2882,Z2882⟩⟩,⟨⟨(R u15 Z621 15),Z3978,(R Z7563 u88 88),(R u15 Z621 15)⟩,⟨(R u124 (R u90 Z1433 90) 124),Z5089,(R u124 (R u90 Z1433 90) 124),(R u124 (R u90 Z1433 90) 124)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6095 u118 118),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u124 Z3101 124),(R Z6910 u82 82),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z747 79),Z4359,Z7715,(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5257,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2395 u102 102),(R (R Z6226 u82 82) u118 118),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3253 127),(R Z7088 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z3542,(R Z7254 u82 82),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1049,Z4807,Z1049,Z1049⟩,⟨Z2002,Z5643,Z2002,Z2002⟩,⟨(R u124 Z2678 124),Z6478,(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨(R Z403 u88 88),Z3745,Z7447,(R Z403 u88 88)⟩,⟨(R u90 Z1318 90),(R (R Z4982 u76 76) u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2135,Z5840,Z2135,Z2135⟩,⟨(R u49 Z2927 49),Z6626,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z676,Z4040,Z7601,Z676⟩,⟨Z1499,Z5141,Z1499,Z1499⟩,⟨Z2319,Z6130,Z2319,Z2319⟩,⟨(R u127 Z3151 127),Z6975,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4528,Z7751,(R u15 Z766 15)⟩,⟨Z1765,Z5288,Z1765,Z1765⟩,⟨Z2478,Z6264,Z2478,Z2478⟩,⟨(R u63 Z3274 63),Z7121,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,Z7157,(R u65 Z20 65)⟩,⟨(R Z888 u26 26),Z4646,Z7799,(R Z888 u26 26)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5443,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u113 Z2530 113),(R Z6350 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z247,Z3602,(R (R Z7292 u82 82) u118 118),Z247⟩,⟨Z1136,Z4879,Z1136,Z1136⟩,⟨(R u36 Z2036 36),(R Z5721 u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2777 u22 22),Z6547,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z470,Z3827,(R Z7513 u88 88),Z470⟩,⟨Z1362,(R (R Z5028 u76 76) u102 102),Z1362,Z1362⟩,⟨Z2167,Z6030,Z2167,Z2167⟩,⟨(R u124 Z2992 124),(R Z6668 u118 118),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z708,(R Z4120 u76 76),(R Z7641 u118 118),Z708⟩,⟨(R u86 Z1541 86),Z5180,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2354,(R Z6162 u118 118),Z2354,Z2354⟩,⟨Z3199,Z7021,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3451,(R (R Z7202 u82 82) u88 88),(R u1 Z41 1)⟩,⟨Z961,(R Z4733 u76 76),Z7829,Z961⟩,⟨(R Z1922 u102 102),(R Z5477 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2547 49),(R Z6387 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3645,Z7355,(R u15 Z305 15)⟩,⟨Z1190,(R Z4909 u76 76),Z1190,Z1190⟩,⟨Z2065,(R Z5790 u102 102),Z2065,Z2065⟩,⟨(R u127 Z2850 127),Z6572,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z518 15),Z3875,(R (R Z7537 u88 88) u118 118),(R u15 Z518 15)⟩,⟨Z1402,(R Z5055 u76 76),Z1402,Z1402⟩,⟨Z2189,Z6070,Z2189,Z2189⟩,⟨(R u63 Z3036 63),(R Z6711 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4325,Z7672,(R u15 Z728 15)⟩,⟨Z1617,Z5236,Z1617,Z1617⟩,⟨Z2370,(R Z6199 u82 82),Z2370,Z2370⟩,⟨(R u63 Z3237 63),Z7058,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3496,(R Z7229 u82 82),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z995 u4 4),Z4757,(R Z995 u4 4),(R Z995 u4 4)⟩,⟨Z1939,(R Z5599 u102 102),Z1939,Z1939⟩,⟨(R u113 Z2622 113),Z6436,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z375 u4 4),Z3699,(R Z7395 u118 118),(R Z375 u4 4)⟩,⟨(R Z1260 u26 26),(R Z4933 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2110,(R Z5811 u102 102),Z2110,Z2110⟩,⟨Z2891,Z6603,Z2891,Z2891⟩⟩,⟨⟨Z643,Z3998,Z7569,Z643⟩,⟨Z1464,Z5095,Z1464,Z1464⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6102 u82 82),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u124 Z3112 124),Z6929,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u79 Z751 79),Z4448,Z7733,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5262,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2399 u102 102),(R Z6232 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3257 127),Z7097,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3550,(R Z7262 u82 82),(R u1 Z195 1)⟩,⟨(R u86 Z1058 86),Z4812,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2009,Z5659,Z2009,Z2009⟩,⟨(R u124 Z2691 124),Z6494,(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨(R u1 Z414 1),Z3756,(R Z7466 u118 118),(R u1 Z414 1)⟩,⟨(R u90 Z1326 90),(R (R Z4993 u76 76) u102 102),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 Z2139 44),Z5849,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2943 113),Z6638,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z688,(R Z4062 u76 76),Z7606,Z688⟩,⟨Z1510,(R Z5157 u102 102),Z1510,Z1510⟩,⟨Z2329,Z6135,Z2329,Z2329⟩,⟨(R u127 Z3162 127),Z6994,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4538,Z7758,(R u79 Z787 79)⟩,⟨Z1808,Z5294,Z1808,Z1808⟩,⟨(R Z2502 u108 108),Z6279,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3294 127),Z7130,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3392,Z7171,(R u65 Z24 65)⟩,⟨Z934,Z4676,Z7805,Z934⟩,⟨Z1885,Z5451,Z1885,Z1885⟩,⟨(R u113 Z2534 113),(R Z6364 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3616,(R Z7317 u88 88),(R Z270 u22 22)⟩,⟨Z1153,Z4886,Z1153,Z1153⟩,⟨Z2040,Z5729,Z2040,Z2040⟩,⟨(R u63 Z2811 63),Z6556,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z483 u26 26),Z3832,(R (R Z7520 u88 88) u118 118),(R Z483 u26 26)⟩,⟨Z1369,(R Z5038 u76 76),Z1369,Z1369⟩,⟨Z2171,Z6038,Z2171,Z2171⟩,⟨(R u90 Z3001 90),Z6691,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z712,Z4158,Z7646,Z712⟩,⟨(R u90 Z1545 90),Z5187,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2358,(R Z6170 u82 82),Z2358,Z2358⟩,⟨Z3203,(R Z7034 u118 118),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,(R (R Z7212 u82 82) u88 88),(R u1 Z45 1)⟩,⟨Z967,(R Z4739 u76 76),(R Z7840 u118 118),Z967⟩,⟨Z1927,Z5488,Z1927,Z1927⟩,⟨(R u49 Z2551 49),(R (R Z6395 u88 88) u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3661,Z7361,(R u15 Z320 15)⟩,⟨Z1200,(R Z4915 u76 76),Z1200,Z1200⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5796 u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2863,Z6579,Z2863,Z2863⟩⟩,⟨⟨(R u79 Z551 79),Z3880,(R Z7548 u88 88),(R u79 Z551 79)⟩,⟨(R (R Z1420 u26 26) u60 60),Z5062,(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨Z2230,Z6078,Z2230,Z2230⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6894,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4334 u102 102),Z7690,(R u15 Z735 15)⟩,⟨Z1629,Z5242,Z1629,Z1629⟩,⟨Z2378,(R Z6207 u82 82),Z2378,Z2378⟩,⟨(R u63 Z3242 63),Z7071,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3510,(R Z7235 u82 82),(R u65 Z128 65)⟩,⟨(R u68 Z1016 68),Z4779,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1943,(R Z5618 u102 102),Z1943,Z1943⟩,⟨(R u113 Z2633 113),Z6446,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z379 u4 4),Z3706,Z7413,(R Z379 u4 4)⟩,⟨(R u90 Z1267 90),(R Z4954 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2121,Z5823,Z2121,Z2121⟩,⟨(R (R Z2908 u88 88) u118 118),Z6614,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4014 u102 102),Z7590,(R u79 Z648 79)⟩,⟨Z1478,(R Z5118 u102 102),Z1478,Z1478⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6110,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u124 (R Z3120 u108 108) 124),(R Z6952 u88 88),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u79 Z757 79),Z4482,Z7740,(R u79 Z757 79)⟩,⟨Z1712,Z5267,Z1712,Z1712⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6246,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),Z7101,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3559,(R Z7268 u82 82),(R u1 Z213 1)⟩,⟨(R u86 Z1110 86),Z4853,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2022,(R Z5677 u102 102),Z2022,Z2022⟩,⟨(R u49 Z2706 49),Z6522,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3762,Z7473,(R u65 Z434 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z5003 u76 76) u102 102),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2144,Z5856,Z2144,Z2144⟩,⟨(R u113 Z2953 113),Z6643,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z692,(R (R Z4086 u76 76) u102 102),Z7614,Z692⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5161 u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2340,Z6140,Z2340,Z2340⟩,⟨(R u127 Z3166 127),Z7000,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4593 u102 102),Z7767,(R u79 Z794 79)⟩,⟨(R Z1814 u100 100),Z5299,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2509 49),(R Z6287 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3298 127),(R Z7135 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,Z7149,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4606 u102 102),(R Z7780 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1821 36),Z5307,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2518 49),Z6311,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3582,(R Z7275 u82 82),(R u65 Z227 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z4870 u102 102),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2029,Z5702,Z2029,Z2029⟩,⟨(R u113 Z2743 113),Z6536,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3774,(R Z7498 u88 88),(R u65 Z447 65)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5011 u76 76),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u44 Z2149 44),Z5870,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2965,Z6651,Z2965,Z2965⟩⟩,⟨⟨Z697,(R Z4098 u76 76),Z7622,Z697⟩,⟨(R u90 Z1533 90),Z5169,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2347,Z6147,Z2347,Z2347⟩,⟨Z3188,Z7012,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3417,(R Z7181 u82 82),(R u65 Z29 65)⟩,⟨Z940,Z4692,Z7816,Z940⟩,⟨Z1897,Z5460,Z1897,Z1897⟩,⟨(R u113 Z2540 113),(R Z6372 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3632,Z7331,(R u86 Z281 86)⟩,⟨(R Z1177 u88 88),Z4893,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2045,Z5739,Z2045,Z2045⟩,⟨(R u127 Z2834 127),(R Z6563 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u90 Z502 90),Z3849,(R Z7527 u88 88),(R u90 Z502 90)⟩,⟨Z1389,(R Z5044 u76 76),Z1389,Z1389⟩,⟨Z2182,Z6055,Z2182,Z2182⟩,⟨(R u124 (R u90 Z3006 90) 124),Z6699,(R u124 (R u90 Z3006 90) 124),(R u124 (R u90 Z3006 90) 124)⟩⟩,⟨⟨Z718,Z4178,Z7653,Z718⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5213 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2363,(R Z6186 u82 82),Z2363,Z2363⟩,⟨Z3226,(R Z7040 u82 82),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3465,(R Z7219 u82 82),(R u65 Z68 65)⟩,⟨Z974,(R Z4745 u76 76),Z974,Z974⟩,⟨Z1932,Z5495,Z1932,Z1932⟩,⟨Z2594,Z6411,Z2594,Z2594⟩⟩,⟨⟨(R u79 Z340 79),Z3677,(R Z7375 u118 118),(R u79 Z340 79)⟩,⟨(R Z1205 u22 22),(R Z4925 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2095,(R Z5802 u102 102),Z2095,Z2095⟩,⟨Z2878,Z6591,Z2878,Z2878⟩⟩,⟨⟨(R u44 Z581 44),Z3886,(R Z7554 u88 88),(R u44 Z581 44)⟩,⟨(R u124 Z1427 124),Z5069,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2240 u108 108),Z6090,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3062 127),(R Z6905 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4354,Z7708,(R u79 Z744 79)⟩,⟨Z1655,(R Z5249 u102 102),Z1655,Z1655⟩,⟨Z2387,(R Z6220 u82 82),Z2387,Z2387⟩,⟨(R u127 Z3250 127),(R Z7084 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z3524,(R Z7249 u82 82),(R (R u68 Z188 68) u76 76)⟩,⟨(R Z1045 u22 22),Z4802,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1998,Z5634,Z1998,Z1998⟩,⟨Z2647,Z6462,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z392 68),Z3739,Z7437,(R u68 Z392 68)⟩,⟨Z1287,(R Z4962 u76 76),Z1287,Z1287⟩,⟨Z2131,Z5836,Z2131,Z2131⟩,⟨(R u49 Z2914 49),(R Z6622 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z660 79),Z4030,Z7596,(R u79 Z660 79)⟩,⟨Z1495,Z5134,Z1495,Z1495⟩,⟨Z2304,Z6122,Z2304,Z2304⟩,⟨(R u63 Z3127 63),Z6970,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4519 u102 102),Z7747,(R u15 Z763 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5282 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6258,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3268 63),Z7118,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,Z7154,(R u1 Z12 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4630,(R Z7794 u118 118),(R (R Z885 u22 22) u26 26)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5436,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2527 113),Z6335,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3593,(R (R Z7288 u82 82) u118 118),(R u65 Z238 65)⟩,⟨Z1132,(R Z4875 u102 102),Z1132,Z1132⟩,⟨Z2033,(R Z5718 u102 102),Z2033,Z2033⟩,⟨Z2767,Z6542,Z2767,Z2767⟩⟩,⟨⟨Z455,Z3813,(R Z7504 u88 88),Z455⟩,⟨Z1345,(R (R Z5024 u76 76) u102 102),Z1345,Z1345⟩,⟨Z2153,Z5895,Z2153,Z2153⟩,⟨(R (R Z2989 u26 26) u60 60),Z6663,(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨Z705,(R Z4108 u76 76),Z7631,Z705⟩,⟨(R u90 Z1538 90),Z5177,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2351,Z6156,Z2351,Z2351⟩,⟨Z3196,Z7018,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3434,(R (R Z7188 u82 82) u88 88),(R u65 Z34 65)⟩,⟨Z950,Z4710,Z7822,Z950⟩,⟨(R Z1918 u102 102),(R Z5474 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2544 49),(R Z6378 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3641,Z7340,(R Z295 u102 102)⟩,⟨Z1187,Z4902,Z1187,Z1187⟩,⟨(R u36 Z2049 36),Z5749,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z2846 127),Z6568,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z512,Z3868,(R Z7531 u88 88),Z512⟩,⟨Z1394,(R Z5050 u76 76),Z1394,Z1394⟩,⟨(R Z2186 u108 108),Z6064,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u90 Z3011 90),Z6706,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z722,Z4242,Z7669,Z722⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5218,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2367,(R Z6195 u82 82),Z2367,Z2367⟩,⟨(R u63 Z3232 63),(R Z7050 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3491,(R Z7226 u82 82),(R u1 Z104 1)⟩,⟨Z983,(R Z4750 u76 76),Z983,Z983⟩,⟨Z1936,Z5507,Z1936,Z1936⟩,⟨(R u49 Z2609 49),Z6422,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3686,(R Z7381 u118 118),(R u79 Z346 79)⟩,⟨Z1248,(R Z4930 u76 76),Z1248,Z1248⟩,⟨Z2107,(R Z5807 u102 102),Z2107,Z2107⟩,⟨Z2883,(R Z6596 u118 118),Z2883,Z2883⟩⟩,⟨⟨(R u15 Z622 15),Z3982,(R (R Z7564 u88 88) u118 118),(R u15 Z622 15)⟩,⟨(R u124 (R u90 Z1435 90) 124),Z5090,(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨(R u44 Z2246 44),(R Z6096 u118 118),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 Z3106 124),(R Z6914 u82 82),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u79 Z748 79),Z4360,(R Z7716 u118 118),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5259 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2396 u102 102),(R (R Z6227 u82 82) u118 118),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3254 127),(R Z7091 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z3545,(R (R Z7255 u82 82) u118 118),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨(R u86 Z1051 86),Z4808,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2004,Z5647,Z2004,Z2004⟩,⟨(R u124 Z2682 124),Z6482,(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨Z406,Z3746,Z7452,Z406⟩,⟨(R u90 Z1320 90),(R Z4984 u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2136,Z5842,Z2136,Z2136⟩,⟨(R u49 Z2930 49),Z6627,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z677,Z4046,(R Z7603 u118 118),Z677⟩,⟨Z1500,Z5144,Z1500,Z1500⟩,⟨Z2326,Z6131,Z2326,Z2326⟩,⟨(R u127 Z3152 127),Z6979,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4530,(R Z7752 u118 118),(R u15 Z767 15)⟩,⟨(R u36 Z1770 36),Z5289,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2494,Z6266,Z2494,Z2494⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7125,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,Z7159,(R u65 Z21 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4652,Z7800,(R (R Z889 u22 22) u26 26)⟩,⟨Z1871,(R Z5445 u102 102),Z1871,Z1871⟩,⟨(R u113 Z2531 113),(R Z6354 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z249,Z3613,Z7300,Z249⟩,⟨Z1141,Z4883,Z1141,Z1141⟩,⟨(R u36 Z2037 36),(R Z5722 u102 102),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2778 u22 22),Z6548,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z472,Z3829,(R Z7515 u88 88),Z472⟩,⟨Z1364,(R Z5030 u76 76),Z1364,Z1364⟩,⟨Z2168,Z6031,Z2168,Z2168⟩,⟨(R u124 Z2994 124),Z6670,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨Z709,Z4130,Z7643,Z709⟩,⟨Z1542,Z5182,Z1542,Z1542⟩,⟨Z2355,(R Z6163 u118 118),Z2355,Z2355⟩,⟨Z3200,Z7024,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3452,(R (R Z7203 u82 82) u88 88),(R u1 Z42 1)⟩,⟨Z964,(R Z4734 u76 76),(R Z7830 u118 118),Z964⟩,⟨Z1923,(R Z5478 u102 102),Z1923,Z1923⟩,⟨(R u49 Z2548 49),(R Z6388 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3647,Z7358,(R u15 Z308 15)⟩,⟨Z1191,(R Z4910 u76 76),Z1191,Z1191⟩,⟨Z2066,(R Z5791 u102 102),Z2066,Z2066⟩,⟨(R u127 Z2852 127),Z6574,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z519 15),Z3877,(R Z7539 u88 88),(R u15 Z519 15)⟩,⟨Z1411,Z5058,Z1411,Z1411⟩,⟨(R u44 Z2191 44),Z6071,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3037 63),(R Z6884 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4326,Z7674,(R u15 Z730 15)⟩,⟨Z1624,(R Z5238 u102 102),Z1624,Z1624⟩,⟨Z2371,(R Z6202 u82 82),Z2371,Z2371⟩,⟨(R u63 Z3238 63),Z7061,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3498,(R Z7230 u82 82),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4759 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1940,Z5601,Z1940,Z1940⟩,⟨(R u113 Z2623 113),Z6438,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z376 u4 4),Z3701,Z7396,(R Z376 u4 4)⟩,⟨(R u90 Z1262 90),(R Z4934 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2112,(R Z5813 u102 102),Z2112,Z2112⟩,⟨Z2902,Z6604,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z645 79),Z4002,Z7581,(R u79 Z645 79)⟩,⟨Z1465,Z5098,Z1465,Z1465⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6103 u82 82),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u124 Z3115 124),(R Z6947 u88 88),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u79 Z752 79),Z4454,Z7734,(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5263,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2400 u102 102),Z6234,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3258 127),Z7098,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3553,(R (R Z7263 u82 82) u118 118),(R u1 Z200 1)⟩,⟨(R u86 Z1059 86),Z4838,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2015,Z5660,Z2015,Z2015⟩,⟨(R Z2696 u100 100),Z6495,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u1 Z415 1),Z3758,Z7470,(R u1 Z415 1)⟩,⟨(R u90 Z1327 90),(R Z4995 u76 76),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u44 Z2140 44),Z5851,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2946 113),Z6639,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z689,(R Z4064 u76 76),Z7608,Z689⟩,⟨Z1516,(R Z5158 u102 102),Z1516,Z1516⟩,⟨Z2330,Z6136,Z2330,Z2330⟩,⟨(R u127 Z3163 127),Z6997,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4540,Z7763,(R u79 Z788 79)⟩,⟨Z1809,Z5295,Z1809,Z1809⟩,⟨(R Z2503 u108 108),Z6280,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7131,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,(R Z7172 u118 118),(R u65 Z25 65)⟩,⟨Z935,Z4678,(R Z7806 u118 118),Z935⟩,⟨Z1892,Z5453,Z1892,Z1892⟩,⟨(R u113 Z2535 113),(R Z6366 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3617,Z7322,(R Z271 u22 22)⟩,⟨Z1154,Z4888,Z1154,Z1154⟩,⟨(R u36 Z2041 36),Z5732,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u63 Z2814 63),Z6558,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z484 u26 26),Z3842,(R Z7522 u88 88),(R Z484 u26 26)⟩,⟨Z1375,(R Z5039 u76 76),Z1375,Z1375⟩,⟨Z2172,Z6042,Z2172,Z2172⟩,⟨(R u124 Z3002 124),(R Z6694 u118 118),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z714,Z4160,Z7648,Z714⟩,⟨(R u86 Z1546 86),Z5189,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2359,(R Z6174 u82 82),Z2359,Z2359⟩,⟨Z3215,Z7035,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3460,(R (R (R Z7213 u82 82) u88 88) u118 118),(R u68 (R u65 Z62 65) 68)⟩,⟨Z969,(R Z4740 u76 76),(R Z7842 u118 118),Z969⟩,⟨Z1928,Z5489,Z1928,Z1928⟩,⟨(R u113 Z2569 113),(R (R Z6396 u88 88) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3665,Z7362,(R u79 Z328 79)⟩,⟨Z1201,(R Z4917 u76 76),Z1201,Z1201⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5797 u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2866,Z6580,Z2866,Z2866⟩⟩,⟨⟨(R u79 Z555 79),Z3881,(R Z7549 u88 88),(R u79 Z555 79)⟩,⟨(R u90 Z1421 90),(R Z5064 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2235,Z6079,Z2235,Z2235⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6898,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4338,Z7693,(R u15 Z739 15)⟩,⟨Z1630,Z5243,Z1630,Z1630⟩,⟨Z2380,(R Z6210 u82 82),Z2380,Z2380⟩,⟨(R u63 Z3244 63),Z7072,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3517,(R (R Z7236 u82 82) u118 118),(R u65 Z129 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4780,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1944,(R Z5620 u102 102),Z1944,Z1944⟩,⟨(R u113 Z2634 113),Z6451,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u68 Z380 68),Z3730,Z7416,(R u68 Z380 68)⟩,⟨(R u90 Z1268 90),(R Z4955 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2122,Z5824,Z2122,Z2122⟩,⟨(R (R Z2909 u88 88) u118 118),Z6615,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z656 79),Z4018,Z7591,(R u79 Z656 79)⟩,⟨Z1481,Z5120,Z1481,Z1481⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z6114 u88 88),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u124 (R Z3121 u108 108) 124),(R Z6955 u88 88),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R u15 Z759 15),Z4492,Z7741,(R u15 Z759 15)⟩,⟨(R u36 Z1723 36),(R Z5277 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6250,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),Z7104,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z218,Z3561,(R Z7269 u82 82),Z218⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4855,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2024,(R Z5679 u102 102),Z2024,Z2024⟩,⟨(R u49 Z2707 49),(R Z6526 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3763,Z7476,(R u65 Z437 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5005 u76 76),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2145,Z5857,Z2145,Z2145⟩,⟨(R u113 Z2955 113),(R Z6646 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z693,(R (R Z4087 u76 76) u102 102),Z7615,Z693⟩,⟨(R u90 Z1527 90),(R Z5162 u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2342,Z6142,Z2342,Z2342⟩,⟨Z3177,Z7001,Z3177,Z3177⟩⟩,⟨⟨Z811,(R Z4594 u102 102),(R Z7768 u118 118),Z811⟩,⟨(R Z1815 u100 100),Z5302,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2510 49),Z6290,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3299 127),Z7136,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R Z7150 u118 118),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4610 u102 102),Z7784,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5309,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2524 49),Z6316,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3585,(R (R Z7276 u82 82) u118 118),(R u65 Z232 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z4871 u102 102),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2030,Z5704,Z2030,Z2030⟩,⟨(R u113 Z2744 113),Z6538,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3794,(R Z7500 u88 88),(R u65 Z449 65)⟩,⟨Z1341,(R (R Z5021 u76 76) u102 102),Z1341,Z1341⟩,⟨(R u44 Z2150 44),Z5879,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2986 u60 60),Z6659,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z702,(R Z4100 u76 76),Z7627,Z702⟩,⟨(R u86 Z1534 86),Z5172,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2348,Z6148,Z2348,Z2348⟩,⟨Z3192,Z7013,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3418,(R Z7185 u82 82),(R u65 Z30 65)⟩,⟨Z941,Z4694,(R Z7817 u118 118),Z941⟩,⟨Z1911,Z5461,Z1911,Z1911⟩,⟨Z2541,(R Z6373 u88 88),Z2541,Z2541⟩⟩,⟨⟨(R u86 Z285 86),Z3635,Z7333,(R u86 Z285 86)⟩,⟨(R Z1179 u88 88),Z4894,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2046,Z5740,Z2046,Z2046⟩,⟨(R u127 Z2837 127),(R Z6564 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u90 Z504 90),Z3854,(R Z7528 u88 88),(R u90 Z504 90)⟩,⟨Z1390,(R Z5046 u76 76),Z1390,Z1390⟩,⟨(R Z2183 u108 108),Z6058,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 (R u90 Z3007 90) 124),Z6700,(R u124 (R u90 Z3007 90) 124),(R u124 (R u90 Z3007 90) 124)⟩⟩,⟨⟨Z719,Z4194,Z7657,Z719⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5214,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2364,(R Z6190 u82 82),Z2364,Z2364⟩,⟨(R Z3227 u118 118),(R Z7042 u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,(R Z7220 u82 82),(R u65 Z70 65)⟩,⟨Z975,(R Z4746 u76 76),Z975,Z975⟩,⟨Z1933,Z5496,Z1933,Z1933⟩,⟨(R u49 Z2597 49),Z6412,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3680,Z7377,(R u79 Z341 79)⟩,⟨(R Z1208 u22 22),(R Z4926 u76 76),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2096,(R Z5803 u102 102),Z2096,Z2096⟩,⟨Z2880,Z6592,Z2880,Z2880⟩⟩,⟨⟨(R Z586 u4 4),Z3915,(R Z7556 u88 88),(R Z586 u4 4)⟩,⟨(R u124 Z1429 124),Z5070,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2241,Z6091,Z2241,Z2241⟩,⟨(R u127 Z3063 127),(R Z6907 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4357,Z7709,(R u79 Z745 79)⟩,⟨(R Z1656 u88 88),Z5251,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2390,(R Z6222 u82 82),Z2390,Z2390⟩,⟨(R u127 Z3251 127),(R Z7085 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),Z3525,(R Z7250 u82 82),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨(R Z1046 u22 22),(R Z4804 u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1999,Z5637,Z1999,Z1999⟩,⟨(R u36 Z2666 36),Z6466,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z394,Z3741,Z7445,Z394⟩,⟨(R u90 Z1315 90),(R Z4963 u76 76),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2133,Z5838,Z2133,Z2133⟩,⟨(R u49 Z2920 49),(R Z6623 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z669,Z4034,Z7597,Z669⟩,⟨Z1496,Z5135,Z1496,Z1496⟩,⟨Z2317,Z6126,Z2317,Z2317⟩,⟨(R u63 Z3128 63),Z6972,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4520 u102 102),Z7748,(R u15 Z764 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5284 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6259,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),Z7119,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3366,Z7155,(R u1 Z18 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4634,Z7795,(R (R Z886 u22 22) u26 26)⟩,⟨(R u36 Z1830 36),Z5440,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2528 113),(R Z6342 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3595,(R (R Z7290 u82 82) u118 118),(R u65 Z239 65)⟩,⟨Z1133,Z4877,Z1133,Z1133⟩,⟨Z2034,(R Z5719 u102 102),Z2034,Z2034⟩,⟨(R Z2775 u22 22),Z6543,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z459,Z3814,(R Z7505 u88 88),Z459⟩,⟨Z1355,(R (R Z5025 u76 76) u102 102),Z1355,Z1355⟩,⟨Z2155,Z5915,Z2155,Z2155⟩,⟨(R Z2990 u26 26),(R Z6666 u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z706,(R Z4110 u76 76),(R Z7632 u118 118),Z706⟩,⟨(R u90 Z1539 90),Z5178,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2352,Z6158,Z2352,Z2352⟩,⟨Z3197,Z7019,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z35,Z3437,(R Z7189 u82 82),Z35⟩,⟨Z951,Z4718,Z7827,Z951⟩,⟨(R Z1919 u102 102),(R Z5475 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2545 49),(R Z6379 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z300,Z3642,Z7346,Z300⟩,⟨Z1188,(R Z4904 u76 76),Z1188,Z1188⟩,⟨Z2050,Z5751,Z2050,Z2050⟩,⟨(R u127 Z2847 127),Z6570,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z513 15),Z3873,(R Z7532 u88 88),(R u15 Z513 15)⟩,⟨Z1399,(R Z5051 u76 76),Z1399,Z1399⟩,⟨Z2187,Z6067,Z2187,Z2187⟩,⟨Z3018,Z6707,Z3018,Z3018⟩⟩,⟨⟨Z723,Z4318,Z7670,Z723⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5219,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2368,(R Z6196 u82 82),Z2368,Z2368⟩,⟨(R u63 Z3234 63),(R Z7052 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3493,(R Z7227 u82 82),(R u68 (R u65 Z115 65) 68)⟩,⟨Z985,Z4753,Z985,Z985⟩,⟨Z1937,(R Z5589 u102 102),Z1937,Z1937⟩,⟨(R u49 Z2610 49),Z6426,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z353,Z3688,Z7382,Z353⟩,⟨(R Z1256 u26 26),(R Z4931 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2108,(R Z5808 u102 102),Z2108,Z2108⟩,⟨Z2884,Z6599,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z632 15),Z3990,(R (R Z7566 u88 88) u118 118),(R u15 Z632 15)⟩,⟨(R u124 Z1438 124),Z5091,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6098,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u124 Z3108 124),(R (R Z6915 u82 82) u118 118),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u79 Z749 79),Z4366,Z7717,(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5260,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2397,(R Z6230 u82 82),Z2397,Z2397⟩,⟨(R u127 Z3255 127),(R Z7092 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),Z3546,(R Z7256 u82 82),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨(R u86 Z1052 86),Z4809,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2006,(R Z5654 u102 102),Z2006,Z2006⟩,⟨(R u124 Z2684 124),(R Z6486 u118 118),(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R u1 Z408 1),Z3747,Z7461,(R u1 Z408 1)⟩,⟨(R u90 Z1321 90),(R Z4987 u76 76),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u44 Z2137 44),Z5843,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u49 Z2932 49),Z6630,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z682,(R Z4050 u76 76),Z7604,Z682⟩,⟨Z1503,Z5145,Z1503,Z1503⟩,⟨Z2327,Z6132,Z2327,Z2327⟩,⟨(R u127 Z3153 127),(R Z6980 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4532,Z7753,(R u15 Z768 15)⟩,⟨Z1783,Z5292,Z1783,Z1783⟩,⟨Z2495,Z6270,Z2495,Z2495⟩,⟨(R u127 Z3292 127),(R Z7126 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,Z7162,(R u65 Z22 65)⟩,⟨Z917,Z4656,(R Z7801 u118 118),Z917⟩,⟨Z1873,Z5447,Z1873,Z1873⟩,⟨(R u113 Z2532 113),(R Z6362 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z256,Z3614,(R Z7308 u88 88),Z256⟩,⟨Z1142,Z4884,Z1142,Z1142⟩,⟨Z2038,(R Z5724 u102 102),Z2038,Z2038⟩,⟨(R Z2779 u22 22),Z6554,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R Z480 u26 26),Z3830,(R Z7518 u88 88),(R Z480 u26 26)⟩,⟨Z1366,(R Z5032 u76 76),Z1366,Z1366⟩,⟨Z2169,(R Z6034 u82 82),Z2169,Z2169⟩,⟨(R u124 (R u90 Z2995 90) 124),Z6671,(R u124 (R u90 Z2995 90) 124),(R u124 (R u90 Z2995 90) 124)⟩⟩,⟨⟨Z710,Z4148,Z7644,Z710⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5183,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2356,Z6166,Z2356,Z2356⟩,⟨Z3201,Z7031,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3455,(R (R Z7205 u82 82) u88 88),(R u1 Z43 1)⟩,⟨Z965,(R Z4736 u76 76),Z7831,Z965⟩,⟨Z1925,(R Z5480 u102 102),Z1925,Z1925⟩,⟨(R u49 Z2549 49),(R Z6390 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3649,Z7359,(R u15 Z309 15)⟩,⟨Z1192,(R (R Z4912 u76 76) u102 102),Z1192,Z1192⟩,⟨Z2076,(R Z5792 u102 102),Z2076,Z2076⟩,⟨Z2855,Z6575,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z531 15),Z3878,(R (R Z7544 u88 88) u118 118),(R u15 Z531 15)⟩,⟨(R (R Z1416 u26 26) u60 60),Z5060,(R (R Z1416 u26 26) u60 60),(R (R Z1416 u26 26) u60 60)⟩,⟨(R u44 Z2193 44),Z6072,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6887 u88 88),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4327,(R Z7685 u118 118),(R u15 Z732 15)⟩,⟨Z1627,Z5239,Z1627,Z1627⟩,⟨Z2375,(R Z6203 u82 82),Z2375,Z2375⟩,⟨(R u63 Z3239 63),Z7065,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,(R Z7231 u82 82),(R u65 Z126 65)⟩,⟨Z1005,(R Z4775 u102 102),Z1005,Z1005⟩,⟨Z1941,Z5605,Z1941,Z1941⟩,⟨(R u113 Z2624 113),(R Z6442 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z377,Z3703,(R Z7404 u88 88),Z377⟩,⟨(R u90 Z1264 90),(R Z4936 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2113,(R Z5815 u102 102),Z2113,Z2113⟩,⟨(R Z2906 u118 118),Z6607,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u79 Z646 79),Z4006,Z7588,(R u79 Z646 79)⟩,⟨Z1470,Z5099,Z1470,Z1470⟩,⟨(R u44 Z2255 44),(R Z6104 u82 82),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 (R Z3118 u108 108) 124),(R Z6949 u88 88),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u79 Z754 79),Z4458,Z7738,(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5264,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2401,(R Z6238 u88 88),Z2401,Z2401⟩,⟨(R u127 Z3259 127),Z7099,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3555,(R Z7264 u82 82),(R u1 Z201 1)⟩,⟨Z1063,(R Z4850 u102 102),Z1063,Z1063⟩,⟨Z2016,(R Z5673 u102 102),Z2016,Z2016⟩,⟨Z2700,Z6506,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z423 1),Z3759,Z7471,(R u1 Z423 1)⟩,⟨(R u90 Z1330 90),(R Z4999 u76 76),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2141,Z5853,Z2141,Z2141⟩,⟨(R u113 Z2947 113),Z6640,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z690,(R Z4078 u76 76),Z7611,Z690⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5159 u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2338,Z6138,Z2338,Z2338⟩,⟨(R u127 Z3164 127),Z6998,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4544,(R Z7764 u118 118),(R u79 Z792 79)⟩,⟨(R Z1812 u100 100),Z5297,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2504,Z6282,Z2504,Z2504⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7133,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3397,(R Z7176 u82 82),(R u65 Z26 65)⟩,⟨Z937,Z4680,Z7812,Z937⟩,⟨Z1893,(R Z5455 u102 102),Z1893,Z1893⟩,⟨(R u113 Z2536 113),(R Z6367 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3618,Z7325,(R Z272 u22 22)⟩,⟨Z1167,Z4889,Z1167,Z1167⟩,⟨(R u36 Z2042 36),Z5734,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u63 Z2815 63),Z6559,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z485 u26 26),Z3845,(R Z7523 u88 88),(R Z485 u26 26)⟩,⟨Z1381,(R Z5041 u76 76),Z1381,Z1381⟩,⟨Z2179,(R Z6046 u88 88),Z2179,Z2179⟩,⟨(R u124 Z3003 124),(R Z6695 u118 118),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨Z715,Z4168,Z7649,Z715⟩,⟨Z1553,Z5191,Z1553,Z1553⟩,⟨Z2360,(R Z6175 u82 82),Z2360,Z2360⟩,⟨Z3222,(R Z7036 u118 118),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3462,(R (R Z7214 u82 82) u88 88),(R u68 (R u65 Z63 65) 68)⟩,⟨Z970,(R (R Z4742 u76 76) u102 102),Z7850,Z970⟩,⟨Z1929,Z5490,Z1929,Z1929⟩,⟨(R u113 Z2570 113),(R Z6398 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3666,Z7363,(R u79 Z331 79)⟩,⟨Z1202,(R Z4918 u76 76),Z1202,Z1202⟩,⟨(R Z2080 u102 102),(R Z5798 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2871,Z6587,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z556 79),Z3882,(R (R Z7550 u88 88) u118 118),(R u79 Z556 79)⟩,⟨(R u90 Z1422 90),Z5066,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2236 u108 108),Z6086,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3056 127),Z6900,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4342,Z7698,(R u15 Z741 15)⟩,⟨Z1631,Z5244,Z1631,Z1631⟩,⟨Z2381,(R Z6211 u82 82),Z2381,Z2381⟩,⟨(R u63 Z3247 63),Z7075,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3519,(R Z7238 u82 82),(R u65 Z130 65)⟩,⟨Z1023,Z4781,Z1023,Z1023⟩,⟨Z1950,(R Z5621 u102 102),Z1950,Z1950⟩,⟨(R u113 Z2635 113),Z6454,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z383,Z3733,Z7420,Z383⟩,⟨(R u90 Z1271 90),(R (R Z4957 u76 76) u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2125,Z5828,Z2125,Z2125⟩,⟨(R Z2910 u88 88),Z6616,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z657 79),Z4022,Z7593,(R u79 Z657 79)⟩,⟨Z1482,Z5126,Z1482,Z1482⟩,⟨Z2295,(R Z6115 u88 88),Z2295,Z2295⟩,⟨(R u124 (R Z3122 u108 108) 124),(R (R Z6957 u88 88) u118 118),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u15 Z760 15),Z4498,Z7744,(R u15 Z760 15)⟩,⟨Z1737,(R Z5279 u102 102),Z1737,Z1737⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6254,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,Z7106,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3572,(R (R Z7270 u82 82) u118 118),(R u65 Z221 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z4858,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2025,Z5684,Z2025,Z2025⟩,⟨(R u49 Z2719 49),Z6530,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3764,(R Z7486 u118 118),(R u65 Z440 65)⟩,⟨(R u90 Z1337 90),(R Z5006 u76 76),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2146,Z5859,Z2146,Z2146⟩,⟨(R u113 Z2956 113),(R Z6647 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z694,(R (R Z4088 u76 76) u102 102),(R Z7616 u118 118),Z694⟩,⟨(R u86 Z1528 86),(R Z5164 u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2343,Z6143,Z2343,Z2343⟩,⟨Z3182,Z7002,Z3182,Z3182⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4596 u102 102),(R Z7774 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1817,Z5303,Z1817,Z1817⟩,⟨(R u49 Z2511 49),Z6298,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3300 127),Z7138,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3324,Z7151,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4624,Z7791,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1824 36),Z5311,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2525 113),Z6318,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3589,(R Z7277 u82 82),(R u65 Z233 65)⟩,⟨Z1129,(R Z4872 u102 102),Z1129,Z1129⟩,⟨(R u36 Z2031 36),Z5706,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u113 Z2745 113),Z6539,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3797,(R Z7502 u88 88),(R u65 Z450 65)⟩,⟨Z1343,(R (R Z5022 u76 76) u102 102),Z1343,Z1343⟩,⟨(R u44 Z2151 44),Z5883,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z2987 u26 26) u60 60),Z6660,(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨Z703,(R Z4104 u76 76),Z7629,Z703⟩,⟨(R u86 Z1535 86),Z5173,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2349,Z6154,Z2349,Z2349⟩,⟨Z3194,(R Z7014 u118 118),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3420,(R (R Z7186 u82 82) u118 118),(R u65 Z31 65)⟩,⟨Z948,Z4696,Z7820,Z948⟩,⟨Z1912,Z5463,Z1912,Z1912⟩,⟨(R u49 Z2542 49),(R Z6374 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3637,Z7334,(R u86 Z287 86)⟩,⟨(R Z1180 u88 88),Z4895,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u36 Z2047 36),Z5743,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2840 127),Z6566,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u90 Z505 90),Z3861,(R (R Z7529 u88 88) u118 118),(R u90 Z505 90)⟩,⟨Z1392,(R Z5047 u76 76),Z1392,Z1392⟩,⟨(R Z2184 u108 108),Z6062,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u90 Z3009 90),(R Z6702 u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z720,Z4210,Z7660,Z720⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5215,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2365,(R Z6193 u82 82),Z2365,Z2365⟩,⟨(R Z3228 u118 118),(R Z7043 u82 82),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨Z88,Z3488,(R Z7221 u82 82),Z88⟩,⟨Z977,(R Z4747 u76 76),Z977,Z977⟩,⟨Z1934,Z5503,Z1934,Z1934⟩,⟨(R u49 Z2598 49),Z6414,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3682,Z7379,(R u79 Z343 79)⟩,⟨Z1235,(R (R Z4928 u76 76) u102 102),Z1235,Z1235⟩,⟨Z2104,(R Z5804 u102 102),Z2104,Z2104⟩,⟨Z2881,(R Z6594 u118 118),Z2881,Z2881⟩⟩,⟨⟨Z618,(R Z3976 u76 76),(R (R Z7562 u88 88) u118 118),Z618⟩,⟨(R u90 Z1431 90),Z5072,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u44 Z2243 44),(R Z6094 u118 118),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3099 124),(R Z6909 u82 82),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z746 79),Z4358,Z7714,(R u79 Z746 79)⟩,⟨(R Z1657 u88 88),Z5254,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2393,(R Z6223 u82 82),Z2393,Z2393⟩,⟨(R u127 Z3252 127),(R Z7087 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3536,(R Z7253 u82 82),(R (R u68 Z190 68) u100 100)⟩,⟨(R Z1048 u22 22),Z4806,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2001,Z5639,Z2001,Z2001⟩,⟨(R Z2669 u60 60),Z6470,(R Z2669 u60 60),(R Z2669 u60 60)⟩⟩,⟨⟨(R u68 Z397 68),Z3742,Z7446,(R u68 Z397 68)⟩,⟨(R u90 Z1317 90),(R Z4965 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2134,Z5839,Z2134,Z2134⟩,⟨(R u49 Z2921 49),(R Z6624 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z671,Z4038,Z7599,Z671⟩,⟨Z1497,(R Z5139 u102 102),Z1497,Z1497⟩,⟨Z2318,Z6128,Z2318,Z2318⟩,⟨(R u63 Z3140 63),Z6974,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4524,Z7750,(R u15 Z765 15)⟩,⟨(R Z1763 u102 102),Z5285,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2454,Z6262,Z2454,Z2454⟩,⟨(R u63 Z3273 63),Z7120,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R Z7156 u118 118),(R u65 Z19 65)⟩,⟨(R Z887 u22 22),Z4638,(R Z7796 u118 118),(R Z887 u22 22)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5442,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2529 113),Z6346,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z244,Z3596,(R Z7291 u82 82),Z244⟩,⟨Z1135,Z4878,Z1135,Z1135⟩,⟨(R u36 Z2035 36),(R Z5720 u102 102),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2776 u22 22),Z6546,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z460,Z3823,(R (R Z7510 u88 88) u118 118),Z460⟩,⟨Z1356,(R (R Z5026 u76 76) u102 102),Z1356,Z1356⟩,⟨Z2156,Z5943,Z2156,Z2156⟩,⟨(R (R Z2991 u26 26) u60 60),(R Z6667 u118 118),(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨Z707,(R Z4112 u76 76),Z7640,Z707⟩,⟨(R u86 Z1540 86),Z5179,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2353,Z6159,Z2353,Z2353⟩,⟨Z3198,(R Z7020 u118 118),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3446,(R Z7195 u82 82),(R u1 Z40 1)⟩,⟨Z952,Z4726,(R Z7828 u118 118),Z952⟩,⟨(R Z1920 u102 102),(R Z5476 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2546 49),(R Z6386 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3644,Z7354,(R u15 Z302 15)⟩,⟨Z1189,(R Z4906 u76 76),Z1189,Z1189⟩,⟨Z2064,(R Z5789 u102 102),Z2064,Z2064⟩,⟨(R u127 Z2849 127),Z6571,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z517 15),Z3874,(R Z7536 u88 88),(R u15 Z517 15)⟩,⟨Z1400,(R Z5053 u76 76),Z1400,Z1400⟩,⟨(R Z2188 u108 108),Z6068,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3031 63),(R Z6710 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4322,(R Z7671 u118 118),(R u15 Z726 15)⟩,⟨Z1606,Z5221,Z1606,Z1606⟩,⟨Z2369,(R Z6198 u82 82),Z2369,Z2369⟩,⟨(R u63 Z3235 63),Z7057,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3495,(R Z7228 u82 82),(R u68 (R u65 Z116 65) 68)⟩,⟨Z988,Z4756,Z988,Z988⟩,⟨Z1938,Z5591,Z1938,Z1938⟩,⟨(R u113 Z2621 113),Z6434,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z356,Z3697,Z7385,Z356⟩,⟨(R Z1259 u26 26),(R Z4932 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2109,(R Z5810 u102 102),Z2109,Z2109⟩,⟨Z2885,Z6602,Z2885,Z2885⟩⟩,⟨⟨(R u15 Z634 15),Z3992,Z7568,(R u15 Z634 15)⟩,⟨Z1452,(R Z5093 u102 102),Z1452,Z1452⟩,⟨(R u44 Z2249 44),Z6099,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 Z3110 124),Z6919,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z750 79),Z4438,(R Z7730 u118 118),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5261,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2398 u102 102),(R Z6231 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3256 127),(R Z7094 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z194,Z3547,(R Z7258 u82 82),Z194⟩,⟨(R u86 Z1053 86),Z4810,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2007,Z5656,Z2007,Z2007⟩,⟨(R u124 Z2688 124),(R Z6487 u118 118),(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R u1 Z411 1),Z3749,Z7465,(R u1 Z411 1)⟩,⟨(R u90 Z1324 90),(R Z4991 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 Z2138 44),Z5847,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2940 113),Z6631,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z683,(R Z4052 u76 76),Z7605,Z683⟩,⟨Z1504,Z5147,Z1504,Z1504⟩,⟨Z2328,Z6134,Z2328,Z2328⟩,⟨(R u127 Z3154 127),Z6993,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4536,Z7755,(R u79 Z786 79)⟩,⟨Z1791,Z5293,Z1791,Z1791⟩,⟨(R Z2501 u108 108),Z6278,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3293 127),Z7128,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R Z7170 u118 118),(R u65 Z23 65)⟩,⟨Z922,Z4658,Z7802,Z922⟩,⟨Z1881,Z5450,Z1881,Z1881⟩,⟨(R u113 Z2533 113),(R Z6363 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z262,Z3615,(R Z7313 u88 88),Z262⟩,⟨Z1151,Z4885,Z1151,Z1151⟩,⟨Z2039,Z5728,Z2039,Z2039⟩,⟨Z2806,Z6555,Z2806,Z2806⟩⟩,⟨⟨(R Z482 u26 26),Z3831,(R Z7519 u88 88),(R Z482 u26 26)⟩,⟨Z1367,(R Z5033 u76 76),Z1367,Z1367⟩,⟨Z2170,(R Z6035 u82 82),Z2170,Z2170⟩,⟨(R u90 Z2998 90),Z6672,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z711,(R Z4154 u102 102),Z7645,Z711⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5186,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2357,Z6168,Z2357,Z2357⟩,⟨Z3202,(R Z7032 u118 118),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,(R (R Z7208 u82 82) u88 88),(R u1 Z44 1)⟩,⟨Z966,(R Z4738 u76 76),(R Z7832 u118 118),Z966⟩,⟨Z1926,Z5481,Z1926,Z1926⟩,⟨(R u49 Z2550 49),(R (R Z6394 u88 88) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3651,(R Z7360 u118 118),(R u15 Z314 15)⟩,⟨Z1199,(R Z4914 u76 76),Z1199,Z1199⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5793 u102 102),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2859,Z6576,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z550 79),Z3879,(R Z7546 u88 88),(R u79 Z550 79)⟩,⟨(R (R Z1418 u26 26) u60 60),Z5061,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2229,Z6075,Z2229,Z2229⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6891,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4328,Z7689,(R u15 Z734 15)⟩,⟨Z1628,Z5240,Z1628,Z1628⟩,⟨Z2377,(R Z6206 u82 82),Z2377,Z2377⟩,⟨(R u63 Z3241 63),Z7067,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3505,(R Z7234 u82 82),(R u65 Z127 65)⟩,⟨(R u68 Z1006 68),Z4777,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1942,(R Z5617 u102 102),Z1942,Z1942⟩,⟨(R u113 Z2632 113),(R Z6444 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z378 u4 4),Z3704,(R Z7408 u88 88),(R Z378 u4 4)⟩,⟨(R u90 Z1265 90),(R Z4953 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2116,Z5819,Z2116,Z2116⟩,⟨(R (R Z2907 u88 88) u118 118),Z6608,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z647 79),Z4008,Z7589,(R u79 Z647 79)⟩,⟨Z1471,Z5101,Z1471,Z1471⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6106,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u124 Z3119 124),(R Z6951 u88 88),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u79 Z755 79),Z4472,(R Z7739 u118 118),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5265,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6242,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),Z7100,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3557,(R Z7265 u82 82),(R u1 Z211 1)⟩,⟨Z1075,Z4852,Z1075,Z1075⟩,⟨Z2019,(R Z5676 u102 102),Z2019,Z2019⟩,⟨(R u49 Z2705 49),Z6518,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3761,(R Z7472 u118 118),(R u1 Z426 1)⟩,⟨(R u90 Z1333 90),(R Z5001 u76 76),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2142,Z5854,Z2142,Z2142⟩,⟨(R u113 Z2952 113),Z6642,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z691,(R Z4080 u76 76),Z7612,Z691⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5160 u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2339,Z6139,Z2339,Z2339⟩,⟨(R u127 Z3165 127),(R Z6999 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4552,(R Z7766 u118 118),(R u79 Z793 79)⟩,⟨(R Z1813 u100 100),Z5298,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2505 u108 108),(R Z6286 u118 118),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7134,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3399,(R Z7178 u82 82),(R u65 Z27 65)⟩,⟨Z938,Z4682,(R Z7813 u118 118),Z938⟩,⟨Z1894,Z5457,Z1894,Z1894⟩,⟨(R u113 Z2537 113),(R Z6370 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3619,Z7329,(R Z273 u22 22)⟩,⟨Z1168,Z4890,Z1168,Z1168⟩,⟨(R u36 Z2043 36),Z5735,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u63 Z2824 63),Z6560,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u90 Z491 90),Z3847,(R Z7524 u88 88),(R u90 Z491 90)⟩,⟨Z1387,(R Z5042 u76 76),Z1387,Z1387⟩,⟨Z2180,Z6050,Z2180,Z2180⟩,⟨(R u124 (R u90 Z3004 90) 124),(R Z6696 u118 118),(R u124 (R u90 Z3004 90) 124),(R u124 (R u90 Z3004 90) 124)⟩⟩,⟨⟨Z716,Z4172,(R Z7650 u118 118),Z716⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5209,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2361,(R (R Z6178 u82 82) u88 88),Z2361,Z2361⟩,⟨(R Z3224 u118 118),(R Z7037 u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3463,(R Z7217 u82 82),(R u68 (R u65 Z65 65) 68)⟩,⟨Z971,(R Z4743 u76 76),(R Z7851 u118 118),Z971⟩,⟨Z1930,Z5491,Z1930,Z1930⟩,⟨(R u113 Z2575 113),(R Z6399 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3668,Z7370,(R u79 Z334 79)⟩,⟨(R Z1203 u22 22),(R Z4920 u76 76),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5799 u102 102),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2872,Z6588,Z2872,Z2872⟩⟩,⟨⟨(R u79 Z557 79),Z3883,(R Z7551 u88 88),(R u79 Z557 79)⟩,⟨(R u124 (R u90 Z1424 90) 124),Z5067,(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨(R Z2237 u108 108),Z6087,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3057 127),(R Z6901 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4348,Z7702,(R u79 Z742 79)⟩,⟨(R Z1653 u88 88),Z5246,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2384,(R Z6218 u82 82),Z2384,Z2384⟩,⟨(R u127 Z3248 127),Z7079,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3521,(R Z7241 u82 82),(R u68 Z173 68)⟩,⟨Z1037,Z4783,Z1037,Z1037⟩,⟨Z1977,(R Z5622 u102 102),Z1977,Z1977⟩,⟨(R u113 Z2636 113),Z6455,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u68 Z386 68),Z3735,Z7422,(R u68 Z386 68)⟩,⟨Z1277,(R Z4959 u76 76),Z1277,Z1277⟩,⟨Z2128,Z5829,Z2128,Z2128⟩,⟨(R (R Z2911 u88 88) u118 118),Z6618,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z658 79),Z4024,Z7594,(R u79 Z658 79)⟩,⟨Z1493,(R Z5129 u102 102),Z1493,Z1493⟩,⟨Z2300,Z6118,Z2300,Z2300⟩,⟨(R u124 (R Z3123 u108 108) 124),Z6961,(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨(R u15 Z761 15),Z4502,Z7745,(R u15 Z761 15)⟩,⟨Z1758,(R Z5280 u102 102),Z1758,Z1758⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6255,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3266 63),Z7107,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3575,(R Z7272 u82 82),(R u65 Z225 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z4868 u102 102),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2027,Z5689,Z2027,Z2027⟩,⟨(R u113 Z2738 113),Z6534,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3765,(R Z7491 u88 88),(R u65 Z441 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5008 u76 76),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u44 Z2147 44),Z5863,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2958 113),(R Z6648 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z695,(R Z4092 u76 76),Z7617,Z695⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5166,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2344,Z6144,Z2344,Z2344⟩,⟨Z3185,Z7006,Z3185,Z3185⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4600 u102 102),Z7778,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1819 36),Z5304,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2514 49),Z6302,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,Z7142,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30436 ok30436)
