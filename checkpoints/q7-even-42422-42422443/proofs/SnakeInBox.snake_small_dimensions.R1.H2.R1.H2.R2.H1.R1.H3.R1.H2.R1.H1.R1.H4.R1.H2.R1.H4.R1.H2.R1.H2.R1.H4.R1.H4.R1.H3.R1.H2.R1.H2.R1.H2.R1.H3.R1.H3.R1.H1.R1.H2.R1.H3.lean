import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s26772 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 2617548809) (lf 8855301925681393827856) (lf 2617548809) (lf 2617548809)) (node (lf 134704738771155) (lf 909804096918732812) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727597867093) (lf 118757188304916) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1006739467) (lf 94568940011548) (lf 1006739467) (lf 1006739467)) (node (lf 11289920815357025861650) (lf 1008900885000749084) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725987057693) (lf 1062954526560845862) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056879) (lf 1062940778772693030) (lf 1056879) (lf 1056879))) (node (node (lf 14161240211) (lf 1080971124630487086) (lf 14161240211) (lf 14161240211)) (node (lf 16980123821) (lf 963886880033259604) (lf 16980123821) (lf 16980123821)) (node (lf 1597603) (lf 1062970465587028060) (lf 1597603) (lf 1597603)) (node (lf 3293461) (lf 8560172056890246201400) (lf 3293461) (lf 3293461))) (node (node (lf 778273) (lf 1135023667417153620) (lf 778273) (lf 778273)) (node (lf 1810635) (lf 954868682172563520) (lf 1810635) (lf 1810635)) (node (lf 1639378441399517284) (lf 972878683709046792) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342667))) (node (node (node (lf 1204363) (lf 13087211555) (lf 1204363) (lf 1204363)) (node (lf 7046832137) (lf 85769960259608) (lf 7046832137) (lf 7046832137)) (node (lf 9002984002601856041108) (lf 945837291984273428) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147479) (lf 972892978165727252) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321394720907) (lf 1080953531236483100) (lf 86321394720907) (lf 86321394720907)) (node (lf 65424633159703) (lf 7896134290838605381660) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709890928797) (lf 891810589130145842) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056415) (lf 8560181056392919564330) (lf 2056415) (lf 2056415))) (node (node (lf 3691192343) (lf 1135014320695902262) (lf 3691192343) (lf 3691192343)) (node (lf 1581121) (lf 131952939040880) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 7231790284410349322248) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 9002902928456405270596) (lf 3178789) (lf 3178789))) (node (node (lf 1826971) (lf 123156242038880) (lf 1826971) (lf 1826971)) (node (lf 12322920488879339913230) (lf 1008919574282502222) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211023) (lf 8707754990291166740488) (lf 7584211023) (lf 7584211023)) (lf 3490139))) (node (node (node (lf 4630814725) (lf 954870333050617872) (lf 4630814725) (lf 4630814725)) (node (lf 11611234445) (lf 864791188308672536) (lf 11611234445) (lf 11611234445)) (node (lf 9076798001593970114710) (lf 122608700391460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615723) (lf 101158828245028) (lf 8389615723) (lf 8389615723))) (node (node (lf 5301723143) (lf 105564659540032) (lf 5301723143) (lf 5301723143)) (node (lf 66524816023607) (lf 837765199745728558) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 1004423676336767044) (lf 1827023) (lf 1827023)) (node (lf 8657969217) (lf 1098986069003108400) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269787) (lf 1135014320964337722) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 9298113871936450363438) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 118756382900232) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 8117513257211776352326) (lf 3424567) (lf 3424567))) (node (node (lf 6509830161) (lf 1134986279256260624) (lf 6509830161) (lf 6509830161)) (node (lf 131956429406352) (lf 9298240000213807661152) (lf 131956429406352) (lf 131956429406352)) (node (lf 62129722695729) (lf 76969035464716) (lf 62129722695729) (lf 62129722695729)) (lf 3260771))) (node (node (node (lf 11208417415) (lf 95668450738200) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260750) (lf 116556286296088) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003407855819) (lf 134148203995172) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419804) (lf 1062950674377408548) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10035244966473436872712) (lf 13087637624) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 138001260044443) (lf 1135007173199233078) (lf 138001260044443) (lf 138001260044443)) (node (lf 942187) (lf 1044946171204460618) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 127557845188656) (lf 3318163) (lf 3318163))) (node (node (lf 10478164982626875818004) (lf 1135012667535679552) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7047012421) (lf 8855301948771138011194) (lf 7047012421) (lf 7047012421)) (node (lf 7315742795) (lf 882780298319101960) (lf 7315742795) (lf 7315742795)) (node (lf 3227973) (lf 9003074068540780544074) (lf 3227973) (lf 3227973))) (node (node (lf 1466531) (lf 94567664648208) (lf 1466531) (lf 1466531)) (node (lf 8929188018558074372242) (lf 1004423672310235144) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679219) (lf 972886380558991372) (lf 7852679219) (lf 7852679219)) (lf 3342709)))) (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (node (lf 7046832167) (lf 8855391997673941401616) (lf 7046832167) (lf 7046832167)) (node (lf 117112149942421) (lf 990868890211549196) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724918087124272316500) (lf 1098959680723877908) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9597722763) (lf 878301993364799516) (lf 9597722763) (lf 9597722763)) (node (lf 8929061901273685835922) (lf 7084333436405832597532) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839492374438441861148) (lf 990885382885965866) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1007711) (lf 7748515307749944885286) (lf 1007711) (lf 1007711))) (node (node (lf 15944596496403) (lf 1135014320159031342) (lf 15944596496403) (lf 15944596496403)) (node (lf 2072733) (lf 116559776251988) (lf 2072733) (lf 2072733)) (node (lf 7852597349) (lf 1099005860212703327) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 972888582535069752) (lf 3490073) (lf 3490073))) (node (node (lf 188431) (lf 1080981571400237142) (lf 188431) (lf 188431)) (node (lf 1810629) (lf 8855446067257749012544) (lf 1810629) (lf 1810629)) (node (lf 16980484331) (lf 9002839845076273135624) (lf 16980484331) (lf 16980484331)) (lf 3490127))) (node (node (node (lf 1597587) (lf 878287698908119056) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 105564659515416) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248672278) (lf 990873288258060308) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880279) (lf 8560280123490093989908) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537279629) (lf 1135014318951071772) (lf 10537279629) (lf 10537279629)) (node (lf 101717107859607) (lf 8265096193911231774748) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353237) (lf 118760075100216) (lf 16980353237) (lf 16980353237)) (node (lf 1958111) (lf 891813885987192880) (lf 1958111) (lf 1958111))) (node (node (lf 12282159251) (lf 927848738104918074) (lf 12282159251) (lf 12282159251)) (node (lf 96718788228421268019740704) (lf 7084387489496965791790) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892455) (lf 8117233999950018412552) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 8117513256112264724548) (lf 3326245) (lf 3326245))) (node (node (lf 1564815) (lf 131954482544752) (lf 1564815) (lf 1564815)) (node (lf 13893165199) (lf 981901275053113428) (lf 13893165199) (lf 13893165199)) (node (lf 7449927727) (lf 8117513223126915891208) (lf 7449927727) (lf 7449927727)) (lf 3277149))) (node (node (node (lf 10000375941) (lf 1008913528579162128) (lf 10000375941) (lf 10000375941)) (node (lf 129753983303820) (lf 963875879145439256) (lf 129753983303820) (lf 129753983303820)) (node (lf 123159866687700) (lf 111057050353700) (lf 123159866687700) (lf 123159866687700)) (node (lf 8255135803) (lf 115454224236580) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892722831) (lf 116561320181844) (lf 13892722831) (lf 13892722831)) (node (lf 4362543129) (lf 963865989312331822) (lf 4362543129) (lf 4362543129)) (node (lf 12987084341976450695200) (lf 1099000917779185732) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050817) (lf 1044943972181000240) (lf 17249050817) (lf 17249050817))) (node (node (lf 6107389979) (lf 954870336271843392) (lf 6107389979) (lf 6107389979)) (node (lf 15369674949) (lf 9298239972726016966702) (lf 15369674949) (lf 15369674949)) (node (lf 8121032805) (lf 1098953083654012936) (lf 8121032805) (lf 8121032805)) (node (lf 3391803) (lf 1062968272603676742) (lf 3391803) (lf 3391803))) (node (node (lf 15100813469) (lf 8264843985735028801552) (lf 15100813469) (lf 15100813469)) (node (lf 102158438020456222141603906) (lf 666607518017028104) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323242032) (lf 828739301008605196) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3244397))) (node (node (node (lf 1122313) (lf 105564055535640) (lf 1122313) (lf 1122313)) (node (lf 7583703087) (lf 1080987063388209176) (lf 7583703087) (lf 7583703087)) (node (lf 9224371956933029675162) (lf 860288695038050342) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245805) (lf 1044942872669356068) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 9731940489) (lf 837765199141748782) (lf 9731940489) (lf 9731940489)) (node (lf 12953542813) (lf 102266125090874) (lf 12953542813) (lf 12953542813)) (node (lf 1990885) (lf 1044950569250971730) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 1062970465587003440) (lf 3244301) (lf 3244301))) (node (node (lf 10537361557) (lf 981897981551394894) (lf 10537361557) (lf 10537361557)) (node (lf 180326886850568) (lf 8265096210403906191418) (lf 180326886850568) (lf 180326886850568)) (node (lf 16040960235) (lf 990866690986606600) (lf 16040960235) (lf 16040960235)) (node (lf 3162439) (lf 9003002015344788996178) (lf 3162439) (lf 3162439))) (node (node (lf 56628540203047) (lf 8264925050528321617936) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132995625029) (lf 1062924286098661384) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 828743699055018004) (lf 16443662547) (lf 16443662547)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 13087637539) (lf 1138821) (lf 1138821)) (node (lf 3825606693) (lf 9298239956233342550032) (lf 3825606693) (lf 3825606693)) (node (lf 134704738771141) (lf 81370236092436) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662549) (lf 7748515297854340235284) (lf 16443662549) (lf 16443662549))) (node (node (lf 11476885643) (lf 878307490923020316) (lf 11476885643) (lf 11476885643)) (node (lf 16443138197) (lf 7600923335263932383260) (lf 16443138197) (lf 16443138197)) (node (lf 123709890977949) (lf 108864469516336) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138689183988937637950) (lf 801734195516145706) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182981046450943836164) (lf 927848737836482614) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 532543) (lf 117659287879766) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 6789032397843495747592) (lf 7315693637) (lf 7315693637)) (node (lf 3473693) (lf 1062968271664152632) (lf 3473693) (lf 3473693))) (node (node (lf 1319067) (lf 1008926176385433690) (lf 1319067) (lf 1319067)) (node (lf 1810573) (lf 9298239982621621616704) (lf 1810573) (lf 1810573)) (node (lf 16980517101) (lf 8117450172732132589576) (lf 16980517101) (lf 16980517101)) (lf 3277139))) (node (node (node (lf 1409359877) (lf 783715955024183312) (lf 1409359877) (lf 1409359877)) (node (lf 102816082665643) (lf 119858310889496) (lf 102816082665643) (lf 102816082665643)) (node (lf 119311441748119) (lf 105014500835364) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 828753594659684388) (lf 16577650871) (lf 16577650871))) (node (node (lf 6346382602072256233604) (lf 100067101294627) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7010591510958326464662) (lf 8265105201110486532124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9298167940976811344028) (lf 891820484734795844) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658067577) (lf 1044936275599491120) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429905047) (lf 981886984287633466) (lf 14429905047) (lf 14429905047)) (node (lf 1597507) (lf 864786794020339758) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 747672307484622856) (lf 6912794663) (lf 6912794663)) (node (lf 3309867) (lf 1062968272469459012) (lf 3309867) (lf 3309867))) (node (node (lf 2214830105) (lf 702640708586242064) (lf 2214830105) (lf 2214830105)) (node (lf 1695889) (lf 9298167936022699835476) (lf 1695889) (lf 1695889)) (node (lf 16175194319) (lf 1062968268442927112) (lf 16175194319) (lf 16175194319)) (lf 3408225))) (node (node (node (lf 4764803079) (lf 1134996725959720976) (lf 4764803079) (lf 4764803079)) (node (lf 61026184060967) (lf 1135012667535654936) (lf 61026184060967) (lf 61026184060967)) (node (lf 1794139) (lf 120959097602084) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 129749620228132) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892706439) (lf 119859855065178) (lf 13892706439) (lf 13892706439)) (node (lf 12953526455) (lf 1135002775152721966) (lf 12953526455) (lf 12953526455)) (node (lf 17248821469) (lf 122610043633734) (lf 17248821469) (lf 17248821469)) (node (lf 1157563658807279808) (lf 118760812396592) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 14698111123) (lf 981891934036115520) (lf 14698111123) (lf 14698111123)) (node (lf 5839118407) (lf 864791192066850870) (lf 5839118407) (lf 5839118407)) (node (lf 991337) (lf 8560036922513145774088) (lf 991337) (lf 991337)) (node (lf 3375425) (lf 8707908146763358076998) (lf 3375425) (lf 3375425))) (node (node (lf 1008911880453062800) (lf 837764098355052560) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 102158438020456222074355730) (lf 747672311309844488) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194349) (lf 118756651433996) (lf 16175194349) (lf 16175194349)) (lf 3375473))) (node (node (node (lf 204809) (lf 117658683621400) (lf 204809) (lf 204809)) (node (lf 4362477585) (lf 138546787581976) (lf 4362477585) (lf 4362477585)) (node (lf 53332555817045) (lf 909832139229970470) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050869) (lf 1044956066809085988) (lf 17249050869) (lf 17249050869))) (node (node (lf 3422724115) (lf 878307492130979886) (lf 3422724115) (lf 3422724115)) (node (lf 2072763) (lf 1008911881190768704) (lf 2072763) (lf 2072763)) (node (lf 1990887) (lf 122610312216668) (lf 1990887) (lf 1990887)) (node (lf 3408145) (lf 1099008059235991600) (lf 3408145) (lf 3408145))) (node (node (lf 88521223348365) (lf 1080977173353726030) (lf 88521223348365) (lf 88521223348365)) (node (lf 12175328519692063694914) (lf 1008908579166224442) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250187) (lf 7231925392399170682888) (lf 16846250187) (lf 16846250187)) (node (lf 3375433) (lf 1062977069904658536) (lf 3375433) (lf 3375433))) (node (node (lf 127005875298439) (lf 7084369458605781860368) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734814781461) (lf 76972189581324) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315699) (lf 747678905225494548) (lf 16846315699) (lf 16846315699)) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 107215269134371) (lf 1138823) (lf 1138823)) (node (lf 7046897701) (lf 927827290380009496) (lf 7046897701) (lf 7046897701)) (node (lf 134704470204565) (lf 882786897200971796) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980628) (lf 7748524305053594992660) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 15944059559947) (lf 981874339434151964) (lf 15944059559947) (lf 15944059559947)) (node (lf 2007189) (lf 8855301932278463594524) (lf 2007189) (lf 2007189)) (node (lf 14832853149) (lf 122610311200816) (lf 14832853149) (lf 14832853149)) (node (lf 2105567) (lf 972878685990748202) (lf 2105567) (lf 2105567))) (node (node (lf 954848892909928580) (lf 1008913531129298998) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581247) (lf 1135026964408533082) (lf 1581247) (lf 1581247)) (node (lf 6778560549) (lf 8559919828922833928200) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 972886384317087812) (lf 3440927) (lf 3440927))) (node (node (lf 1826977) (lf 1135026963804553306) (lf 1826977) (lf 1826977)) (node (lf 1062970471896088716) (lf 8855392031758801862734) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15906676909) (lf 7453376393276635529224) (lf 15906676909) (lf 15906676909)) (lf 3473751))) (node (node (node (lf 2483134469) (lf 878304191582781456) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695816810658) (lf 138550008840216) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 9076798002144061571270) (lf 6375735332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872528070710259417144) (lf 93461709930532) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5301739535) (lf 102266125443130) (lf 5301739535) (lf 5301739535)) (node (lf 9076653868811560468630) (lf 1008892086491807772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 1004418178778546244) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 118760409694256) (lf 8658034801) (lf 8658034801))) (node (node (lf 10330428900450345598996) (lf 1080966176089964602) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 680003) (lf 7896161322331974303790) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 828737101985251336) (lf 15638257831) (lf 15638257831)) (node (lf 3277107) (lf 8707908145663846449220) (lf 3277107) (lf 3277107))) (node (node (lf 2214797329) (lf 927820693310210064) (lf 2214797329) (lf 2214797329)) (node (lf 1974497) (lf 8855446081551400173658) (lf 1974497) (lf 1974497)) (node (lf 16040714415) (lf 9003056017858387312648) (lf 16040714415) (lf 16040714415)) (lf 3514795))) (node (node (node (lf 11208302727) (lf 11543011352) (lf 11208302727) (lf 11208302727)) (node (lf 96218744414351) (lf 1135020364117164056) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357895706) (lf 127550328922148) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 891813885987192868) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 26939175837705) (lf 131952939393136) (lf 26939175837705) (lf 26939175837705)) (node (lf 11585104751532957843482) (lf 963870387358842934) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 843877) (lf 945866978798223434) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 1044950569250865200) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 1080971125838446656) (lf 1286173) (lf 1286173)) (node (lf 1035945575865442498) (lf 1080963974181027894) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638249700) (lf 7453250292487068925960) (lf 15638249700) (lf 15638249700)) (node (lf 3506497) (lf 1044953874362597450) (lf 3506497) (lf 3506497))) (node (node (lf 352291) (lf 963864887921655824) (lf 352291) (lf 352291)) (node (lf 133605361361107) (lf 891817738707189768) (lf 133605361361107) (lf 133605361361107)) (node (lf 17248952553) (lf 972878683977482252) (lf 17248952553) (lf 17248952553)) (lf 3506545))) (node (node (node (lf 9195012228) (lf 131954482479128) (lf 9195012228) (lf 9195012228)) (node (lf 1466419) (lf 927836091707932700) (lf 1466419) (lf 1466419)) (node (lf 51133398294557) (lf 990896932522786854) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980549853) (lf 828753594659766310) (lf 16980549853) (lf 16980549853))) (node (node (lf 10403094675) (lf 963865988708352046) (lf 10403094675) (lf 10403094675)) (node (lf 1581229) (lf 954876382243618894) (lf 1581229) (lf 1581229)) (node (lf 1925315) (lf 129757339123820) (lf 1925315) (lf 1925315)) (node (lf 3522833) (lf 8560181060790966075442) (lf 3522833) (lf 3522833))) (node (node (lf 14832345237) (lf 981901280086278228) (lf 14832345237) (lf 14832345237)) (node (lf 99740291233317385788735498) (lf 9298086860234290741312) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930667) (lf 7231952413996934955016) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195211) (lf 9003074078436385194076) (lf 3195211) (lf 3195211))) (node (node (lf 1035927981061849222) (lf 7822284257551779889168) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 64327672045589) (lf 828739303625916428) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867123) (lf 828743699055116308) (lf 68727597867123) (lf 68727597867123)) (lf 3441021))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 7046750245) (lf 864770301345923088) (lf 7046750245) (lf 7046750245)) (node (lf 119311307530389) (lf 945832893937762316) (lf 119311307530389) (lf 119311307530389)) (node (lf 66528306045013) (lf 990873288056373268) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 2885787659) (lf 107213927710748) (lf 2885787659) (lf 2885787659)) (node (lf 12550856883) (lf 1080958479038808092) (lf 12550856883) (lf 12550856883)) (node (lf 68725718556701) (lf 1062940778773078054) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056863) (lf 1098969576328527910) (lf 1056863) (lf 1056863))) (node (node (lf 14161436819) (lf 95668451344430) (lf 14161436819) (lf 14161436819)) (node (lf 16980123805) (lf 981901278542774356) (lf 16980123805) (lf 16980123805)) (node (lf 8929278100447367282850) (lf 1098999263142838335) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 8707746009480191049784) (lf 3326229) (lf 3326229))) (node (node (lf 221207) (lf 981902379597906006) (lf 221207) (lf 221207)) (node (lf 1941707) (lf 8855401031261475225664) (lf 1941707) (lf 1941707)) (node (lf 1639378441600868452) (lf 8117396129536604045320) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3359055))) (node (node (node (lf 1335435) (lf 138551552344099) (lf 1335435) (lf 1335435)) (node (lf 7046897673) (lf 95669054717976) (lf 7046897673) (lf 7046897673)) (node (lf 9003002017000365523092) (lf 1004418175557320724) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 990910675210174484) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321394720901) (lf 1080971123422527516) (lf 86321394720901) (lf 86321394720901)) (node (lf 93696104730989123407855638) (lf 8043708243428550230044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980386013) (lf 882806688410271800) (lf 16980386013) (lf 16980386013)) (node (lf 2023663) (lf 118759201587248) (lf 2023663) (lf 2023663))) (node (node (lf 5838675991) (lf 864793393975787578) (lf 5838675991) (lf 5838675991)) (node (lf 11806208975238511067168) (lf 1135039059036438640) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15906676933) (lf 7305577260705321746440) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 972888583340376132) (lf 3227941) (lf 3227941))) (node (node (lf 1237135) (lf 123158389522528) (lf 1237135) (lf 1237135)) (node (lf 13893198023) (lf 9298167932724164952142) (lf 13893198023) (lf 13893198023)) (node (lf 7584210991) (lf 9002902895471056437256) (lf 7584210991) (lf 7584210991)) (lf 3539291))) (node (node (node (lf 9463472261) (lf 963877532305375248) (lf 9463472261) (lf 9463472261)) (node (lf 15906218155) (lf 100063611633688) (lf 15906218155) (lf 15906218155)) (node (lf 123709622509781) (lf 108864469516324) (lf 123709622509781) (lf 123709622509781)) (node (lf 8389615707) (lf 107756703318052) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301985295) (lf 107215270019136) (lf 5301985295) (lf 5301985295)) (node (lf 3825655833) (lf 864786797510000686) (lf 3825655833) (lf 3825655833)) (node (lf 1843297) (lf 1044942872669577284) (lf 1843297) (lf 1843297)) (node (lf 8657838145) (lf 909835981346619440) (lf 8657838145) (lf 8657838145))) (node (node (lf 1946378251) (lf 927847087293972544) (lf 1946378251) (lf 1946378251)) (node (lf 1613893) (lf 8855446057362144362542) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 990866690986508296) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 8560235114981610897478) (lf 3506487) (lf 3506487))) (node (node (lf 6510092321) (lf 774704907478597648) (lf 6510092321) (lf 6510092321)) (node (lf 1728595) (lf 1135039055815180400) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242088) (lf 828739301008506892) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3309923))) (node (node (node (lf 13355901063) (lf 107214597963800) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664227982) (lf 1135023662652096536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410684874907) (lf 860280998456541222) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227619436) (lf 1098979471933243428) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10035244966473436856328) (lf 138550009159804) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 9224227823600260169882) (lf 864793394579767354) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 1062960569982378058) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3449251) (lf 129756868476976) (lf 3449251) (lf 3449251))) (node (node (lf 10478164982626875817996) (lf 1135014321366990912) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4765294601) (lf 864793391090106426) (lf 4765294601) (lf 4765294601)) (node (lf 7315742763) (lf 891787497708060680) (lf 7315742763) (lf 7315742763)) (node (lf 3260741) (lf 1044953874899468370) (lf 3260741) (lf 3260741))) (node (node (lf 1315106069256880132) (lf 1135001673762045968) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8929206032956583854226) (lf 1044940126038065160) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7718199347) (lf 8560181039900245147660) (lf 7718199347) (lf 7718199347)) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 3825524745) (lf 8265123208911926280208) (lf 3825524745) (lf 3825524745)) (node (lf 121510599237829) (lf 1044912086343999500) (lf 121510599237829) (lf 121510599237829)) (node (lf 13724936101522781798484) (lf 7231952420594004721684) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11476770955) (lf 837759151358033948) (lf 11476770955) (lf 11476770955)) (node (lf 1515699) (lf 7822203199355556839452) (lf 1515699) (lf 1515699)) (node (lf 123709890978005) (lf 105015708942384) (lf 123709890978005) (lf 123709890978005)) (node (lf 974959) (lf 9002893904764476096550) (lf 974959) (lf 974959))) (node (node (lf 15944596496389) (lf 837769597188259894) (lf 15944596496389) (lf 15944596496389)) (node (lf 16979959965) (lf 1135023665873649748) (lf 16979959965) (lf 16979959965)) (node (lf 7047258181) (lf 5460866824533992112136) (lf 7047258181) (lf 7047258181)) (node (lf 3522841) (lf 972892980581646392) (lf 3522841) (lf 3522841))) (node (node (lf 778263) (lf 117660831383638) (lf 778263) (lf 778263)) (node (lf 1941701) (lf 1008911877701107776) (lf 1941701) (lf 1941701)) (node (lf 15906726061) (lf 7453367386077380771848) (lf 15906726061) (lf 15906726061)) (lf 3539279))) (node (node (node (lf 7158066364012550996100) (lf 94568939913232) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 113261241024536) (lf 58827831894059) (lf 58827831894059)) (node (lf 12618104422856248573974) (lf 1044916484390510612) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880247) (lf 9003001981259928535060) (lf 16577880247) (lf 16577880247))) (node (node (lf 11611021453) (lf 95669055676462) (lf 11611021453) (lf 11611021453)) (node (lf 135802102669479) (lf 8855392004271011168284) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803997) (lf 122610043519032) (lf 14832803997) (lf 14832803997)) (node (lf 1958079) (lf 909828284765110320) (lf 1958079) (lf 1958079))) (node (node (lf 14429642899) (lf 954865386523361338) (lf 14429642899) (lf 14429642899)) (node (lf 12953526433) (lf 7822284274044454305838) (lf 12953526433) (lf 12953526433)) (node (lf 7047274567) (lf 8559955857719852957704) (lf 7047274567) (lf 7047274567)) (node (lf 3424553) (lf 8560235113882099269700) (lf 3424553) (lf 3424553))) (node (node (lf 1826959) (lf 1135039058432458864) (lf 1826959) (lf 1826959)) (node (lf 8781650092016033906830) (lf 9298140914424935563348) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 8560235080896750436360) (lf 7449731119) (lf 7449731119)) (lf 3342685))) (node (node (node (lf 13221601413) (lf 1080953530431176720) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 1008911876090232856) (lf 1433647) (lf 1433647)) (node (lf 14564376788) (lf 115455096930340) (lf 14564376788) (lf 14564376788)) (node (lf 16980599003) (lf 14495907876) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745222795) (lf 117659288232022) (lf 11745222795) (lf 11745222795)) (node (lf 8120705081) (lf 1008901985586118702) (lf 8120705081) (lf 8120705081)) (node (lf 12987084341976450695200) (lf 909835982755938374) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248952545) (lf 1062958370958917680) (lf 17248952545) (lf 17248952545))) (node (node (lf 10537361555) (lf 963875884313002048) (lf 10537361555) (lf 10537361555)) (node (lf 14295801989) (lf 8855274924974350483510) (lf 14295801989) (lf 14295801989)) (node (lf 8121098345) (lf 747672308155727880) (lf 8121098345) (lf 8121098345)) (node (lf 3506491) (lf 1098997069622706246) (lf 3506491) (lf 3506491))) (node (node (lf 12953329809) (lf 8855139796094808195088) (lf 12953329809) (lf 12953329809)) (node (lf 102157552558725185994768402) (lf 105012487553032) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577380161132323209264) (lf 882782497342357516) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3309933))) (node (node (node (lf 1677860873) (lf 107215269134360) (lf 1677860873) (lf 1677860873)) (node (lf 35737416622097) (lf 123153356161048) (lf 35737416622097) (lf 35737416622097)) (node (lf 9224371956933029609626) (lf 882810541465698342) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599029) (lf 118760543928356) (lf 16980599029) (lf 16980599029))) (node (node (lf 10805715085) (lf 864786790262095907) (lf 10805715085) (lf 10805715085)) (node (lf 16980123835) (lf 927847087897952320) (lf 16980123835) (lf 16980123835)) (node (lf 1876163) (lf 1062964968028889170) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 1098999263142838320) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230805) (lf 1008919577168183374) (lf 121506572230805) (lf 121506572230805)) (node (lf 180326886834184) (lf 8855392020763685584954) (lf 180326886834184) (lf 180326886834184)) (node (lf 16846266603) (lf 1044909887320358920) (lf 16846266603) (lf 16846266603)) (node (lf 3211591) (lf 9003056058540317540434) (lf 3211591) (lf 3211591))) (node (node (lf 56628540137479) (lf 8855220860888101011472) (lf 56628540137479) (lf 56628540137479)) (node (lf 64327672045651) (lf 1098953083654496264) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880275) (lf 882786895388770324) (lf 16577880275) (lf 16577880275)) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 11544059971) (lf 1204357) (lf 1204357)) (node (lf 3288637449) (lf 1134986279257047056) (lf 3288637449) (lf 3288637449)) (node (lf 119311307415701) (lf 860278798225293332) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461525) (lf 972885281584218132) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13624369291) (lf 927848736091652124) (lf 13624369291) (lf 13624369291)) (node (lf 1515669) (lf 7822284264148849655836) (lf 1515669) (lf 1515669)) (node (lf 14832853205) (lf 111057050353712) (lf 14832853205) (lf 14832853205)) (node (lf 2105595) (lf 882798990016774186) (lf 2105595) (lf 2105595))) (node (node (lf 14295408787) (lf 954870335600754742) (lf 14295408787) (lf 14295408787)) (node (lf 516155) (lf 1135024765385277526) (lf 516155) (lf 516155)) (node (lf 7315693605) (lf 7231754255613330292744) (lf 7315693605) (lf 7315693605)) (node (lf 3490077) (lf 1098997068683182136) (lf 3490077) (lf 3490077))) (node (node (lf 1319063) (lf 1080983768276009050) (lf 1319063) (lf 1319063)) (node (lf 1941645) (lf 1135012667536113728) (lf 1941645) (lf 1941645)) (node (lf 139104396091565) (lf 8560172030501967134728) (lf 139104396091565) (lf 139104396091565)) (lf 3359063))) (node (node (node (lf 2483101701) (lf 878297594512916496) (lf 2483101701) (lf 2483101701)) (node (lf 96218878664843) (lf 123156845821976) (lf 96218878664843) (lf 96218878664843)) (node (lf 135804250415303) (lf 91265840758820) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710259515496) (lf 118758396182564) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1171471) (lf 100067102187574) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 8265123215508996046876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 909834883244310596) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 891820483057057840) (lf 8658067569) (lf 8658067569))) (node (node (lf 963870385950048390) (lf 981891933633462330) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 565315) (lf 9298023799943902789678) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 765686706262540296) (lf 16040927463) (lf 16040927463)) (node (lf 3326251) (lf 1098997069488488516) (lf 3326251) (lf 3326251))) (node (node (lf 2214830097) (lf 94567663861776) (lf 2214830097) (lf 2214830097)) (node (lf 16175079631) (lf 9298239993616737894484) (lf 16175079631) (lf 16175079631)) (node (lf 16175194287) (lf 8560280116893024223240) (lf 16175194287) (lf 16175194287)) (lf 3440993))) (node (node (node (lf 4765048839) (lf 1135014318145765392) (lf 4765048839) (lf 4765048839)) (node (lf 91276186993368266130636814) (lf 981897974504865816) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 51133398278219) (lf 120952655151140) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 134148203610148) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892968591) (lf 123156846370912) (lf 13892968591) (lf 13892968591)) (node (lf 12886417590) (lf 837769597792239670) (lf 12886417590) (lf 12886417590)) (node (lf 17248821465) (lf 990900776048754758) (lf 17248821465) (lf 17248821465)) (node (lf 3162371) (lf 1044946171204288560) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 1008911880586788928) (lf 14698111115) (lf 14698111115)) (node (lf 6912860231) (lf 9298023804341949300790) (lf 6912860231) (lf 6912860231)) (node (lf 131957033582820) (lf 6789167505832317108232) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408193) (lf 9003056051943247773766) (lf 3408193) (lf 3408193))) (node (node (lf 1335331) (lf 864785696119324688) (lf 1335331) (lf 1335331)) (node (lf 120410953392339) (lf 105012487651336) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194345) (lf 1044912086343614476) (lf 16175194345) (lf 16175194345)) (lf 3441009))) (node (node (node (lf 79174032212100) (lf 117660831105048) (lf 79174032212100) (lf 79174032212100)) (node (lf 7583834161) (lf 783720903631814684) (lf 7583834161) (lf 7583834161)) (node (lf 68725987057755) (lf 945860936248999974) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050861) (lf 1062977062656868388) (lf 17249050861) (lf 17249050861))) (node (node (lf 5570207763) (lf 927837191689322542) (lf 5570207763) (lf 5570207763)) (node (lf 12550774941) (lf 1080969475228827712) (lf 12550774941) (lf 12550774941)) (node (lf 1892547) (lf 127557845188703) (lf 1892547) (lf 1892547)) (node (lf 3440913) (lf 972878686527619122) (lf 3440913) (lf 3440913))) (node (node (lf 10805813397) (lf 113262784872526) (lf 10805813397) (lf 10805813397)) (node (lf 12175256455500754599946) (lf 1080966173204283450) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250155) (lf 7305712368694143107080) (lf 16846250155) (lf 16846250155)) (node (lf 3424585) (lf 1099005866923688040) (lf 3424585) (lf 3424585))) (node (node (lf 819750800901554310) (lf 7084387473004291375120) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 64327135158293) (lf 860278797688422412) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 7231871355800711905300) (lf 16309182643) (lf 16309182643)) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 105564055560256) (lf 1204359) (lf 1204359)) (node (lf 7046733833) (lf 954848888546885656) (lf 7046733833) (lf 7046733833)) (node (lf 9003002018649834406084) (lf 1004410478975811604) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 972886381095862292) (lf 2023543) (lf 2023543))) (node (node (lf 15944059559941) (lf 981891931620196380) (lf 15944059559941) (lf 15944059559941)) (node (lf 134152768077972) (lf 864776898415689756) (lf 134152768077972) (lf 134152768077972)) (node (lf 139103053766813) (lf 127556167467056) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105535) (lf 7305793452179133595690) (lf 2105535) (lf 2105535))) (node (node (lf 1237015) (lf 1080963977066709046) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 1080987067414872160) (lf 1564859) (lf 1564859)) (node (lf 15906709733) (lf 666607514057605128) (lf 15906709733) (lf 15906709733)) (node (lf 3473695) (lf 8117459212916736180292) (lf 3473695) (lf 3473695))) (node (node (lf 1269911) (lf 1135026965952036954) (lf 1269911) (lf 1269911)) (node (lf 1695823) (lf 8265105228598277226574) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 7748524298456525225992) (lf 16980484269) (lf 16980484269)) (lf 3490135))) (node (node (node (lf 4630618117) (lf 864780748316999696) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 864786790262095896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8191327264458147414166) (lf 105015306240036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872528070710125199416) (lf 909820588183601188) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3154239499) (lf 107214867365946) (lf 3154239499) (lf 3154239499)) (node (lf 1515577) (lf 9298167905236374257692) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 118760409915460) (lf 1843423) (lf 1843423)) (node (lf 8658034785) (lf 990899676335603760) (lf 8658034785) (lf 8658034785))) (node (node (lf 10330428896601853558792) (lf 1080971125435793466) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1614019) (lf 8265096203806836424750) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 882780298319003656) (lf 16040911047) (lf 16040911047)) (node (lf 3309875) (lf 9003056050843736145988) (lf 3309875) (lf 3309875))) (node (node (lf 4362346521) (lf 1008885487810838544) (lf 4362346521) (lf 4362346521)) (node (lf 1843345) (lf 1008926171352268890) (lf 1843345) (lf 1843345)) (node (lf 8855513644349823500462) (lf 9003074032256896827400) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539297))) (node (node (node (lf 13355786375) (lf 11544059928) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971431) (lf 981901273039798296) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439179) (lf 129755190755364) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 118759604289572) (lf 2072701) (lf 2072701))) (node (node (lf 82208726765350394861289480) (lf 131952938975299) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12550824107) (lf 1008906383632629814) (lf 12550824107) (lf 12550824107)) (node (lf 876645) (lf 118760812568650) (lf 876645) (lf 876645)) (node (lf 3260675) (lf 1062964968028782640) (lf 3260675) (lf 3260675))) (node (node (lf 51129237020685) (lf 107215269593152) (lf 51129237020685) (lf 51129237020685)) (node (lf 963883583311200390) (lf 7600923351756606799930) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16108036326) (lf 8560054936911655288840) (lf 16108036326) (lf 16108036326)) (node (lf 3522881) (lf 1098997069891141706) (lf 3522881) (lf 3522881))) (node (node (lf 417827) (lf 981879286431170576) (lf 417827) (lf 417827)) (node (lf 133605361377491) (lf 909801897895477256) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731837160) (lf 7305793435686459179020) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3539313))) (node (node (node (lf 9664798854) (lf 13087211544) (lf 9664798854) (lf 9664798854)) (node (lf 32439284424723) (lf 954857689472204828) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725718605853) (lf 990883183862710310) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980484317) (lf 882796790993518630) (lf 16980484317) (lf 16980484317))) (node (node (lf 12013707411) (lf 1008901984982138926) (lf 12013707411) (lf 12013707411)) (node (lf 1581213) (lf 1008919577772163150) (lf 1581213) (lf 1581213)) (node (lf 1925283) (lf 134154915053631) (lf 1925283) (lf 1925283)) (node (lf 3178773) (lf 7305793459875714990136) (lf 3178773) (lf 3178773))) (node (node (lf 8117288054694580748428) (lf 1008922877850550356) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14698537163) (lf 8043735284817523802176) (lf 14698537163) (lf 14698537163)) (node (lf 68727060930661) (lf 7305739390291907379208) (lf 68727060930661) (lf 68727060930661)) (lf 3244363)) (node (node (lf 8486322024707295297670) (lf 7896071233846752313360) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135043605) (lf 882782499154460684) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306159701) (lf 882786895388868628) (lf 66528306159701) (lf 66528306159701)) (lf 3473789))))) (node (node (node (node (node (lf 548869) (lf 3408255) (lf 548869) (lf 548869)) (node (lf 3825606695) (lf 9298023783451228373008) (lf 3825606695) (lf 3825606695)) (node (lf 121510330785941) (lf 118756651819020) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936103172250681444) (lf 1044916484390125588) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5033271307) (lf 783715955829489692) (lf 5033271307) (lf 5033271307)) (node (lf 12282388627) (lf 94568469954588) (lf 12282388627) (lf 12282388627)) (node (lf 12839492374438441861204) (lf 1098983323579875366) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007735) (lf 972878685722312742) (lf 1007735) (lf 1007735))) (node (node (lf 7748434236364146507923) (lf 107214061633582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1417373) (lf 1008922876307046484) (lf 1417373) (lf 1417373)) (node (lf 1876069) (lf 1062977062656868447) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 972886383511781432) (lf 3375385) (lf 3375385))) (node (node (lf 221199) (lf 1008923975214694486) (lf 221199) (lf 221199)) (node (lf 1663117) (lf 8265123235300205346880) (lf 1663117) (lf 1663117)) (node (lf 139104396091627) (lf 8560117987306438590472) (lf 139104396091627) (lf 139104396091627)) (lf 3440975))) (node (node (node (lf 1597579) (lf 107212047581200) (lf 1597579) (lf 1597579)) (node (lf 10920940896786177097736) (lf 100067101294616) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 9003002018649834291348) (lf 118757188689940) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986798647) (lf 1044953870738718740) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731940485) (lf 107212853674012) (lf 9731940485) (lf 9731940485)) (node (lf 93696104730989123407757334) (lf 8265069172313467502620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101304989) (lf 891813887665029176) (lf 15101304989) (lf 15101304989)) (node (lf 2023647) (lf 1044932977064558640) (lf 2023647) (lf 2023647))) (node (node (lf 5838659591) (lf 878307492936286266) (lf 5838659591) (lf 5838659591)) (node (lf 11806492703664705568800) (lf 138550008840312) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443547845) (lf 7748299118475156291592) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 8117477227315245695044) (lf 3260709) (lf 3260709))) (node (node (lf 1564823) (lf 1135030262339436640) (lf 1564823) (lf 1564823)) (node (lf 16040714443) (lf 8265105231896812109908) (lf 16040714443) (lf 16040714443)) (node (lf 7449960495) (lf 8560199052099731406856) (lf 7449960495) (lf 7449960495)) (lf 3178845))) (node (node (node (lf 10000343173) (lf 981891930814890000) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125901) (lf 927847081589604376) (lf 130303739125901) (lf 130303739125901)) (node (lf 123159866687700) (lf 108858027065380) (lf 123159866687700) (lf 123159866687700)) (node (lf 8389615675) (lf 108856349163556) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956871) (lf 113261241720910) (lf 9731956871) (lf 9731956871)) (node (lf 8120639543) (lf 927837192293302318) (lf 8120639543) (lf 8120639543)) (node (lf 1585337444088922204) (lf 1062957271447494724) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 17249050865) (lf 118760543928368) (lf 17249050865) (lf 17249050865))) (node (node (lf 3959660571) (lf 927848738507571264) (lf 3959660571) (lf 3959660571)) (node (lf 6778691653) (lf 1008901982096457774) (lf 6778691653) (lf 6778691653)) (node (lf 9076870068535266164902) (lf 1044909887320260616) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522871) (lf 990910678565617734) (lf 3522871) (lf 3522871))) (node (node (lf 10805813393) (lf 6420169578360718196752) (lf 10805813393) (lf 10805813393)) (node (lf 50033618231379) (lf 105014501302310) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991999184944) (lf 1044912086343516172) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3342691))) (node (node (node (lf 13356032135) (lf 102265520603160) (lf 13356032135) (lf 13356032135)) (node (lf 4362477615) (lf 1080981565829988376) (lf 4362477615) (lf 4362477615)) (node (lf 9224371956933029675210) (lf 105014500917286) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227619420) (lf 891820483057057828) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 9731956877) (lf 138551552737404) (lf 9731956877) (lf 9731956877)) (node (lf 1581243) (lf 1008908582655885370) (lf 1581243) (lf 1581243)) (node (lf 1892581) (lf 122610043732050) (lf 1892581) (lf 1892581)) (node (lf 3383707) (lf 134154915053616) (lf 3383707) (lf 3383707))) (node (node (lf 10478164982626875768844) (lf 954876383787122766) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 7047012361) (lf 9298023806540972556346) (lf 7047012361) (lf 7047012361)) (node (lf 7449960523) (lf 909801896485978120) (lf 7449960523) (lf 7449960523)) (node (lf 3293509) (lf 1098997070428012626) (lf 3293509) (lf 3293509))) (node (node (lf 1368103) (lf 7084333429808762830864) (lf 1368103) (lf 1368103)) (node (lf 8929206034056095482002) (lf 1044909887320743944) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 1044953870201847820) (lf 16577896691) (lf 16577896691)) (lf 3375481)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897703) (lf 8855446040869469945872) (lf 7046897703) (lf 7046897703)) (node (lf 134705007239381) (lf 1062926485121916940) (lf 134705007239381) (lf 134705007239381)) (node (lf 13724936103172250566740) (lf 972878684514353172) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13624254603) (lf 878304192388087836) (lf 13624254603) (lf 13624254603)) (node (lf 1466517) (lf 8855220867485170778140) (lf 1466517) (lf 1466517)) (node (lf 15101305051) (lf 107764957872176) (lf 15101305051) (lf 15101305051)) (node (lf 974943) (lf 9002956955159259398182) (lf 974943) (lf 974943))) (node (node (lf 46731190542357) (lf 864791194952532022) (lf 46731190542357) (lf 46731190542357)) (node (lf 1135012671697289372) (lf 1008923975818674262) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 7047258149) (lf 630578717038575624) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 990910677626093624) (lf 3375389) (lf 3375389))) (node (node (lf 778255) (lf 1135024766928781398) (lf 778255) (lf 778255)) (node (lf 1613965) (lf 9298167925027583557696) (lf 1613965) (lf 1613965)) (node (lf 139104396091621) (lf 7748515291257270468616) (lf 139104396091621) (lf 139104396091621)) (lf 3162451))) (node (node (node (lf 1089541) (lf 94567664214032) (lf 1089541) (lf 1089541)) (node (lf 10994736874783047434250) (lf 116559775957016) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119311441748167) (lf 1062930883168428052) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 9003056024455457079316) (lf 16577781975) (lf 16577781975))) (node (node (lf 11610988677) (lf 95669054890030) (lf 11610988677) (lf 11610988677)) (node (lf 135802102669463) (lf 954848890963263516) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103053717661) (lf 1044936275599810616) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445859000902036996286) (lf 118759604289584) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282159239) (lf 954870335869190202) (lf 12282159239) (lf 12282159239)) (node (lf 17248559289) (lf 8265006131814288850990) (lf 17248559289) (lf 17248559289)) (node (lf 7047274535) (lf 8707529810309797806088) (lf 7047274535) (lf 7047274535)) (node (lf 3522857) (lf 990910678431400004) (lf 3522857) (lf 3522857))) (node (node (lf 8191210140627507527822) (lf 1135039060579942512) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1843407) (lf 8855446078252865290324) (lf 1843407) (lf 1843407)) (node (lf 16175194347) (lf 990910674404868104) (lf 16175194347) (lf 16175194347)) (lf 3318163))) (node (node (node (lf 13221666949) (lf 1080971122617221136) (lf 13221666949) (lf 13221666949)) (node (lf 26941189349415) (lf 1080969471201902616) (lf 26941189349415) (lf 26941189349415)) (node (lf 15034163414) (lf 14496292900) (lf 15034163414) (lf 15034163414)) (node (lf 16980598971) (lf 120952453464100) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892706443) (lf 117660831809622) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023577) (lf 1080959579624177710) (lf 66524816023577) (lf 66524816023577)) (node (lf 1585337444088922144) (lf 945864779774967878) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17248952513) (lf 1098987168514752560) (lf 17248952513) (lf 17248952513))) (node (node (lf 12550643867) (lf 963877535526600768) (lf 12550643867) (lf 12550643867)) (node (lf 1026937276495052932) (lf 7822284278442500816950) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121098345) (lf 6789149491433807593480) (lf 8121098345) (lf 8121098345)) (node (lf 3522875) (lf 8560280150977884684358) (lf 3522875) (lf 3522875))) (node (node (lf 15100813457) (lf 783720902826508304) (lf 15100813457) (lf 15100813457)) (node (lf 102158438002440724053245970) (lf 74773166325768) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132188991536) (lf 891789696731316236) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3342701))) (node (node (node (lf 1677860873) (lf 113262784528408) (lf 1677860873) (lf 1677860873)) (node (lf 62126769446959) (lf 131949449314328) (lf 62126769446959) (lf 62126769446959)) (node (lf 9224371956382669815962) (lf 882796792805621798) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599021) (lf 1044943972181000228) (lf 16980599021) (lf 16980599021))) (node (node (lf 10805715081) (lf 864786796906020910) (lf 10805715081) (lf 10805715081)) (node (lf 1532077) (lf 954868685662224448) (lf 1532077) (lf 1532077)) (node (lf 1876131) (lf 1099000918718709842) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 1062977062656868400) (lf 3326221) (lf 3326221))) (node (node (lf 10537361549) (lf 1008919579315667022) (lf 10537361549) (lf 10537361549)) (node (lf 1663051) (lf 8265123232001670463546) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1062924286098276360) (lf 15906726059) (lf 15906726059)) (node (lf 3227975) (lf 1044956074325377116) (lf 3227975) (lf 3227975))) (node (node (lf 100617059360903) (lf 783705508053106704) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132995624981) (lf 666609717040283660) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880243) (lf 1044916484390027284) (lf 16577880243) (lf 16577880243)) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 95668450910254) (lf 1335429) (lf 1335429)) (node (lf 7046832165) (lf 94568469200920) (lf 7046832165) (lf 7046832165)) (node (lf 134704738771093) (lf 747678908379611156) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980549861) (lf 8117450179329202356244) (lf 16980549861) (lf 16980549861))) (node (node (lf 13624500363) (lf 954870333855924252) (lf 13624500363) (lf 13624500363)) (node (lf 2007225) (lf 8043645193033766928412) (lf 2007225) (lf 2007225)) (node (lf 139103053766869) (lf 14967046192) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105591) (lf 909820588183650346) (lf 2105591) (lf 2105591))) (node (node (lf 14295474325) (lf 981891933365026870) (lf 14295474325) (lf 14295474325)) (node (lf 516151) (lf 1008926174841929818) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 7305541231908302716936) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 7453376426261984362564) (lf 3522845) (lf 3522845))) (node (node (lf 1319055) (lf 1080983770423492698) (lf 1319055) (lf 1319055)) (node (lf 15906611397) (lf 8043735292514105196622) (lf 15906611397) (lf 15906611397)) (node (lf 16175177901) (lf 8707745983091911983112) (lf 16175177901) (lf 16175177901)) (lf 3408215))) (node (node (node (lf 4630585349) (lf 878301992559493136) (lf 4630585349) (lf 4630585349)) (node (lf 129204361732267) (lf 131952938975256) (lf 129204361732267) (lf 129204361732267)) (node (lf 119311441649815) (lf 105014769303588) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872528070710259515448) (lf 1044926379994693668) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1140973579) (lf 100067101401142) (lf 1140973579) (lf 1140973579)) (node (lf 9076653869361651925142) (lf 9298140883638609985564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 1004413780731969604) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 909834881834975280) (lf 8658067553) (lf 8658067553))) (node (node (lf 31337759285257) (lf 1008908582051905594) (lf 31337759285257) (lf 31337759285257)) (node (lf 581699) (lf 7822347324439237607470) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 74770012209160) (lf 16577798375) (lf 16577798375)) (node (lf 3359023) (lf 8560280149878373056580) (lf 3359023) (lf 3359023))) (node (node (lf 4362346525) (lf 837748699420622864) (lf 4362346525) (lf 4362346525)) (node (lf 15101190289) (lf 8265123247394833252438) (lf 15101190289) (lf 15101190289)) (node (lf 16040943791) (lf 9003001974662858768392) (lf 16040943791) (lf 16040943791)) (lf 3473761))) (node (node (node (lf 9597689991) (lf 89620666875928) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 1008919572671741976) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 67626072694859) (lf 122610311200804) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250171) (lf 1044932977064558628) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187857) (lf 123158389948512) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 864791195556511798) (lf 1531963) (lf 1531963)) (node (lf 15101272225) (lf 1044943972181205062) (lf 15101272225) (lf 15101272225)) (node (lf 3187075) (lf 1062960569982206000) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 1008913531800387648) (lf 14698373275) (lf 14698373275)) (node (lf 56630687883271) (lf 8265069186607118663734) (lf 56630687883271) (lf 56630687883271)) (node (lf 131957033582820) (lf 7231889363602151653384) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440961) (lf 9003074066341757288518) (lf 3440961) (lf 3440961))) (node (node (lf 303139) (lf 927836090902626320) (lf 303139) (lf 303139)) (node (lf 133605092925651) (lf 828737104602660872) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175177961) (lf 1062926485121531916) (lf 16175177961) (lf 16175177961)) (lf 3457393))) (node (node (node (lf 79174032212100) (lf 119859854393368) (lf 79174032212100) (lf 79174032212100)) (node (lf 7583703057) (lf 819749700650844188) (lf 7583703057) (lf 7583703057)) (node (lf 53332555816989) (lf 118760074952742) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050845) (lf 1099005860212703268) (lf 17249050845) (lf 17249050845))) (node (node (lf 5570453523) (lf 927848737299611694) (lf 5570453523) (lf 5570453523)) (node (lf 16980074669) (lf 105564659974208) (lf 16980074669) (lf 16980074669)) (node (lf 1892515) (lf 127558315868264) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 7305793456577180106802) (lf 3457297) (lf 3457297))) (node (node (lf 121506840682645) (lf 1135020368882270286) (lf 121506840682645) (lf 121506840682645)) (node (lf 12175328513094792527882) (lf 8265069192104676802624) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15772246187) (lf 8117369107938839773192) (lf 15772246187) (lf 15772246187)) (node (lf 3457353) (lf 1099008065946943596) (lf 3457353) (lf 3457353))) (node (node (lf 1035927981531652258) (lf 8855274904083629555728) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 64327672045637) (lf 765688908842614796) (lf 64327672045637) (lf 64327672045637)) (node (lf 9224480056519836713138) (lf 7748380189865518874644) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 116561319460899) (lf 1335431) (lf 1335431)) (node (lf 3825606665) (lf 1008892084880637976) (lf 3825606665) (lf 3825606665)) (node (lf 8117540287063797563540) (lf 891794096455729172) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121147507) (lf 8117459186528457113620) (lf 8121147507) (lf 8121147507))) (node (node (lf 1206973497100812292) (lf 1008895937198424092) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1499191) (lf 9298023790048298139676) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 129749620613168) (lf 15101305045) (lf 15101305045)) (node (lf 2056439) (lf 972885283060613162) (lf 2056439) (lf 2056439))) (node (node (lf 1677910035) (lf 1080971125167358006) (lf 1677910035) (lf 1677910035)) (node (lf 1564855) (lf 123156846018656) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 666607514862911496) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 8560181070686570725444) (lf 3490079) (lf 3490079))) (node (node (lf 1269903) (lf 1080987066810892384) (lf 1269903) (lf 1269903)) (node (lf 61028197556295) (lf 8265123242996786741326) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368016167084) (lf 972886380290555912) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3359067))) (node (node (node (lf 2483200005) (lf 878307490117713936) (lf 2483200005) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 954858784151683096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9076798002144061571222) (lf 107764957872164) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 1044928579017981988) (lf 2056315) (lf 2056315))) (node (node (lf 5301723147) (lf 105564659515427) (lf 5301723147) (lf 5301723147)) (node (lf 4362543159) (lf 1080949680529866780) (lf 4362543159) (lf 4362543159)) (node (lf 1827035) (lf 122610043617348) (lf 1827035) (lf 1827035)) (node (lf 8658034753) (lf 1044942872669356080) (lf 8658034753) (lf 8658034753))) (node (node (lf 10330428900450345598984) (lf 107214866939962) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1630403) (lf 8855392014166615818286) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 891787497707962376) (lf 16040911015) (lf 16040911015)) (node (lf 3326259) (lf 8560199086184591867974) (lf 3326259) (lf 3326259))) (node (node (lf 6509830169) (lf 1080943082922508304) (lf 6509830169) (lf 6509830169)) (node (lf 1974417) (lf 9298167939321234718810) (lf 1974417) (lf 1974417)) (node (lf 1974385) (lf 666609713080860684) (lf 1974385) (lf 1974385)) (lf 3162467))) (node (node (node (lf 11208351879) (lf 11543273496) (lf 11208351879) (lf 11208351879)) (node (lf 855780147877691534) (lf 1008922871206674456) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733439131) (lf 129749620613156) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732019293) (lf 990893079265738788) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10035172900632860393480) (lf 131954482970736) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12550758555) (lf 1080963977670688822) (lf 12550758555) (lf 12550758555)) (node (lf 942181) (lf 122610043666506) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 1098993765584617520) (lf 3285391) (lf 3285391))) (node (node (lf 10477894764999764770828) (lf 1135012667535654947) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1035941177349128326) (lf 7822284280641524072506) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16108036324) (lf 8707628889501600137224) (lf 16108036324) (lf 16108036324)) (node (lf 3547567) (lf 9003002010946742485066) (lf 3547567) (lf 3547567))) (node (node (lf 1368227) (lf 1008900884195442704) (lf 1368227) (lf 1368227)) (node (lf 8929206034056162730178) (lf 122610043125768) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1990771) (lf 972885281047347212) (lf 1990771) (lf 1990771)) (lf 3178869))) (node (node (node (lf 9664798852) (lf 138549404860440) (lf 9664798852) (lf 9664798852)) (node (lf 63225878470707) (lf 963864888726962204) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725987057749) (lf 1004423674323501094) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131228) (lf 118758396264486) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14161191059) (lf 1008913530592428078) (lf 14161191059) (lf 14161191059)) (node (lf 2072769) (lf 1080977171810222158) (lf 2072769) (lf 2072769)) (node (lf 1990851) (lf 134155385634932) (lf 1990851) (lf 1990851)) (node (lf 3227925) (lf 972885284000137272) (lf 3227925) (lf 3227925))) (node (node (lf 270359) (lf 1080980471888609364) (lf 270359) (lf 270359)) (node (lf 8634058124478159274122) (lf 8265096213702441074752) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639371844329750628) (lf 7453313342881852227592) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3260747)) (node (node (lf 3288653861) (lf 8043645186436697161744) (lf 3288653861) (lf 3288653861)) (node (lf 121510599237843) (lf 1004410478438940684) (lf 121510599237843) (lf 121510599237843)) (node (lf 68727329415253) (lf 891794094777827348) (lf 68727329415253) (lf 68727329415253)) (lf 3506557))))) (node (node (node (node (node (lf 90119) (lf 3441023) (lf 90119) (lf 90119)) (node (lf 3288653833) (lf 8265096187314162008080) (lf 3288653833) (lf 3288653833)) (node (lf 134704470319301) (lf 122610043158540) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936103172250681428) (lf 1062930883168043028) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5033517067) (lf 878297595318222876) (lf 5033517067) (lf 5033517067)) (node (lf 16308953267) (lf 1135001674567352348) (lf 16308953267) (lf 16308953267)) (node (lf 12839366271999406669852) (lf 1004410480452206634) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007727) (lf 8560118003799113007142) (lf 1007727) (lf 1007727))) (node (node (lf 1220629) (lf 1135002774548742190) (lf 1220629) (lf 1220629)) (node (lf 2072749) (lf 1080980470345105492) (lf 2072749) (lf 2072749)) (node (lf 7315726437) (lf 1099005860212703295) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 8560181064089500958776) (lf 3424537) (lf 3424537))) (node (node (lf 778267) (lf 1008923977362178134) (lf 778267) (lf 778267)) (node (lf 14832722117) (lf 9298140903429819285568) (lf 14832722117) (lf 14832722117)) (node (lf 16175177963) (lf 8707691939896383438856) (lf 16175177963) (lf 16175177963)) (lf 3457359))) (node (node (node (lf 1335443) (lf 734172510832263184) (lf 1335443) (lf 1335443)) (node (lf 10920940896786848202760) (lf 102266124582936) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 1761367) (lf 122610043224084) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 1098997066267262996) (lf 7986667575) (lf 7986667575))) (node (node (lf 95118293082253) (lf 1134996726765027356) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107957927) (lf 8043735265026314502172) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218653) (lf 909828286174543928) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023615) (lf 882806686598234160) (lf 2023615) (lf 2023615))) (node (node (lf 5838921751) (lf 927843788759089210) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705503264) (lf 7822239238048180518958) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1099008067021611204) (lf 972858892499451912) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3309861) (lf 972892981386952772) (lf 3309861) (lf 3309861))) (node (node (lf 1826967) (lf 1135030264486920288) (lf 1826967) (lf 1826967)) (node (lf 16040714439) (lf 8265123246295321624660) (lf 16040714439) (lf 16040714439)) (node (lf 7449927759) (lf 8707773004689676255240) (lf 7449927759) (lf 7449927759)) (lf 3244381))) (node (node (node (lf 13221568645) (lf 1008895936393117712) (lf 13221568645) (lf 13221568645)) (node (lf 15906218125) (lf 954868679756480536) (lf 15906218125) (lf 15906218125)) (node (lf 123159866687700) (lf 111063492804644) (lf 123159866687700) (lf 123159866687700)) (node (lf 8255332443) (lf 111055640854564) (lf 8255332443) (lf 8255332443))) (node (node (lf 11745239183) (lf 113262785298510) (lf 11745239183) (lf 11745239183)) (node (lf 66524279136281) (lf 954858790057574446) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585320401457348640) (lf 1062972120760156228) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 17249050849) (lf 990900775847247920) (lf 17249050849) (lf 17249050849))) (node (node (lf 6107144219) (lf 954868679756505152) (lf 6107144219) (lf 6107144219)) (node (lf 11953940565910645915652) (lf 9298167915131978907694) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 1062924286098178056) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 1044953874094161990) (lf 3359035) (lf 3359035))) (node (node (lf 12953329821) (lf 7084252365015470014480) (lf 12953329821) (lf 12953329821)) (node (lf 63228026200147) (lf 630578720997998600) (lf 63228026200147) (lf 63228026200147)) (node (lf 13577312605488510992432) (lf 747674507178983436) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3178861))) (node (node (node (lf 7305658333200028598407) (lf 107214866432024) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288719377) (lf 1008926169741606936) (lf 3288719377) (lf 3288719377)) (node (lf 8191345281055680184474) (lf 860285396503117862) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227553884) (lf 118760409694244) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 9731956873) (lf 819750800632234030) (lf 9731956873) (lf 9731956873)) (node (lf 12953542829) (lf 1080966176693944378) (lf 12953542829) (lf 12953542829)) (node (lf 1925349) (lf 990907373118521426) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 1044956066809086000) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 963883583041880142) (lf 86322065875085) (lf 86322065875085)) (node (lf 7046995977) (lf 8265069188806141919290) (lf 7046995977) (lf 7046995977)) (node (lf 7181262891) (lf 118756382998536) (lf 7181262891) (lf 7181262891)) (node (lf 3342661) (lf 8560280157574954451026) (lf 3342661) (lf 3342661))) (node (node (lf 3691372583) (lf 7822203192758487072784) (lf 3691372583) (lf 3691372583)) (node (lf 1744981) (lf 1044957718224109576) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 81367081975828) (lf 16846332147) (lf 16846332147)) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 13086515224) (lf 1106053) (lf 1106053)) (node (lf 7046750217) (lf 1080943083460100112) (lf 7046750217) (lf 7046750217)) (node (lf 121510599237781) (lf 105013292859412) (lf 121510599237781) (lf 121510599237781)) (node (lf 16980549875) (lf 7305793440084505690132) (lf 16980549875) (lf 16980549875))) (node (node (lf 11476787339) (lf 864780749122306076) (lf 11476787339) (lf 11476787339)) (node (lf 2007219) (lf 8855256896282189807644) (lf 2007219) (lf 2007219)) (node (lf 139103322218715) (lf 107758515421232) (lf 139103322218715) (lf 139103322218715)) (node (lf 909407) (lf 1044953871946678310) (lf 909407) (lf 909407))) (node (node (lf 10182981044251920580612) (lf 878307492667850806) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564735) (lf 1080981569856733270) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 630578717843881992) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 1044953873154637880) (lf 3391773) (lf 3391773))) (node (node (lf 86441664369572614215221262) (lf 1008926174237950042) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1941725) (lf 1080969471739166784) (lf 1941725) (lf 1941725)) (node (lf 16175177957) (lf 972885280778911752) (lf 16175177957) (lf 16175177957)) (lf 3227987))) (node (node (node (lf 872488965) (lf 107213927612432) (lf 872488965) (lf 872488965)) (node (lf 10994736881380117200906) (lf 117659287601176) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 135804250415315) (lf 1099000914557960212) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781943) (lf 91262686642212) (lf 16577781943) (lf 16577781943))) (node (node (lf 11611119757) (lf 107214062059566) (lf 11611119757) (lf 11611119757)) (node (lf 135801968418983) (lf 9298113862040845713436) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353181) (lf 1062950674377728056) (lf 16980353181) (lf 16980353181)) (node (lf 2105473) (lf 990893079265738800) (lf 2105473) (lf 2105473))) (node (node (lf 14429642887) (lf 963872585778118714) (lf 14429642887) (lf 14429642887)) (node (lf 1153027620231119008) (lf 8855301942174068244526) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7986798663) (lf 9002677715489687502856) (lf 7986798663) (lf 7986798663)) (node (lf 3162411) (lf 1044953873959944260) (lf 3162411) (lf 3162411))) (node (node (lf 1318945) (lf 138551552344184) (lf 1318945) (lf 1318945)) (node (lf 1974479) (lf 1008922872817385556) (lf 1974479) (lf 1974479)) (node (lf 16175194343) (lf 1044953869933412360) (lf 16175194343) (lf 16175194343)) (lf 3375457))) (node (node (node (lf 882786900221427845) (lf 107212048367632) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 61026184060971) (lf 105561169854488) (lf 61026184060971) (lf 61026184060971)) (node (lf 15034163412) (lf 14967046180) (lf 15034163412) (lf 15034163412)) (node (lf 16846315739) (lf 127550328537124) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745222791) (lf 119858311487578) (lf 11745222791) (lf 11745222791)) (node (lf 8120639513) (lf 95669055324206) (lf 8120639513) (lf 8120639513)) (node (lf 15101305049) (lf 118760544133190) (lf 15101305049) (lf 15101305049)) (node (lf 17248821441) (lf 945866977925742640) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698127515) (lf 981890282822516800) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 8855301946572114755638) (lf 1630279) (lf 1630279)) (node (lf 925801) (lf 972868788104249352) (lf 925801) (lf 925801)) (node (lf 3350935) (lf 9003002008747719229510) (lf 3350935) (lf 3350935))) (node (node (lf 15101075617) (lf 819749699845537808) (lf 15101075617) (lf 15101075617)) (node (lf 102158438020455122562727954) (lf 860278797419986952) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507192107241) (lf 945832893065068556) (lf 132507192107241) (lf 132507192107241)) (lf 3285391))) (node (node (node (lf 139273) (lf 116561319460888) (lf 139273) (lf 139273)) (node (lf 62125695688721) (lf 1135039055815114776) (lf 62125695688721) (lf 62125695688721)) (node (lf 1810525) (lf 891817740720455718) (lf 1810525) (lf 1810525)) (node (lf 16980599005) (lf 127557845188644) (lf 16980599005) (lf 16980599005))) (node (node (lf 720655664502898824) (lf 864786790463569966) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1532061) (lf 963875884916981824) (lf 1532061) (lf 1532061)) (node (lf 1925351) (lf 120960775348316) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 1099005860212703280) (lf 3375377) (lf 3375377))) (node (node (lf 14832345243) (lf 1080977171206242382) (lf 14832345243) (lf 14832345243)) (node (lf 58829979639883) (lf 8855446063959214129210) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943787) (lf 1098953083654111240) (lf 16040943787) (lf 16040943787)) (node (lf 3342663) (lf 1098999269853921372) (lf 3342663) (lf 3342663))) (node (node (lf 127005875364007) (lf 9297942718657935556624) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327135158341) (lf 105012755988492) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 1098959680723779604) (lf 16846315731) (lf 16846315731)) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 102265520676922) (lf 1597573) (lf 1597573)) (node (lf 3825508361) (lf 864776894657298456) (lf 3825508361) (lf 3825508361)) (node (lf 134705007206597) (lf 81370236190740) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549845) (lf 8560172037099036901396) (lf 16980549845) (lf 16980549845))) (node (node (lf 1155085) (lf 963877533110681628) (lf 1155085) (lf 1155085)) (node (lf 16443187349) (lf 8265006121918684200988) (lf 16443187349) (lf 16443187349)) (node (lf 16980353243) (lf 120952655151152) (lf 16980353243) (lf 16980353243)) (node (lf 2105583) (lf 118758664699946) (lf 2105583) (lf 2105583))) (node (node (lf 14295408773) (lf 1008906383028650038) (lf 14295408773) (lf 14295408773)) (node (lf 516143) (lf 1080983768879988826) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 972854494452875272) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 7748524331441874059332) (lf 3359007) (lf 3359007))) (node (node (lf 1564833) (lf 119859854639194) (lf 1564833) (lf 1564833)) (node (lf 15906414733) (lf 8265096221399022469198) (lf 15906414733) (lf 15906414733)) (node (lf 16980484325) (lf 9002893888271801679880) (lf 16980484325) (lf 16980484325)) (lf 3424599))) (node (node (node (lf 1409392645) (lf 837759150552727568) (lf 1409392645) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 11543707672) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 118211661586583) (lf 12818186276) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164280) (lf 1062940778772611108) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3154255887) (lf 107214598930486) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651826838) (lf 8855446047466539712540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 945863680263340100) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 945863679390810160) (lf 8658067521) (lf 8658067521))) (node (node (lf 10330320810210796666888) (lf 1008913531397734458) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 614467) (lf 9298086850338686091310) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 801715503818375176) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 9003002007648207601732) (lf 3162419) (lf 3162419))) (node (node (lf 6509830173) (lf 864770297587499024) (lf 6509830173) (lf 6509830173)) (node (lf 16174932113) (lf 8855446079352376918102) (lf 16174932113) (lf 16174932113)) (node (lf 16040911023) (lf 8707908112678497615880) (lf 16040911023) (lf 16040911023)) (lf 3490145))) (node (node (node (lf 10134560903) (lf 107212852920344) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 113257751363608) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 104576584825608357357961242) (lf 127556167467044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 882806686598234148) (lf 16846119099) (lf 16846119099))) (node (node (lf 26939175854093) (lf 131952938975267) (lf 26939175854093) (lf 26939175854093)) (node (lf 11585104751532957909018) (lf 954863188104085558) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9445746397716005191840) (lf 1062958370959122502) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3219847) (lf 990907372917112880) (lf 3219847) (lf 3219847))) (node (node (lf 8043618171440365453450) (lf 1080969474624847936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768159698950) (lf 954863184614424630) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957033582820) (lf 7305676339897124077576) (lf 131957033582820) (lf 131957033582820)) (node (lf 3473729) (lf 8117513259410799607882) (lf 3473729) (lf 3473729))) (node (node (lf 319523) (lf 954857688666898448) (lf 319523) (lf 319523)) (node (lf 118211795902611) (lf 882780300131205128) (lf 118211795902611) (lf 118211795902611)) (node (lf 17248952557) (lf 7231952416195958210572) (lf 17248952557) (lf 17248952557)) (lf 3482023))) (node (node (node (lf 79174032212100) (lf 123158389325848) (lf 79174032212100) (lf 79174032212100)) (node (lf 62126769446929) (lf 864785696924631068) (lf 62126769446929) (lf 62126769446929)) (node (lf 68725718605909) (lf 122610043371558) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980549869) (lf 801731996492890150) (lf 16980549869) (lf 16980549869))) (node (node (lf 10134659219) (lf 954870335063883822) (lf 10134659219) (lf 10134659219)) (node (lf 16980074653) (lf 1135012670757371968) (lf 16980074653) (lf 16980074653)) (node (lf 1990891) (lf 129756868477023) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 8560172053591711318066) (lf 3490065) (lf 3490065))) (node (node (lf 10537312397) (lf 963886881576763476) (lf 10537312397) (lf 10537312397)) (node (lf 12175328519691862294538) (lf 927847084408291392) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941613) (lf 8560090965708674318344) (lf 1941613) (lf 1941613)) (node (lf 3162443) (lf 9003056064037875679324) (lf 3162443) (lf 3162443))) (node (node (lf 1035923583015338118) (lf 7600923328666862616592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132995510293) (lf 801717705861644300) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 9002758786880050085908) (lf 2007157) (lf 2007157)) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 123158389325859) (lf 1597575) (lf 1597575)) (node (lf 7046897713) (lf 1080949679992307736) (lf 7046897713) (lf 7046897713)) (node (lf 9003002018649834406036) (lf 909808494965243924) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147495) (lf 8560181044298291658772) (lf 8121147495) (lf 8121147495))) (node (node (lf 1206980094170578948) (lf 1008913529384468508) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 65424633258007) (lf 7822347314543632957468) (lf 65424633258007) (lf 65424633258007)) (node (lf 139103322218709) (lf 134148203995184) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056431) (lf 8560172049193664806954) (lf 2056431) (lf 2056431))) (node (node (lf 1677910023) (lf 107214598504502) (lf 1677910023) (lf 1677910023)) (node (lf 1564847) (lf 1135030262943416416) (lf 1564847) (lf 1564847)) (node (lf 15638241477) (lf 6789068426640514777096) (lf 15638241477) (lf 15638241477)) (node (lf 3522847) (lf 8707755023276515573828) (lf 3522847) (lf 3522847))) (node (node (lf 1564827) (lf 1080987068958376032) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339945998) (lf 9298140911126400680014) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1957999) (lf 8117459179931387346952) (lf 1957999) (lf 1957999)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 927848735286345744) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 95665565057048) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9076798002144061472918) (lf 107758515421220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615731) (lf 97859890708516) (lf 8389615731) (lf 8389615731))) (node (node (lf 3154239495) (lf 105564660326464) (lf 3154239495) (lf 3154239495)) (node (lf 35737953558553) (lf 819750801236213806) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 990899676537126980) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 1062957271447273520) (lf 8657969249) (lf 8657969249))) (node (node (lf 10330428900450345582600) (lf 1135009371618508858) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1663171) (lf 954858786567913518) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 909801896485879816) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 972892981521170502) (lf 3359031) (lf 3359031))) (node (node (lf 4362346513) (lf 79172890460176) (lf 4362346513) (lf 4362346513)) (node (lf 16175079569) (lf 1080987063925211232) (lf 16175079569) (lf 16175079569)) (node (lf 62129856946225) (lf 7231790286609372577804) (lf 62129856946225) (lf 62129856946225)) (lf 3228003))) (node (node (node (lf 13355835527) (lf 13087637528) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260774) (lf 1080980466318344216) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003542139083) (lf 134153237332004) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 1044936275599491108) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10035244966473436872716) (lf 11544060024) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16845856939) (lf 100067101835318) (lf 16845856939) (lf 16845856939)) (node (lf 876647) (lf 990902975072010314) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 120960775323696) (lf 3293443) (lf 3293443))) (node (node (lf 85837127537679366701088780) (lf 1135012670153392192) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1035945575395639430) (lf 8265006138411358617658) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 828737101985349640) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 9003056054142271029322) (lf 3178821) (lf 3178821))) (node (node (lf 1400995) (lf 1080958478233501712) (lf 1400995) (lf 1400995)) (node (lf 8043744303020015894674) (lf 990866691188293640) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679251) (lf 8560172032700990390284) (lf 7852679251) (lf 7852679251)) (lf 3277173))) (node (node (node (lf 1138699) (lf 138551552344088) (lf 1138699) (lf 1138699)) (node (lf 11289920813158002606098) (lf 981879287236476956) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555767837) (lf 1044940128051331110) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056887) (lf 1044926379994775590) (lf 1056887) (lf 1056887))) (node (node (lf 14161207443) (lf 1080959579020197934) (lf 14161207443) (lf 14161207443)) (node (lf 12953428125) (lf 113261241368654) (lf 12953428125) (lf 12953428125)) (node (lf 1990819) (lf 1044956066809110620) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 8117450199120411656248) (lf 3277077) (lf 3277077))) (node (node (lf 270351) (lf 116561319755860) (lf 270351) (lf 270351)) (node (lf 1663173) (lf 8855392024062220468288) (lf 1663173) (lf 1663173)) (node (lf 1639378441600868458) (lf 7748461248061741924360) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3293515)) (node (node (lf 3825524773) (lf 8265006115321614434320) (lf 3825524773) (lf 3825524773)) (node (lf 119311307530437) (lf 891789698409218060) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727597867109) (lf 945837291111579668) (lf 68727597867109) (lf 68727597867109)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p26772 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc4c0a28fa902c602cc04b80eea03b04e480dc7b30e0f1fa4383426183e607e429e8260a0330e24738472b8fd21caa3cdc7b90f351d063f487409bef16cc2ed4df39be637da80bc0cf019600aa793c4f3003e07da744c4b30d861322710c6c308fe04348038f0d202537d66fa83f307de384a6face2107f63c9a6f9cdf31bea0fec7444df387e60fbc6f95015863e031c7cd5013836a402e0a281608f2b1aec25b900b078a1e743cf88030fee1ebc3ca84c902fa10a2808c6bb08fe401c807c1b7201b1eec0b087158eba1c527fec1c31ff9402e0a48649078a115a266c4b309990d36023834c9edb14e42ac4e259e5e38941fb8f6c8b5b16bc2d68502a0131ecc3f3c7e90fcd401e25981b708fe1322802c2cf058a0b2c5204f69859e0b2c4354e8d8a721552715ce2b1e6e0fc47b44b518d2a1a7433e4a4396a2290a745c341067610826fbcdf71d1a0fc47455003985e33b41f88cc8a0033b0470483f11db93ffe4ad82c910f53ff625986c3099237641934ffb89e6007c0fc4ff98ac6020c271822d0f8a1cce3a7873296a30b241618b509487290c15e8a4e9fef03f41f14ff5802e007c0394ff39fd63fba7f8c4bf097611227f7c05903f13fb625e84bf07b93fae2a0853d0d5909fe0ed827e87c30d0407e83e09fd30d041f04fe7808a01e2096c2b7025a01e27f2c33d0a6e0d727f1c1dd0a7207d212bc0b704ad3f862ba80950479098e18f82629fbf097c7eec5b70b6a140a7a3cf471e5e0d9478c4f4786ce0d8c7a3432f8d9e0cba7edc72f0dcd1dfe3598664845f0cdc2b3877f045d3f6601d8fd6845f0764043822e9faf14441a347658f5a1d92380c7ad0e01078e199815b1f5e078c3b387038e9e1c0a6dacda91b6a0fbc6c84fd589de13c432c4efd8a863bf212ac5a3062e09bc05b82549fa71adc19244cb89661afc2654fcd8a1e00cc7e24fc38a26158c0ec80831f7208b47c6c72f0e413df639b86fa9e27021c11647378fe21cda372c26904e62792371c4b30f261e5c37286e30f5e1e14265817f07410a8e18a82a28eef0c443bb4f11897e04ac015814b03591cd640187349e1b1ec4785c7f70e1d3c262e58f8d0f0507de0ee81f69dfb07747be4ef386320cba74cc14708b138362d182690b9537663ac87b78f721eda3bbc1c306511b86324814905ad1b7625d84a109ad1b5606381cb01dd10de2718fcd0b01078e1fd80f10221023628286dd1e1e147c72d8efd03aa01040f186dd1e1e147478987270dc21d947068ef30bc21c8436a87770e6e147c77e851b1e2210dc6ec83331cb601040ea850509da13ac27484e7068e3f0c04683e707de3c347858f0907c6158422883770016021c1408e9905aa090411e4e0d8dba3c3c28f8efd0a3a0ccc7898faf051a3832326c64d0d593f463e487229f831e4c40187049e1b0fec1fa83ef1c1a3c3478580fd09d613a41f383ef1f813f3e27584e506b93f363e387f10f793f2e2e0857c9f93197c1fc860a9f7307547dc4fc78ac215f27e1c3331f5e0d1c70683ef01fa3c2a7dec5630af93eee1b08efc9f671d843e4c7e30f911b7672d82151d591b6636e87df0c1510de72d80391e26075428281e30666141427584e90e421c9c36a86e10eee1d941a38faf07ce0fd41f78e0d1e1a3c2c07e83e308a2116c78480850ac20dda0a9c63102620ad2046c1531e123ef43b086d90dd202346ec843700fe3eec04e4153886e14140a987650dc21c9c7e34437807600d421b415386661414272807f004a00640a98f130a4214747888f0f0ac20d84782835d07360dd43bb86d50f8e153c2be4153866614141a383e709d200940108faf07ea0fbc7068f0d1e160f8c0a98f0506c63f0c21bcd811f6637620a9c02509d200841f1815307c2139400c8011195232ac1ae8437019a06b40ba81189f8f396c7e2c1d503c53f0e228833300fe0d841b18f0f1b023edc28d80d51e22158404e8fa506ed3ef6199850509d20094010808d1bb200ec1a383e71f7a3c141b08f0f0a3a3c4c1fa83ef1e1a3f06785845b07c53ef6272802500323ef27dfc7770fe21d7a7dec3a306b93eee06a8019002201bc03b8d809f7300e40f14fb78032004403a4fb58eee1fc43904fb3803200447d8c0e900e93ebe28a803f07f60d1a7d6c51703c53eae318813108793ea60db818f09921c5c40187ae8de303843fa87f70de13e9e08887250dff1f3c37f4fa58eee1fc43734fa3824618847d0c13d1f3f18e47cec7090f721fb27cdc5b304c501f618a81210c460a9431c873f10061f9203dc07d001e01ea2c1c539055201840fc457f8b06136c2bf40f98ac2160207bc0f901ee06b27ccc51f0a4639ca7cbc7370fe21f727cac31f04c13e4e5158a231f2313042dc83aa9f1f1a442e588011f1b200c3e847918fe21dda3b4c6d50ed11cbe3f8872e8ed71b743c847398dba1ce236bc6d70ed53e2e1d6844e8eff0dd43bf87309f1316047c3c7770fe21f1a7c2c6b30b95097618f825c8eff1b843bf4f8388263e0619d834c8deb1ed4097c7d70de904ae095812f005504a6096812900553dfe05b826b01c13df603281f89b7b1d1c40187f2864f0c441934d9d86c20d9c6ce48339066256441e826f11e120ce419890104d62132419c26d04ee20ca685cf7d1a1600bc0198dbc9a173df468d80391a153df60188037007a34327bdc1c30649) (q (ReplayFast.packedGroup 6 0x5460a881aca1bf41dc0b150dd8e261d2a83cc1450c8a41e40b150db8e0e1c5a86cd0770cc9435e02480b0a1ab08cc7ca50d386261d1c36f82d7023609e415a50d18a8601941af503981a640e2867c6ed0ecd43362dc83c0a197409c81050c98e0e1d5419450c78a7e0d7a85ec1b7021a42f480350c588323e02861c7970f653c4619381630e731c4c3ac46db81463c4208fc11f023a09fc39c86daa183048409e471b825e1c6a818c54f00de40c285fc4cd217b406c09f50bb8b021bb43e650b98c521ab285bc5ab073d17b62f686aca16b1c842f087bca1671d643db84cca16305140b150af8d6e0c9a856c7b321571dcc1b450a98366420c7bd50a78d6a4082852c7b50faa04bc3d7873504ea02dc2d18e0d04ae083c07050a3828a191416c50a18ada08e284fc5251f01427635b83270cce426e3ef8752a1331dd43da509780da038284ac107026d424e82285c8a1230704036908f899a406c09e50298d7e40a4265507b8d8241ea846c25d04c616d411e40e380da038c37a84cca0870c94821813ca117030c1d050898cae11b2843c10d027142161a88627024e10aa841c645028a0c4c24086b5036e12cc3d787b10e8e3c2c3ef82d905ae05840b186670cca203404185630bc203c42be87c70e5e1cdc3de822d04fe18942d487c0a10309ac05b907f864e41f682d80de8463031c1188f94a0f7417c82485c8a0f3199c83bc7150ffd41d610080daa0e7052422c507184520922837c05903ed41b629c81f6a0d7053c23550698b420e7a833c06f01c141960a3847b20c7190c22c50618a263fec7e88580a0ab41541cf468182aa195c23545cd821a05822e3c5cd0d02171a82fc1b520bb1b04193505b8dee1d6282cc0c71f29415e3618326a0ab0db41cc50538b2e184c33e50518a3a1562827c7d50b954136325846aa09716841a883a0a0931d6c3ed5047859209c419150458fb21332821c7090eb141061a88368878b051c32183c508ad40fe2d085caa07b40843ecc7b70fb13f267e480e0a07716cc7ca50398b723e5281bc51f206b14dc2ac50338aee0922396c72d0fb540c60708fc90b9540be3b58762a05b190c22b502ba04240a633390278fbe1ec2812c6f501c1408e1078e4e865f0c641975005815205ea38ec7650e393ffe399871e9ff31f043d74ff38dbe1eba7efc1c71de53f5e02a80570359155628d85549fa7063c3e24fc98df21f6a7d6c6430f713ea605c80e09eff390c28a8e529ef71ad47b4c48120413c4e1f78dfa9d3316cc12f4a4385b21d363a687ba901b199428786668e1f06dc387480b83b23fe2404c4b31f5109860ee82608f2b18843ca412d863a04b2403c31f1fbd200e0ee8ff289931aec26447f78a1e3f2203ec2c700f908be043822e8feb3da47ff4257862e095a3f8d00514851b9613a86e48fd30c447e947e386663f5a0f1c03f03c51f5e2b38f128f7312d474c47ad807a3eb23d0c5171f890ca61888328845b07641164379866e0de23aec1bf1efd0a9618a82a484a70c5c1294375866e0dd2140c1db05010f361888f7a864b0c44192432386220c8a1a3c333068d0ce619c83cc86af0cd41ab43c986720f221e8c33907a10f2e19c83ca88b312d422c439f89720e7a38cc75d0e311d6e3ae875a8e9b1d743a647458eba1d12396c75d0e591c2e3ae870a8df31d7437c418f8f72063a389c7b90e251e263dc87888e9f1ee43d046f78f721bda384c7b90e111ca63a787288ddb1d3c376473d8e9e1cf2006c7ad00191bae3d686ea8fab1f5c3ea47878fae1e1a3bac7d70ee91e5e3f487968ee71fa43b947df8fee1fd23cfc7f70f3d1d263fb87488f83200c3e046df90061b7a3cec8030f391e4e40187928f07200c3c1474790061d1a39fc8030e7d1f3e3e787de8f531f3c3d447a78fc61e9a3bdc7e30ef51ba63f186e88f7b1fc43de46d38fe21b4a3c6c7f10f191a464048690900b20343484801900a1a423e2c80b0d211f0e40386908f83200434844e38f82138a3dfc7bf09c51ef63de84e28e3f1f14271471d8f86138a0c7c71d031d1c6e38d818e8e331c7c0c747178e32063a36fc717031d003636f800c8db71b6c00646d38da6003216bc31305ad0b6618982d888af12d422b4429896e10a2215c4b708550e8625c83a086e70cdc1b94377866e0dda1b8c33706e10f3e19c83cea04312cc26444c589661312263c4b3098d3a260e18e88869b0cec1a6432f839e0cba7f7c1dd1fdd3fde1a08ff68997070426547778d861dda7d7c3331f5d3fee2898fb88dbb072436e4fcf80b63f3a370c3130dc13e6e18f8f9a9f07147c7c1425f863e097a1d5c4c1075508de0ef82368477077c11d423983be08e2232c4bd08c90df619f837c85670c7415942b7863a0ada15cc31d05710f761a083dc85c70c6c17141f983ba07e20fac1dd03e907ee0ee81fa847b077c11e43e586820f921efc34107bd07ce0ee81f286bf0cf41af4441897e110221fc4bf087d10f625f843c85630c7415842b5863a0ad2144c1e1051108fe0ef823e86bb0cf41ae4359867a0d621adc33d06b50f8e1a083e2887312fc21c443b897e10ea26bc4bb09ad11b625e846c88d312f42344467897a119a235c4bd08d53fb61a08fec9fc3077c7f045018a023fea7d5c4bf1f55054e18e81528b0707742c1501f8fee1fd4332470f896613243d887f70e1e) (ReplayFast.packedGroup 6 0x4546618803d0a8e182408786b100f9453e18d831d229b040c2f982888bbb0c6c18e85dd0bbe0a240818c72a29730c4609829318d208446325149899e113a8a3c09720e144ee632913b18d13e0e0268f82a26f158c89b8c628dd31ba404e5145871a31aa8a1caf515aa0b1c51451418716320289fcaf5057e2b7a89ec31b063e428289dc21d179d3f2e2838fcaa273020c04f513786360c7c2af8561047e025463846e98dd21c8a862c04d218944d621683e0a25b10b488dc53706bd443e29284110699431629290c4a21b01347c051098a4a0d32877c21318c9435618e831f216f01640f9507f862619143e0505b8d8206fc13b907e8be3077c0ee825e8bdb17c42f650278c8a199a7ddc02b202e43525dbc5a304de172a5b9c0c3216d2d6634a86a30bb529960e080b921de13323cdc1550cae11a2387c6b5204d1b8e0de806d217d157682d832885af051432282d68a0318bc15c445d8d6a11cc81044298392135a1ecc1c10999049e3138127054902960e58319018e0bf422e80a51f2a097488786970d521a7c2d981dd1de60bec17282f905760b4414a839304c2140400c801b00c2156c0d6838d07220e140ab852708ca3f741e183db07b2157421486e30d761c3c5378a6514be18043cd470f8d7607945a58adc8dc729b455e8bc316b22dcc24086b502421c3a214c55d0396031c0528f950d2e3bcc17c825d06320b44130801908ba0bec172801b0d5201840d681570d3e0e141c884650a02077417e85b30726156c14a838d0a4e3f741ed8efd04961afc37182fd0396031c0528f950b6609740f2869705f60be477982d11dfa117418c82610032156c1c68391070a1a7c172801b0d5201840d6815708ca0f0c28081dd07260a542938fdd07b6157421486bf0282025c0de911b099a1ec47858a85100312040b144298d7e031c1258801037a2d2c26687b30f2e2b6409186210851200635f86e28abb072c06380a51f2a1a5c77982f904ba0c6416882610032117417d83bb05ca006c3548061035a055c34f83850722119428081dd05fa16cc1c9855b052a0e342938fdd07b60aec58e880117822adc5348bb70d6206c403885511f45029622e80ab0396031c22e91090aba0eec0528b1b011644b412d81df05ca443411e84f910020b4487d8ef30d2a44ba400c6b903ca3eea3a4c74910013b2676483631d793e4e7768db7042639ca2aec2f905ca0bec2ae822905fa3e4a895c2171c9d2f9e5f391328abb1174055855c8e9b3c2c3d890208abb1174054874d225606f422e8229012e0b942ae5131824201c4847455d95d22a1424090a3028a15725f3cbe7043e08447394be79ca20864776474da256072c063845d011644b412d81df22121d34779869505ca0be411e84ef09ce13e47468be721f644c2899d133226a397c1098eb0a26b088410d8e40a267357c6c282151a712f9e35a81bd03ca3fbc26687b30e8244a456e82cf0a9a01c46c2474da21244cc89586b5037a031c22e808b225a096c0f2822906320aec1688b4b05ca02ac11e832d09de139c2b9874d1fde3a3426687b30fce153431c861b0d5a01c45f3510988ba022c17c9108969706f43a24a8f8f661ed43f387d5226a18e23a6c6b5151e2d2c24090a30e9a408289ac68b0b8544ce054845ca25744cc8954745899a44a43a287baa267117404582fd0d7e1aec17c9109178544ae0e580c708ba022c896825b03ca077c89582d121f63bcc34a82e505f208f427c9131814a44be094802b050a0ad2896c2e505f24232895c45d05fa02ac88dcb25037a13343d9874122522b82842c2c722353e4e5138a151472290e0a281b71ef6191452146e39f2628bc50a8a25146a28e42d08351210a12043715129858e048431182a4a22b154403e4fbb94662c6c56d854b00f9117636a9115018e1a5c13181cb221e11747dd479b8c4244743f687b70f3613340be842888bb0c640e5869905f60b9417c91291fc203fc02c911700f2004411e84ef09ee15b40fc8399092611747f48131035944a607f805900f2004411e815709de13dc0d681f902620f927ddc3b10daa445406381cb1f75449e8938b1908ea2a1a893c473090229fa892c54d207d3eee366855b0d2e098c02c86cf0d2a443c88b807900220cb417282f9047a13bc0fc835d224611347828fbb1cde087c7254fbb842208647704f059e1e3eec782512382621102890c6432055447e0de813ca23b188431a511b8242444207fc10101fe06b288cc54f06d1445e0238078a22b072c06386d5221e3bcc17282f905a2445413180591fde13bc11e801100f14456063825b211a444e008801900f1444635d908f837a423a887cf9504ba1a5c2db8ef305a23fba886c2f91639442636682e5047a13bc273856d22113b2e6b683631d95442e23d8376a21315646fb5107863605340d650c180da4302882c2d922071d243a95101811643762b6823aa0af070c82b455da1ba058a2adc55b09ca157287fc0b903663dec87ec6f501bd43ee06781ed04c51c6e38d80dea1f3010c058443d87a610f27f9c4b302463fcc26650e38b72438a87bc06d027943d62b9823ca1e7190c33350f1808a01d2877c39f21db1e1c3da50eb88fa06f481350e9826210fa813d021204e1992873c745100940ae35a902aa1cb0d0419f8466a1c7034c13150e1831203823c5c7190f15))) (q (q (ReplayFast.packedGroup 6 0xf92557c4bb097a2abc5d584751761458625e84c1012b02542ba837c8183006405840bd817a0304369515f8fce18e28aed09b0cc5296e25d84bd14b5456e14a867c94b7296c52e8475143545663ec9020a2af16442ed5155a09e0ca28a9c6bf09961f663ec85caa09f413c3ab515180b201e28a7c0fd07c9452e25f84bd228145162f48feca28303f41ef513b80b60d6a253c6c7094e10a289bc62102461af416683290eaa1c1c3cb87e7027a3ec62158fa786ca18e2553c473154d3e262b0857d8a2215f27bec4b308fa180426490090c693c46203834c8c9b1b143264c8d81e217840878f7d0501321607f84011fd1320627083ce98f33e9c7fd4c758e523fea635c64b08c931a6178823c98cb08ec27781f698c708847294c5f84920bb411f4c5b810a0272236c14f08d90dd6042856106e9315e318912298a302142b08f8906e9311e01c80331a25310e81783469877010428c8346986b1af4192873d0c69303e1f38b5697df42bc36f875097c706d47884bcf8a3201047e24bc596ba1f125a9c04116a51cf63ad87ee8c0b010c302471f85021cf438f4b4d8d7a0ca237fc1110dfe1d8c1a3473b81fa04622c0c5630b011c065a6873a8afb0d1c7d9857c8d37146c6344419800607f4646439781d201ea05dc08508a60dda002cfd10af9000e00280030176085410d90d517a5001605d90d518f2000c6328be2800731e462b83970006158c2b08c6a800702ec380831d063e01640fd84f10d362f145f78037181e318c61d803b187a13941cb8c3700d22f3c283800500063f2c3e387bd0bc20d3420c8c5e8e032f1434d8bcb005e2fba1cbcc7901761c0462b8c43186a0d841cb4c358d36316c5f7803b19090e5e61e839718b51a6e34d8bc5990231d234dcfb118f21aac34d831f0632315c5f78c5b0a0e2f1461a85630492176c61b85c1159a2bcc2be826b17e743bc3e54bc598f2315c5f98c81187a31e462b80bb0e02310c5e28c470ac20e2462880850a0e15f43e586eb013a027c06a815b06ca303c5e5910b80b243c2877c6eb17b13ec66408c85871630f2640cc7901761c0462b8361188531fe04e826f045931e605d831d063e3f8a63ac38d187931ce2f48fe898e314742088f8098df197c05f4c6b986a2f146234c698baa154a633c2c7059a2b52632c2131935318e18d831d01f60a22618cf9d0271304e13b826f16552fce2e08c3697b3020c04e4bcf8e020c7418f85290a5607ec02c8bd8978b0c6c18f8b658aea025411f4b5d8972030c0c74701863a0c7c07cc54300ca07ea05fc5131f8a3f4407c40bb817e31ac05d8c7918621c045f9803916ba1c8439387230f221bac3e4838b06fe32046388513226e03e4042910b013d2d76618870117e602fc6358ffb22811c068a280bf817631e405f8c1316ba0fd43804b5d98622d5e020851916a70d1c3b387291f8902ee23780bf017630c41c4838f07220e046358c8117e631c428c8041226e3fec04287210e4e1c8c3c886eb0f920ddc04f809d0b0215f40a381b504ee42bc39cc73902c11c0614c8c84817f02fc3808c8507f20fec8a98c788e0302fc1f3870118f20fdc6358525069a2d4a4a3c05b06bd1c0663a89470e421e4405f83e706360c7c1c48c6b07e231cc2f4867922ae31fc1b08c6f085a0f747f4845108b6008400d8c7106be13bc11f8c63010e159c1bb4609810a027a2eec3e722910c3e2678446817f453c618803d01760c7405f8c79128e1c8439387250e6e1c043e78111021e0c3c2ee8c850c120a548ad8c69057e0b345ab4609a29e02fc63c89470e421cdc39287cf186200f439387010222043c18785dd190a02ec14a828f18d2319c15f827e8bbb02ec0da85dd0c16182435b82cd064a31a43aa828b0e82319c894827e861f30c405f830f18f1251e618803d061e3f1205fcc3103aa251c64287ad128e32142ee8c310a2e453c01e87270e4a1c043e781110fee182c05f8c80928f251c5a9cbcf21de30c24a3cc31007a251c635851916a61c9c7e24b539862146401e8b4d8eca0d1a4a3c525069a104463a40bf8cb602fa302c05b1f6102ee05d8c7f1862085463243958e4a1f3c30240bf82b20c6c18c815b17e6091c18640bb817e02ea187c51918d6144c1ca8c80817f30c42898c810a320e2c63540bb9862452c01e8fc50e4e45446429155017644ec618803d1f8a1c8c3e48677190244dc2c040bb8e02453c618803d03aa2f1418d830f063a0c7c18c810f022206c405f8b5d16562d344a3814502422e0405d9128817f1c04618803d229e044408781b103aa2f1418d830f063a0c7c18c8617172625845b28b53166644a40a2812101771d0c0c780bf017600328aad151190a196c89d915522b2456e1478c670bc631d42008c72a2b30c6c18e831916ba2d3413e828f18cd44ee8a8913b1909455e1f3851d07e231cc2f48618a277452c14a83e70a3a18642f48c7307e231ac1a6913aa2ab45446428c31229600f47e287270eca1c043908737229e0c64087811122aa0a541478c6918ce09fc63a82c7081a2e028aad14b186200f463c815b17e60d1c8a251519862452c01e8fc50e4a1f3c3938701229e0c7418c85dd22aa31e41fc87f70c1604448a88c8102b62b541238bf2a2ab30c48a5803d1f8a1c9c3b28faf22a70e2463545dd8bc21774633514f81e603c4639914f18cd) (ReplayFast.packedGroup 6 0x1f0c17282fd13a219148f5413b827e05f409d525d8306058292dc2fb23054676221919c82cb12048808f0d02c949661fd8b56a3db34cc4ef82671599460e8f6918313bd495e1ae80cf04b94956227844d07fa1102929c21f040a38d2928c6bd2085493e1678a4ca49b01840fc4d31843a0814698524b8aa23612924c3bb0899410e0dd9042a48f015c22052458d7645a2921c4970cf949060aa82e2a47f01940fb523d9a6208246a243a780c20e9a90ecd41040e38ca8fcc73d06493e7e3118f9f2181368e065921c9b3b36bc6ce8d8e9b2f368c6dc83611b2d10d6031843506bd38b60368db49b87385c8d38e2c84ff071405491f8849b09fc1268dc2a4670b9417e8ae7164638f624090832041370e59092111642156c2a88e5e849b156c13f8dc300f62c8491984e709ca15440528acd20de38d41268e3d222608ea91dc2e505fa0bec1688ae716462a0c56e8313028a191435892398c4604847e952379cde0824719523395e609c44ef8af3057642ae1dd90999636482451a4fb380b2015c15c4e638d7639760de84cc8183003c0604dc38ab609fc5908a3500e215446a24d3f9cae48cc69c4d3384d209d44e64c7f84d2288a5f3cfb30fc50e9e15481f8874b0e9c032835c84ff1a5c13f909905ca0bf4197920707491cce14782b4874b47ac03d8be7215614746e185790a3e1474273821d1a9234ec32f83c11a860e6c2dc83a5072208e469f8d0d1a6602141ba803b0f021ccc3768c7e9b87398c69c865f1cba0e446e180d9239f01c44d950ab9cc208746a34be7a39e2f9c2e0821d1a891e168558784a46b350473383631cd51dc61a8904108561e4c3b8522ba4562bd2919c3631cb148c61608a24a45f113c1ff8c56a45709b456751cf9cc2170472f509984fe489c90282cf1cc217042ad8e5e9f3309cc575835115dd371684c84cc84ff0a54145827f05ca0b446e28e5584d209d45118e37814a26ca6e2c55b09ce141434f86a90d2e149c91588031c6e170473a8e551c6a473c88b85e11cda006403d8269066a14c411e80e91c7a202c6e24e379f32082471b522b8a4e48ac2e080711a8948ae7cc82211a8d479e57a8ad520331ae48f3427f8ab609fa739c0311a7509fe14a922b1ce609fc2934ded8ee60daa13fc28b1caa0a4c6f682951cea03c42f082d3053a09fc39b87dd0fee4062916c2dd047948ae2a59204a41306ec904522984ea26ca913c273145148961398ad4a44712748ce5221838645a290fc1b722d14876045825ca4374074266521986a210aa90bc27513c1485613982691585484e0e19208a4230b3c51a51f9a3f2483e0d180eea41b0d941b38f1ea4173a246ec83cca4131b0c85983cca40f072c779520584e62bd2901c6491ff1480601080b0a3ff12a433e51fda3fa09bc13689d2a3fb2b0c13b89cca2d345a426651fb84ea270a8fcc4e709ca1aac8ec80ef0192031c2dd51f7881a113a8fac3e7089d47ce3db84c4a3e3188c31c471d8e3a3eba8f7c05b1fc947b613a827313a547ae13a89e2a3d30b3c51451e78c4647962e186390fce1f4a8f1c0c704b947863da87d50b85477e1358acca3bb096c2dd51db94e609b453b51d98322067407751d78246423a8eac05b06b90a062f080f10501474e1d885baa3a30e9c8d651cf874e3f3a8e6c1c501dd472e078918ca30709c45794c79807231e2642d18319093eee2f88fbaa17f06f485f4ff3837a3fca071c1b901c53df63588f7ca24311cc8904801836e2002875c6b521d543060dc90c0a10306fc8404803a1aa200a8e4c267105521ce0db8872a1fb070487e519788ea465a326c31b0c99471e01d834696bb0c5c5ae50538952414a1e2c4790789411e0dc9046899312cc26451c58d9a3bca891c63122453c462928f10988f01046235135880644d2857c1b5215d44060db8f7a9fb30ccc7ec47d783b21f5a3d6c1d50f590f3636183cc848b091488051c384ca22fa5a9c51907ee2d4a8e0d1330422087c6a251bf8106158c11650e98c6243a28dec51d1ed946ee29985350d5946e624090288547188c1514089811602247ca51b7a04243b41d051b580e20b0c88f51b389e613ac2a951b180c60d6a8d7c4ab09320f8a8d6c53b06b946ae02f81aca3530874895c223225503160e280c50359469e1fa83fb1c514696001820103fa2f4a064c4c1019206b28d1c1bb0271448e8918131080210fa439c475204121c643888730a0546863d3878ea1fb09bc05b90fd0995467e05c85a1074146760e786cf09ad466e045823ca3331a5c34f867c82a312f40a85197828e464a8cac1b702c1464e0db8162a32302e405e86e70139463e35d911ca31b178413f518b8f1a0ce286bc1770116090486b4c8184ea038205dc453190202ea8c4c1d50f5a3e343eb5187888a32f28c2c3ed19c9460e2009144a30310447f84415882a3fc28bfc059222d45f61b08cbca2f7433c04f4baf82b2196c2584ba98ada08f2556cba9175e11d455643df897e12f41ff83dea2f31c1409e478b8f160e7a8a7c4bf097a453a8bbc05b1fcd45d61f48ff1197945ce2b6859ca2e314948864fb98a1a3ee28b7d139219e1f8a67ad16519e945b631987e70f8545ae0de86bb204245a68048638a2cf0b3c7d15165897612fc2264fed9f7e1f8a1efc3df1fda004c2748f80a2c712fc260913a97571b643b143e589ee)) (q (ReplayFast.packedGroup 6 0x46221cc341067a10e2633cc67227d49de0f083410be6140a93ac85b10be140a931c8df11c2140a91bc8d311aa140a866c28705693e663c4904a827f16cc09f91831f32433290bc48d08c943362d98af30b6628d41dd85b324bd3e662d9813f23060eec09f92270b7209cc2a7807115e206f48d787b30ee61f9c1b4836b069e3e6457a813f0b66460c33f8143059e18dc8429263244a0fec8668aeca2bf188409181bd099a423c3d9822122bd40760de926523be1eca803c1bd021a407480350e79e1e085472d4e6d8c92052422b4e699cda0d8c734413f814a04fa866cc5706820f547ee413f8b66050c2db85570b72167c866832f242e01c48e0855100f62f948e09217027e277c57e81b921cd04fe5f28275027e07f46a250cd8b664332914c2131cdd19fe0ef81dd23c518ee91b821503fa3a3a31bc63b0cfe18da90bd2291469470690b8b209e7b470410e91329e2b366479e83671e2949ce32286010cc9487e35d921e82cb05942635271811e08ea8dac19b0881432e09091b4a0ef199483b8160a04f432c813506b889a41ac227526f82420b4456f526d8476023c077526b8242499a6a8c21503fa3542934c12324cf1ad4847417f87fe1102093c1e70c8a049a0a1c17f077a050a875c55106d541ae1e98c569c6b088410382131c691a160de8f7d0c021a148754ac3a0aa2b0a24dc49b20d530c66188634a4cb1aec2664ac9a03a131a0bfc1430b6605fc562cac513a609944e64ac584e2099c5614a658506054a21fc131057105fe0a185b324760bec03d85b10b3e0bf492d8e5504fe0b3c0bf89d5139a030c038843f03623f044ec86b1090242f48db89d7210a0d3c93289ce82ff0b3c0a185b30b1e0bf413f82fb1caa16c4133806b158a05fc21fc3b924c105fe2cf817f159202e435881b10d46120437a8a65236e025c1b6834f211e42f408d8ac7087e11041a483fd073149961688c5721d20ff46c152638d7642fa930c9dd04ce2b2a92dc9b304ce288a91dc9e104ce2b3a72ac9c304ce29ca13fc9e304ce2b420a1c27f028628d213fc1431caa09fa6d1cda32119477e09087070fce04f411091f0a01f01ac8424799a01e40820b2cf0d2325050e13f8799065e05940a1859f23da16e44ef8b2115fa06e425c90e7817248ea313c2890535050e13f81430d2e167c0b290e70f32073c313925aa033152c80c4627865e0aec2bb80710c4e485a873c27f0f320b44197479982ca43348f6416582ca09fa313c54b0d72170c8ef87d30c46188438387730fce04ec1b5863b07f62b5c2218ad8824f0c5431390e7024d09fe3cc827f14691e668c1827f0f320eec92fc2c924122c6a3ccc27f15e506460c8846882ff0d4484c8fc10f3205fc3c383a081930714064525b871e135a7e0c12321323f0409e51e787762c6a855c481241509fe1398acd0b7209fc0a1857715d613948ea80690b3e4814913854f0d72170c3e987e70f2e1dcc38382cf2132479c31d813b06d62bbc1fd90e915da110c57881bd2155485616091f0a3cb0484163905323e1477e35c91e484ff460c1dd827ea133048c8ef427f84fe485459082cb2131493673482131b25485613f8af2a3fb0484151427f84e6460c1dd9183028615dc2cf827f15e229dc2a781b721552d2e35d8b4aa3bf0d448e9c621085546be35f84cc9e8f152c8554d9d9e8e367203ec54b00f9465e8fe89df23be2bca566d21515e609945664e6586ce0d9473251078c460b1c31c50ab8d7e47842664db19b5e17046d85055859a48227d0c62302423e82829cf9d02793f0e35f908e9f6b113c1e9844c828713b40a14dbb95e209b456545318a620d5a696cdbb231234b27a8c13d1f3a18d27a4c131056d3ce623784c680fb1ae403e4f319b6e3ce41b18f508deb070426681d58dea03720a1c1d502ca050a3e1c73f0549184e3db8789098a1334237817f20a909360da87e882870934108814303aa184c8558af28f3f1e7c3a94613842608541088273242a16e457580c707762bc435f84e9244e1aac354859f0d4606f484784cd0312046c09187b30f5e2bbc3b987830c260da41b5839f14ee0d3c1a1836d038a11041cc80ff235d184e85e8b5706d505b607f83e282cb139c27280a523a5052e6d88f3106c63d220a1c4e503aa139c8e981d5014a07541dd824d042207540a18af316360994566816502960f3454187590c261edc744416595e6084459183cd0eb21edc05481648287084c10a821104e648545788143029605b20a1d2150b722bac35f80970a0a167c0a18af68c271a7c34b846f08fe19f43098b0682db29dc35f869f0d2e414c57690bd244d05968808a82828702a453b9101036e1ebc3d887b50f063c2c3ea85c30af205944009197007a06140a18fc5073e3ed41bb414b818e13ac27286ab0d52071405080a3029605b417b81ad249a42320a5c6ab0d5204a488381ad211a052c0f6802a83ab09343e1918303aa1a5c7e1832f1de62c6c0e38a8311b60b9417e8ae7164647ae84191009f871f0c4ef91ed0b722bf405c84b92306167c92d8a83036628d491d8b208dbb110c36e47c3a3da16e412591830d2e09d492d91fb0f860cbc77989dd035e0b9417e89d123d605143228481220240ac3d787b10e8e3c2c8518fc310011f0e13a89d5097207f42cf813f85a248a490b89cf0d720c5431191290e82) (ReplayFast.packedGroup 6 0x5b635586a902d9401e4669006a32b051c23a9194a4833b8476283611d7117d634f86a30be9406e3608328919b406c16688cc9e271b042e44dff9e2637fa859d0b30eed378e1b18de2a1271afc849523b83861b0c2668dd920ad171636085c52467412482e522b9caa06ec0da8a1c87af113c1eb844ca443190c0a3847b08ad401e803887a9bbb0d8c6ee520f892a19f2901c60108fa1c3a39ec73d0c6d47ee0a38ff2a23b165412450538246414c88e45cd890617327b4c6b11ed11dc6036854b0c42048c3b85011896e18847e94f798d7a40427bacf75099e3de28efc26f1675304e6098b7f04d62cf28edc9f9141209b44f34a9588e62a528afc1c3099907560ea90208c4f1aec31091688207040c1f1453185da189a029c0530a6143b60e09244a1a71af49105091909609b441d50838d7601b484881890de9173e2e78c30941b2834876827721a528368418a0ca1db2e241358b42a1a709bc596508393d209b44ff507781fa106a813c38b1b39406e46682c110c540463588b8ca00f256c15f891e9b8b120481343699b8a0da27d8c4f509f616ea7bec6bd06493d1605581269e6f1aec35e8b889cab070c0db81bd142d36b67968dad06c63d1271ec56f047d029e0e280a701dd36ee29d8358970f064c9074b1189ca2c4254eca9d08ea2e1a6a7ca4b03622a5a699c1df049130c628d85329623139c2dd464189e61902584cbbf24262e3a570cf371eee0d847a74ad98a9636cc56bcf4d06c63cd2569c05f06b92b262b7823a958702440d641af858e06ba4a7c1df03c2253c920892285d30b3417449d5859a07a24e6c47f159121ce38290c0900312cc90188728e9b12043a6880091b715bc11c48d78896133c62b85e9233106be35881b1021a18040d745f58c1e17d246ac10d2021233643582c7121d22ee41a82c7104922d68fd8a82916316d42db86a3068249dc7ee81dd057121761a884cd21da422a42cc2131a9d20460da87e90e7a386a38bc4f109ee16ea174c1230c4206ec35e87e920861d543cb87e71f6104fe0d8813f06490ad61dd89de83d304340dd84830fd204fe3aa87590e0e1c4c92e4127824e0ee409f41af8242188c618413f824e04fc1dd91ec824f07a40d78127077a28d2093c1af03d2049c1de8b20824f06bc0f48127077a2c6a151c341067a315c4664127824e06bc0f483bd02874154579412785fa0a8c51b8a330d7612cc0a1885f03d228d442d85ad027e288c34b81af240e0aec2cf8a39056a289431182e905ca0a2c3088a27024e28ba174ca3714661aec2598a2d1efa386c0db87e505d22852151c2a30e2e1d1617e8b248e2f0a8c15a8adf02422c74259814311c207a459088df0b5a04fc5678697035e481c15d859f0d6a1c5c58482e505161844574812716211c5e35a900705f62a12151c1af03d204fc0a182a316360ad417e8adb0b622bec25c88d511a616b45658697240e0aec2cf8b1f0d621c5c172828b0c222b940938b0c8e2f1ac456d86230b3e2c1470d87e520fe0b9457242a383d206bc34b9207056a1c5c35d82bb05fa0a2c151901d0d76050c3a2915f0c222b623a2c8b7116616b2151c6bb203a0a8a38bc6bb037a0aec56e82fd05f62c8c541848123be1ecc81042b58d2e49ec0d7427fa0aa274a0d7c13f158a04fc91d813f24c207a434b86bb0e2e3bcc0d781c704fe216442e8a1505ca0bf45138e3d147109fe38b86971de6071c0d786bb096607a409f86a304fe277c4e689c30b620c5c17282fd13aa27444f180c3028a1914240902110121ebc09090d3139d09fe38b86971de6071c0c981af03d2050c13f82c7056a29d445888b505ca0bf456988db15c10ad635d87450d464a5415a88d705ca0a1c2d683311022220c45d88dba106499246bc6a3252a0ad417e828711ca16b213fc1e90d761a5c77981af038e1d140c9813f02861a8c72a8ac315ae09fc86685ac8e8b235c46d923315051c5e17d813f0e8a39540de82bb0d7612cc09f91ed0b620b44172827f139a273c4e889d51b760c5c090814501861c5a13fc13f1a660bf413f4dbba3be273a699c6bb037a120481087b304ce477c55f4ad784ce22ba561c26711551d1609f925a8d0b120c83b41e9827e07a463f464189f216ea31fc35d18ad0a8e56d8ad70d0a2b820f4c13f1a6648ac93e8c67203636ec09f81e9250a0a8c18491da854704fc35c8121200e49fc0f492850c2e06f494941e9837a12cc3118121062a1ae409f859f24ca486c3a287b30f5e075c3a087e720fe1f041518ac30c6a18fc32080f104da07a42ff88c10e3d406e55f826d15a934ce94182fb027e406c34b8d33240e0aec93e813f0d720bf4940928f251a06f424090210f66477c1348abea52f15a42ce52938d3e1a5c94991fea52b07740f082b2a527167c9495009a01218da949c5771e8d4a460d890210f661ec43838f0b24bb497409c528f84d229ca946c26915a14a2e3f98664a5131c243f692878a9618e2942caf704da2b426ddcdbb25070eec69945338a66154a940c269159549f6699813f0d2e49f293fcac704da2bb293ec5bd159a49ee1689206a03709a45674d33827e34ca70dc6b10c0218d209bd01b026d349e7098e1b06c6349a911c44324450ba62cf82e90606289c83f8a388c231a7c35183d50c2217d290ac54b242949e61a0833d119a315c45b513f8092)))) (q (q (ReplayFast.packedGroup 6 0x422e13b901aa093048c8e95045a08a383281fc1b921ed3f0e0388fc2a0271afc1ec4c138d16172a3bbc2cd0eed17d66b38ee106ce3ae2106cc1323b5080e10185f5043208347174fb18a7e1ab27bcd1bb0aa53dae1b18ec09b77434413185b91b753d7e2f8802b202e01641314e8783fa08447434f49837e343279bc33f06760e62797c1bf064d3c9e7af8f7708a63daa355c6b90d553c4e27885529db34a4c75c4ea989e22b4a701cf271d763bac1fd8e029d1f1394277859c84073ac41018e409cff3aec1b38d689cfb3b6475e83f11c0939ee139903e9c7f1a7c34985da9c671ae492e4da3893e4672588c1c321652c2608390129527096c8f14a618d7e1ad45c848d78a9e171a3cac4710f2915be2b78f128f171aec7bc471f8d723cda308c62b219917ce16391fc8b6b16ac845449b8c96126a2d7c6311e9114ae2a1923e810302048c8434d89721e2a159c1db0e3d047e090811e80870c1c021412d9d621844753408d80b6491a021c0430ba6156a021c0430be616d417e82b30d4616bc023807900b204b43f8852b011a0d322d7c2b3222616bc2f981270b6a196c06a8ee31d72374493e803b216a0bc446b8e968be70eec2f948d78ade08f238bd231235d17d673f81ff1c9d17ce2da85f2874b14f41d245b58bea010c1c585cf024e3ab42da853d074a49022fac3bb0b9e17d402182b305fa15a43518c310fe21fd42268f4902a60a1c29e85970a0518461b08ea88beb010c09382fd0ba23ac41dd85510a9e2c22101c2031cf116d62da8219041a38ca2dace6f03fe3a3a2d6c2c905962982102c205043e3a3a09bc1bd026d0cd6009801b00f1010e1de804282db007c03c4043860e0ec414a80430566011c17e807900b2015c8ee40438b6a2c4429985ad05fa2b3446d8fb10c820acc8f1828b15260a4c889816d23ba0b4c0948043066905b61dd85b50b5a456c14982bb0a560bf456683091a9e1c5c1598a9308de01a4351844701ce03b424b816d088237fc08d927b15d916d61598a93056616b417880c71b4619fc2da828b0526444c11e908d024e016403c855b002e49842fa8fdd066a1a7c15986970d52200c14582fd0b5a456c30883fd11ad368e02191511b453896113872b0ea916b62cd85ac9863005400e80788b5b0ec42d64b7d80b6445a2d6c2fd0b592dee7128b571e5d2a4e02d91ac8b5b1a8c2d68c3105a60acc093828b1f6601e48d68047248122c67258ee1040639f233dcb7d152611d45bd45ad8b5a0eec82445ad87160c1c159829305160bf433d8c310b5e22c45668e3f0776478c2d68b571d7a080c73d51e380b24a722d6c3e71bfe48ac2d648b18ad20bc418382b3222608f414582fd0776165c30891e288d3066c23446118b6e16e48ea869f0d521a5c40183a7250a113c22686111161400624287618f4e1d822d6cf270b5937fe94c8dff20013c9e7938e0907ea37ea793c3f907ee3b022ddc26504e62cf22d7c0e9056516b67738ec706c23aea159c6a3056616ec2e9928d05fa2e1c2d685af056e1fc47568307024d16be2d783a5060e049c76245ad85fa0acc2dd85d105264a342e98307024e16cc46d85af05a635440ee83a51e4e0a9c2d68334a3bb4774169528d8b760efc2dd85d10be547861658a6aa3bb1a8c787c28b05713a1678782091d0940f629e81f496874a34132827316853ffe2b38fff0fad408e35f903d0b9135466a890228b770c1c2dd512b8d7e47848104f138a7a47722ddc5bb0ab6049c89545bb824e156c2dd915b204614f41d283890c2904fe086813e939b06dc08689cc91b70bc446d4d6d9ada086c7284d0d9a1a417269bc071027916ee78982f105fa30c42b4838b076234dc56685bb0a76185269bc0c7211a00648d68d369a2b34541b08d1883c7078c6a14f5386ce0d8c7a95137837644da824c617089d3c4e1c5853d074a30c469bc1270c2934368248f1283c7352469d8d0d1a36078c69b52a19b82379c0ad8e4ca47b374c7778ebd1c0a3a940f18ee69c7f37047218e3f1bce394c0f18e4c9c6b0fd45ab4d519c6a354491e529f842e352a778c5171de14a7629e81f68e77100c39d4f7f9efe145c28c8ec0a5273b941fd8e00a047408c6b592931a69408e94e90231c5d4a7610d82011cfd44ae899912b253735ac10c8d34a53340041f983fb1d6d4a4e10d82031a950ace15985d30ab60aca947cd4b1a6a07fc6af4f459ace39f41008e4a85673d141c982fd0d3e1a5c35183bb0a560e441c6867d22b61854147853b074a113c15987f11d593b167628d6706ca3b82946cb8904d22cb2942c2d31d93315c2264d639d7a2d5c72746158c2a35ac6b183611ac11856764836506ce3aca307cd671c96086c77045ad8c2a183c2d651598d7e45622fac28b0bea149c7ee528385a60a2c21f52819ace3ae41b18ec4a4fb141c2888f2ea3ff158474a45f38a56113a081c5f3020542ee01e8d20a16b158c04190bb013914ae34f86970c2e47fa19acee31d2e3b947708dd11d8a392c7008ea30a0e07642b18037066a14ac85a8fc4a4f73ff419187550e0e04f45194ecb9d4e3aa41b18d5e9d7f3b2c75f52618c2a149a915c42d088d353e9158d4ea2b71a7c34b915aa4631afc3ec504f8d82413c82f4c6798ce48c451b417f889e05fc2264d4f9caa353a39ec6bd0e7a0ca292ed1af0a961f62355c54b0b95) (q (ReplayFast.packedGroup 6 0x40a60e0895911860cfc1a085770b360e3c4b18481205244847a0c63d1e814c2e24892fea097412c4a65309837221aa983c4531b55194e19f83410c96194a982c49925fd3ca62dc8f28a6072494321908912a13d9e4a892ff11213d0623289509e530cf419f80d3075538a619d83411c3a3ca41f98e149c3b0cf41a08e2906c23d041f88e1c9c533d9c1f88e28a60302bc1cc4da989fa13ac27c84f3246d363642b801f0676005c414807500da34946c68d9107e234a26c6c3ed07d23482692c33b068234946d483f71b194bfe0a790e4a5fb0cec19e92fb9e6a364497cc3651e354bde19e833f0b3e16841d58964a5eb4bcc4375103867a0cfc05b80b922054bce19e83410242048c9784f9181a63e42978c91318ae25da881c9651f2223da370d1030dc14b2e22192caa5171e7494552b1a5623e52977c2cf05962942976d0a3220609328d6c4a90845118687191ad04c50f8e356846107c54bae1d88064a3df397c8b4cb571e011e163c28065076201ea3c2c78500b6438c8d68263018e01ea3c2c78500f50f8e2f583e28f0b4bac3c24947885a108a3c2c1270f0a47bc2958069069e251c8b192b322d231fc13486bf037a0da45675169869e2c8451a86bb037a0da24a3c52b23de049c4a39163877a4b8a4a3c31922c614fc4a384331161458e8b192ed22d213948ea52ed89de47528b4d169077a16728b4c6c922d11e16034834f25d60ec41dd8acb163a2bec2a887850b694bae17c91ef0a560824975913b076a113445852eb85a618c4941417d8c4605f21b4c55106d147be2ad83b723dd4ba624081b720554b9e74791d587624752929c57305be08fa104ce8724a608222b5c461084515a62b4856b0d594b8e9718acca5cb0484163911ea5c7460c09392cca5c309d413989b6a5bf16642c58502a5bb28441388b90a5b709cc4fc52d995562dfc5d690ab1765116e22d84b0a5af15a42b69058a5ab43d419686aca5a726f41388a4ca5a34b4413a827314054b465078271171d4ae6504827116fd16ee2dd8b2b04d22dfa597cb2f04ce09944fc4b2f965609c44f3408f8ada023a4f5c6e513d6099c1328a0093d727ac1388b2e84133a1c71882091cbd3a1e10a8e86948f4ae4523408f975208e40478262a59f087c1088e6ea59b031c13150ada15a46ba88cd1af0f661dcc88c50458a9e1afc8225265838249928e7c06f239d10fe318843ea597127c36384d6a59313a42a94fe383f23f8c02e8f94a58f0b1c80c52c584e609d450252c387ea471a960c6b320614afe1dd8074a17312fc85c511d89e213a42ac45ed812e4472144c5ed0511343613b8d0c9f1b01147c652bd8d721d543ab87e70faa304e6098638986f0c5409087189797000c5e58207186d2f8e35b814708f62f8a82dc0b920b54aee31582870571441682f814522094ae617c8a2ca56f082c1078638a53f3a3c2aa524f8d9a481a8b4c66d0d592b0e11b808f1585450e16885aea22b07fc1008d5e9cf34a7c73c47d984de168c35f87d92025432635881e72229040e0818c569e9715341134f3f827606ec86442bd84ca0af262acc5522853c66165924e94db29b41648b8e99e33cfc78c4cc1a1d214ac2d74c99863e1b2c2d986ac98cf036404e4c3d848644f220cc419187931561908c668f8706ec0df89ba82fb1aec2a882c503ce47c48b487e502fa1f0a15ec2bd03ce39e25f0cbe118a931f625f84c125592f3e3948bce97c32f846608cf116ad2f8695b8be1008e3d2c1de8c9900ee07f402c8c7c9e973d2c28f85570a7232640fe8c7c99e312ec1f3844f19e14ade1098c989e9733d410a8c989e7f3d2c1f78f3ea56b03cc1f983cf8bbe0f3a959c6cd0bb54ac629580d300c94abe24081b70e1d16de18f85b70d590a3e1478152a55b14dc1ac52ab892e2e7286fd0df0cc9426e332909b1ef94aa6208844e90230b0440852a799d60fc466250d9890643642e652a58a3a1862951ccc5221e2fa27cfc2c71f3d2e5624e8b94a11305548444653892e1192327c64f0ca6140a94ec4b9096a12cc5ce84431729009e00a802702314a6602684091f0149869308c3ea51b0fd46775287a4624a160ad877d0acf1ea42434379885a332a043c4b9096a021c2b38378a4fb085464e50c3a47e430c923527b80360462930c215191d48c625c84b52461491e25a84b3248d497625a84b70bbe0f228d0c4b5096e177c1f5925d23420f2292ec4b50966197c1f58484a05f12d425b83ef0bbe40bc3f152478cbe1212817d02f079148fe25c84b50ac20dc2918c08506e547f60ad91db2342121a8eec15b090d476e25a84b701e60f2a8b3c37321871e443d24fff842a327a7c6c0fd005510ee0c9843a9d3f0fa45ab4e9b8ac20dda215d1af218610aa0ecc1d91ffd39a60dc806b22cd01960328f8c9aab3a6c74f83651aa939968ed8e651cd13e362a1835c8faf35146d28d191ab6145c01c87d71f1a3f128edcd451a760d8469e48b18c7622c287ac2df21e93e6e2d98f9b23a7474c12f44e789de139c2ac45ef8032032c0fc8f9a8bd717bc2f586aca3a7032c11e4ad39fca14dc56980651f35467629c81f89b7b1ac432290a31b7a19928c8c5e70bca1ab28adc64308ee1982655c271037e419a654ccab195206b287bc621250d433619481890eaa1c1c81f455d837e157285acc5b1f4a0dd22aec55d01c1) (ReplayFast.packedGroup 6 0x1e0c36f83a102360d444a684410c36256c35d8801124a0bd4461416588ba252406e89630b2220f421c8f370772254404b8955038211c40578891028e059222ec0dd12c6164441e84a908723cdc1dc8951012e25540e080af1122051c23a816481bb03743a4889085d747cc3fe40af815e230a06ec5cd12aa0bac0d980dc85d713444ad86b10d5210a403b88f1062e11742e689550e3220140a282ea8e3312e41d6894489a313443548341067e24948448951028e256c358845d00ee23c418b8429096a2014175c1d50e3221ac175894c90d70cf41a08c57121e048443546a9867e0d0432293028b9b10a44ad86b108ba01dc4788317067e0d0425981b7090240843d787b70f8a41fc981442980ee23c42d185ab12b20ebc4a242eb824621aa0eac07711e202dc061883d0762251206ec3bb107901de175807703aa02944b18429124a191444880dd077602ac4aa8a4325d208a481944d1836221aa214c077014a0bb446143a78852173445442eb83aa01dc268865305d6009427c8301047a416435480c7211a1b2490381cb063e00a42798157074e06b2297c59b1185123e247843889a30c1c46141d5860a037603b80a5118501de06e807703aa1344635846f05fa14bc1dc82fb1152227c0e086b520421ecc38390cb10ad14be17e8c6b1e5214bc17d88931152228c3599018916f06e445b452f85f6215a268c1d501ba31ac64082fd067a0d0469e8c5705a2134429782fb114514be7948ff52052259c2978972a0533fd480cc1b91e993fd635786b31fbe22a27a6c2750172168481844d185a2009427c85b305f24714172819509a134f617d88889903075442b82fb01b9232615581f883ab037403b8f4d03a922de0358c8090bf025c85841d585f20752151c4b910d907566358f29118e02e447281b308de13f427584f909e6075415190191e52231c05c81b322021ed40979066854731ac79488c7017212e40d984fd09d613e427980d904ea23741dc92370d6a44043d987bb0e0e3fd493a885f042242f4464849311a2051c61b88b723ae0a8a42fc33d1a7a0d44865927883ab3ca446380b911ca06cc27e84eb09f213cc814827511ba0ee491b86b503aa01ac42f50299e52231c05c88e5036613f427584f909e643fc80cd237077223742d092c09ecf21d484488669e9b0bf406e4f41867a0d0409081231e3b24646c6cc57130d31ae17c882e898b1aec26248bb909a152c41f85a109720cf41a0889b06a2210c62b88350c460c542a586b9003e0cec00b833d067e0d0445d882500ea40648838ad90fca1f0431e865d08ca214c17588450c9220e244dc33b067a0d047a68f1d07d23d0a03bc0dd05f601da3d1c7a313461afc4d447a38d721aec4cf4697935a25d44d7887f0ee2263220ec33b0682045420e4661935a25044ba899b135e21fc49085a10d720c4c0a484b9017219240dc923880ef01dc06e45cd8b9a269a03bc025002e01dc17c80b08bfb222462b889680ef0bf479b84fd003e13ac27c84f3002e17f41dc85950baa01dc6a881f90cc23cf447292370546217c8e782bb24d1198619d833d0c2917f617e8f3709d613e417c859c8b9b11d44cd457b8d7214be2a68e6889a308f47ca4439867e0d046354429885211ec24089908853227c239889a878b0f14241848112f50f1644a847d113d07666c6889481bb3ca419d833f0682251406e869f0b66256446183c508ca2544214889103b20e642bb859b12c61acc321847b0bfa199a0ecc0dd0d3e0f142148891107a16cc461843912aa0c1c4b180970366076221cc341067e11944a881470366256435f847520421ec47858439012e464a21cc33b067e40a41cc442986820cfc06e869f078a11944a8883d11860cec057830b0732258c2bb842912aa0704890442986760f1406e85b3067e256441e88c3015e0e642bb830b12c61a5c7948945085219842978948878b20f406e85b30d464c4c24689510946258c2528891028e12744a4930909a20f144a684cf087113463d187150b99117619e83410c4618844878c5712990376268883d1e52251419d833f077225540e0857b1e820e6404b88c3015e224406e896308ba12043d88f0b261d037619f834101ba11d498840dd838202e426387b5025e01bc06e4f418b2a230a6dac11508451176880845d1ecd15ee1c7857b0e930c14461457b89a2230c44883b912aa0e44183896320e2290c98644d19e52251441e895911864c4c26885770b360e3c4b1857b0cc325643598f29128a20f400f833b002e0d043a48891261601d4435895100da190c23b8db50bfa17dc330474992b21acc7948945067e0d0424185fd0cce43cc7a045fd8b4220f400f833b002e1ff43fd87890faa467c2e1836106ca01d46c844d1a62612ec4ac88c31e5225142d084b9063e13f427c833b067e17f41cc848d094a128c26889511122258c0a386430d660bb412489250cb208a418986ad05b2186c3a445fd918617f418389628e1b185c20d45fd907a230c0579313012e4c240eccf29128a092c986889112b220f419881d90af72524297801f0676005c19e91b300ea3672297c44312b621ac3b8894c83b3051432283130d66168405c84b9090642c483c90df0e1a15ec3a387830f8217f48519069233e14bc0ec53139e520f02988cc6b12a14c3e858930d85da24922e6c5cd10d5))) (q (q (ReplayFast.packedGroup 6 0xeec1d683b90aee1c6c0da810f02c221644d4887905d226220b0c825109e0ba44214125812e110c05583b9075a1c6c087812502c20ba443c905b10490586427905b13510496421905b1311043e436896705d225ca012c159004a005c08783bb0161043e27584f9021e0ee42ce410f86760cfc24e839881af0cfc1a08f668103043c2a485f3074e020406b80af024a0be4468412589021ad40db90210f623c2c19d83410926108c87281070282058206bc4810d6a06dc81087b11e160cec19f834121560b344cb9089092624f458484228103120435a81b720421eec3ad87b10fbe1ebc3ce83310c86051c7d683550212042c09280af062242ac857874d0cce0b3441081650102035c85a4125828e120435a832100ee0be419c84810d6a06dc8108643028e0c8403b87b7096610ac4178125077a2372369c33d0682244462b896688570c8403b8905062e059406180b712e60ec44274165836e40843dd84b3067a0d044048c370246059448f435589021ad40db90210f623c2c8ca4339836e40843dd84b3115e0c5c05b8809186e048c93c4125915e0c5c2d187c50c42188c93c410f8a9217cc24086b5036e40843d88f0b0f5e1e741d383e7024a21d432181471f5a115c8ca887b0d6a06dc3a68037010a043a092c33b067e0d04844849310ce108c0a2810702c1043e40784810d6a06dc81087b10fbe056419880f3021e21ac333880d0df61bf42fc85610f1a1ef436987c90672187c092835508563f1a2f9c3a706760d042f9879910ad17ce1d3833b068217cc3cc88a48be717cc38387b31cc517ce2a483a706760cf41a085f318ae1f743cc84c3112e048c88f8069089a11523eec2cd015e0bec17c88828be717cc1638d3d200d17ce0de86b506760d043ee842308de40843d987e70be64b9425588888fbb041c08a8139024222222f9c6b50e821f742f991068fbb0cec1a088890f33045425584228e7338441b18e188be7083c894454991861ce419f83410a92051c0a2899b211225022a4c87f037a26bc35d88c308de40843d987e70e821c1c1d383e706760cf41a08799020e04247458925084e315c49082c70be64b9488385490e1e17841b283670c163c5c8c587dc924b130c2264799837a1aec2378798918721fc06f89af037a0e9c261833b067a0d0420d8423020e398c3d9870702720b1c764892081bf0cf41a081230242037a448c2fb015d0e9e1d389af10fe17dc44887ed059e1c3a448c7b71cc51c3e35d833d068218d48c7869f8c46037a1d3c5f70d6a1c3c44883a700ee1a7c46188570bfa0b3431a87ed0f6e457a461c33f068242ac240886b059a18f4321846510e91a7e19f8341114a1204435863d0c8611944cb43a78e1e22442fb84c3067e0d0434f8465074e230c0578e551d121ec43dd87df0eb624943098996924b1fa430982cd10e9230e2fb88c2921f152c48e469f8bee130c31e869f21ca0e9c43545fd867a0d0431086230bf91a7e34f863d0d3a1ad4259833d067e0d040a0819b033a11041d5890f0902215c4528887112e224c0de831702461884478490f8c7a17dc43548f18b562f12461c33f068221ac31e86450c86119417289328e1f17dc25588c3060a4bfc27e84eb09f213cc93a88d1037a190c38748c3a5fe11cc18288d09147260c62b8914912310340b6486ba55e1c3c0de885690b31684686483d86220c5c03b88fc8b6b0d442da48339322422449b45cb8d8209b42e548198b42168c400c96d1e5223f23dcc0b910811d264bf84a111491ce625584a911511c6e17c80ae8e331ce479746a98b4625c2323c1b5028e0582309c6430d6e19922e6c32f015d14be0d086ac89a31344733452d80ee23da283c5950aad134673583611cdd132e19d833d068233c41b08f6307de3dca1e8c4b7096a0f4222ec07508a905b622a801702d9115619d833d09d613cc2ac8d9c88531ad43a6439fa43a07f442c42558b4616844b982039e5224120eac33b068237d47998e2707e23d920b2cc571315037e4908c57131903761048202815f01dc2758331067613cc19e8341103223c418b80dd12c602bc06f895509661d2444881b71186075421483b10ca605941de859b015625144a8895908ea1afc8d791b710ba202430987af06a6253408d878308820e7c30d836f0f8a154c4ad864708aa3d1c2a58f2b0a2210da0b2c0dd12c6194c4a881470292224417b892481bf0eec057c0dd12c601dc4788317107a02dc0b289591066095404b845d0872254425a84cb12aa02bc44881b3028e0eb406f871b128a1bbc4358783209502be0578254899703744b1845d0872254412a809700ee05944ac88f1107a43f423a80af1121117612a809702ca256441e807711e211bc22e90fd12a9095606e896304aa25542518f3701ba14bc4b1445d81ba128c4b1425582ca256441e807711e2134423790fd01ba258c12a849712a1095641e807702ca20cc4ac81c111e2168c237902308ba132c06e91530a0e31443d7873504ae14b412a85630f3a258c40c8331095e10dc44886470f71134641e81c100ee23c40b289590b4620cc79b85772125117641e81c102ca256435f807711e2168c41980b708de132c8a991b70f6a04bc1b280e082cb01dc478883d016e03744b18317067a0d042148165095e125c251889112a225540d98147096a0ebc4a28f390f5e) (ReplayFast.packedGroup 6 0xcf41a6896508f2128c1dc89712366152c56c8f3521e238721a6c3ad040504fe35e82cd027d0c0e0878025067a0d041814315821e0c544ca86b9004a25e4101833d06820eec25183ad108a46cc4b4854b11360d444c18c57122a3e7c43a43158772080a181c6210c464bc2174c5a10b56240212ac33d0682188431188a284070094227816c821f05b40878125804a113a087c3b9004a25fc27e84eb2366043c30c89af024a265c98588a509061234014833b002e0cf457081191c51049608789af09fa13ac0128619236625fc00f833b067a0d0423b887b024a2b8471483bb21e238b44274125803e005c26792bf08a9043e1d689730946123c8d989a904aa007c00b833d06820eec0878075123e315c092410f90f6007c19d8017067a0eec427807500da043c0b0cd911b3e0d846d9410f8776213c0dc80b902420c542478997096a00944bf8479114a0bdc49e8149069a1b7c2298705212a3492012c10f11c200940b08301015d0586087887b02c2213c0dc82e912e63ca4482826b0406268c1d989a920ba01b43ac86f70eb9080e0b0810f05d2080c1db42e9821e058442780b905d20edc4d142e9821e0584427887b004a10e44cb801f002e0cf419f86c7093e0c0c4c5807500da0d441748d98876f0c44190810f10f6009421c8997067a0d043619213200e315c256898b23f622920b0c10f0776268c0b0890500ee0c843fa9212874f010c9664161821e009427e84eb09f213cc9318301015e058413683bd135105860128301015e1b0c8af87bb0eb6043c43d81bd064d043e0b0810f004a0e9c24a85f30c2e0ef473187b30fce0cf41a08c570d760cec34b8121058e0edc08386230c6a17dc8d6469780da20d230bc02502c2043c19e8341074e315c24a85f3210a0ef41d788350d760cec19f8911095216441cc80b9012e1bd22f9c161021e0cf41a083a718ae12541de8825093a218c2e6c551058a43b224ac6970b9a0cf41a083a718ae05840878321200e0cf41a08c570d760cec8af87b30fce10ec2fb8423020e1254431921510f112560e1833d0682315c35d921b02360484220890f0c36434a21dc6350c6e188c48743b7837a486a1d3c161004a0cec1a0844d09521c320b0c3b909f213cc1d3802509d613f4363849f060621c44c4854b02c2007c00b92be82c30094363849f060646cc21c83bb067e210c0b0806d1b490c0e19e8341088610ec26b410f874e009419e834106aa261c62b891910ee0b1c08783030f46267c256889f251221dc0d8833d0682315c48c8121004a0cec09c81070c2e46b2181c3b7036206ec44f8303015d0ede1db896d058e048421c8991096a20f42f9873f2252079480a88fd018612522f9c75105fa3df4057410f90ee0cf41a08c5712320b1c0908439132221240dc88731092043c25a883d092b1b7c0a482f1126d0e9e21380250c2e0e9c012833b068212a4226841a874f109c24a8025093e0e9a24ac025024617cc24a82cd24a117ce01285f30e0a1c243f687932092188424a86bd059a3e9a2f9c0250c2e048c19d83410be61a5c8d1810723591a5e24a80248be70b3424ac2fd015d10e624a8438895b12b419d83410c2e36d21d3c439003e005c1dd83b900ea46cc09283a68b9b12a40124549867a0d04310869e89430cfc1a087c120fe190c419449d89fa13ac27c84f3067a0d04310862310e2315c431441d838240920b2c5ab10b904562a78e0c821309d4818408186aa20f440c854b22d9009604081091346009444f8165133e04544d386b106760d04255841d084617dc215c9a306aa21dc7a0833d06820ef4424844d037201b462b8f51058e24620b2c5bd02c90d5619e83410c42188c78e416581020424012889f022a267c40c89a713461ac441e833b067a0d042a584ab083a4bfc211844d132217dc62b84b50c8645b4311891882130eec012801f002e01d422a844306aa059442b8829112e04241d6889282cb007c00b807508aa110c1dc84a102c90e9e1d6886c86ab007c00b807508aa110c01283b907ce1d240b288a48407213c4b980b7040505969858165060a0eb446343398a963e7a0b2c01f002e01d48d9812586760cf41a0812502c20d440b282e906aa01b44268339109d0d5619d833d068221ec43c83398a962b642298f4285d30cf41a08d9f08a6366a0b2c845132a21d43b8899682c313f427584f9067613cc19e834110e2262c4218989130601b42a5930715b1049627e84eb09f213cc19f812506a221c44c58843131201b42a58da4824b0cec19e833f1e29042603681b91f820aec16685cc817b0ee44d64025810200944d383bb10a60ee41d6816d08861a5a012c081004a21dc4d18161109202f447e83b112da030c2d58124817b058442486b103623d0440f8331067a0cfc1a08f2900ee25b4166814109721d543ac87510e0e1c4c3a791a30212042c1de899f103204940c280bd0dce05944c890890926119449b90e50d3a41fc0cd84410c42261a0b2c47b1f5a316c0b141619e82043c0928819133e0ebc4b685ab11fa01dc166806d24a10506166824c824b1ac40d88f41107a0cf419f8341024a264424990e508ca05040cd869d0c7a11048088986824b1ac40d88f41107a0cf41a084b50c86051c0c792390f8a24643108d8c821f02e405b8800804b05b419d833f08860094092849d0732)) (q (ReplayFast.packedGroup 6 0xcf41a08c57004a112a0cecf4f071e3d520b6c4c30405049606f810f02da0494300897503aa269a092c19d02da037c27e84eb004a186419d83af024a46cc2658f3283ab3ca4087890907620ebc42989ad0a961f620cec16d01be0204087833f068225d4494896d0d62422423e84c512d21ec4321901e82db037c27e84eb004a1864040810f067e0d041dc83ad12e246cc4ba89290a9618048448f7312d2133c79340df8102043c012833f06820c0c496898121121ac44bc84b50c8605b406f89651e520ec41d788f7108225f413785a30a963e3a06fc10f004a26043588341067e0204496908912f2190c06f802502da0d0419f8081125a42244bc84b50606043c1dc83bb12fa21042d0854b1f1e09dc137852c81bf0094040892d01be0bbc44a418b8bfe17e438e40df804a0d0419f8081125a42244bc84b5021e2604358897b08e613143d78643060605b43e087b11e161e7427e84eb0c3205647d684b101bd05b618883170a59037e0128341067e0204496908912f20dbc239881d021e0cc419d833d0b4e0e7478d8f4f0bfe17e43de91950ebe3eba05ec33b067e0d047928f5707de3d72057c33f1eba133c7ad40818102009419e834102820ee462b83bb015e129c43740af862a020405e84a507760cf41a0814118ae0ee427e84f905aa4c2c32c84bb021e037c3588645062618040b68077015e0c6436783ad236622ec17486410d5a186c0c582bb065d062e21d87ed0fca1c243e0818b207e0a8a0b6c645064223340b681bf037620920b6c6010d620c9484d875508ee1f9c12a8e1a817b043c06f86b1017a009444a85fd02da02bc42b82cd037647e470d416d804a00a400b8119017a0c8403b8887004a225427e84eb062a186400f833b09e60d040b6888903f6079c6f9416d817a13f42758025062a186444a81d5067a0d0462b844a8103020405e810f01be227c01288950c020f14322886a8103037c012819d25fe05b44bd899108ee02020b6c19d25fe037c087802505d625e4239816d12260b0444842eb821e037c35886450c0211f4175419d88de043c06f86b10c8a0c4c012816d076e0c0c4bd8913096606721dbc46f0932043c06f83b701010ba617486a911e90ede23786450c021ac4175c2eb0cc90d3632281c324050b06160920a8103037c08786010d62191427e84eb004a0c5430c833b067a0d041aa8991096a05241a690630102267c1d7896d076e0e742158cf0876f1ac432283130f821fcc93940818c021ac4040434d8c021ac4322928a833b06744b291f30eb21f142d588f7069a01da0cecf2907620ebc47b884112fa404c2d18ff882db0cf41a08c57004a11240b640df817a0c540878025067a0d044c088a901be315c4c68141134e1e54982899a82830eec22e40df821e0c4c18a80bd11520504490819d134e4c2c4cd80df05aa0ee41dd866110a5037e25a85491e520ecc48489ad076e1ae4402870b10fe0ed406f82c7207e214a0cec315124202f44548141021e15240128981062612cc35d83cd1336052423884c50f5e1e743e0907308ae0f1c4ba8f2903390f1e1e3856508e213143d987e710460cc419d833d0b5616842d3839d121226b403b82c111ca1c3c2ca860307de10dc78f43cd862a02f498288a8876f16ac2d18975076626b21a6c2c1079906760ce890882830cfc1a0863d0c9211b44cd40bd804a0c5408781450282260405e89a711aa21fa0cec5ab0b4625d41d789ac817b043c18a8141069a067435c80bc869b0cfc1a0863d0c92485c4cd419d862a05040ce83ad12e9067618a8141017a0c540a0819d0776214a0cec4b9021e0c540a08549062616840a281b301723f4c06f887e82830564189810f004a0cf419f83410c8a1ac40a0846f078a11ec24183bb077225e4181884112fa439423283ad0336067434e896522064bdc22084b90f8a3e644bb4141869a0094437834d0606043c3588645028a0c4c01281b125e6050447b835312ca0edc1d880b710810ede40483ad12f50d4e25c88f08283009497981b1021e3ca403b8965059a482c0a084b912f61d640c783bb0f710d3608786b10c8a056427e84eb004a0c5430c82d5005213e419d80170682180433292af0ff21fcc3ff87e70e8e1d6c16b8279069a04648018353061a0c646d4848d0d9e196419782bb0c6a37fc30d81270d590d4e014802502b2005c08c82f9015e093415d829a869b0564014833b002e0d0408c8e2a862b194c189810f004a080c18a84b50c9205241a683bb076e0ee41a98303108225f40d980b90d72168497a8fd286a7080c18a834d062619241dd83b70772128c32d84792366056401280290676005c1a98119021a387470a43b7876e1176012801f002e112c22e43b784060c4c18a8649069a0ee48d984a3029212d432d810f003e005c19e834118ae01d41a984a7093e12741db8828894f043c012884112fa244c19cc6b90671127e00f801700ea0c4c417849d817206e40368439123a125609082c721b6430221cc33b067a0d042a58ad91b260fa46d543b786760cfc2cd930086a746cc25a810f004a0cc44378879093a203c41286b90b421a4405c854b0f0e1f5444d916d20d2170c1a986030bf60dbc21b434d84060eec1a683ad021e0094449883f094e0ee4225886d12e2109c35c854b1f3e1b4a1a6c3150406043c012801f0676) (ReplayFast.packedGroup 6 0x1adc25c85ab1e5e1d44301893505e6234a301d07f0c46268219dd23b06750c0600682fb060209ac19dc305117d0c06182882a8573046c15c88a106020cec17f88d886030c0417d8956860348ec4ce42b98236267430d82b913560c0491d895686030c0446c42b989023ff415c411b8c060ee44b786250236186e31a833a823726ac450863d1326055449c8645028a046c15cc63512ad046e42588a1036600342d584b9062e07840ee86b704a21d643a88b5d0f82046c30d818f0572246a31ec84b114206cc321847b0c6a255c5f1909d012e15dc69988d88c6b0be446c462587720c1c46c4617801a035c309c2650961180e18283b911b117ee24c814f0bf517f628d859c80c7018c8d545fb838a4012068c0d1005517ce0a3902d0f3e09322f8c54905c2055a2e6c48b0886135c0c9843c8b9706e40368fc90d5514ee29d8fb08b4f1aec0de807106d1005e00b92de8acb005c7c64549802e193a299c0171ebd14be00b86da8a5b005c7dd4503802e44ba27ec0171fb913ee00b88068253005c094412b802e04aa015c017005513e600b850289e7197c2bf44eb84b6092409344cb83ba30c46a844c585ea0c2c44544b185f220ea256c2fd11c5129e251830710f9128e27f84ed09f613d493a44a18a9a4af2159c0f10bc20aca0cfc19f0a5d0dbe0db836e885306dc21441db8d76076a24fc5a30b95127631185cc891f07f488a446d8d7243da22ec1bd2089115e325920e88ab02e4655435587aa0d5221dc6c322bd10e68d28bca885700e43d043cd8a2a4b0a1e3c1c30f850f160df908a876f12ec64c43a18d86298206bd1c90019022e04580d6873b005c125800d202d0dbe35a8dc483b70b1c80e411f83b6047a1aac4f10c7d0d462f48c84868306c47b4433f858e4302105c0291c5e39041058d34867b0bec45f433b801a0cec135826f12ad0cee848800c8663232c3dd843f186e22ca09dc01d03ba005409d4325801a099413489568607223c240895285430c0c24082a086072264239889c854311ec4c7427d8c7a190c322894e831f1d4439a8759062e02dc0df82570542063a128c6b71e5e42bc41341498c46048418b84b50292063c91c874304a20a9213dc1bb059204920f5c7d71b710766165854d0249003600681638cfe17c40ee81df1d32007427681dd002a14cc09dc0751aa1003600688aa827301ac09d400d801a0c1c483400d801a1654182888505da23a40a2816311f6120469980970272464a0b1c3b9001904e638a81d8801b0c1c4838305110a0c9447f82ed11d2218418188ed036a1fa43aa87e70d8207840ee800d11ce10fc47c90f71205003618188ed036a1fa43a8874721460b5c32281450ea61f7c3ac87130eaa1d04360881503a609ec13e81210272042c19881630cce203404191bf10161cc4312800d03d60a92198c30311da12040ad88fb075a23cc82d83bb106104e618188ed036a1fa43aa870702710c9618188ed10c20b34481431588f6184a188c0971a650c0e17c88aa83b306dc24087bb214d05560aa81d885ef1af42ae42eb85a23f7a174c3510f061e4c1d0868b24310b0635d91f0854714e47f74255885a4342101c479090611fc5de41fb836e06d40d989fe83b307840ef865705c507560da81b310750676240866682db04c4318925521d1050695c827525b50496360915482334b84969410f86ca3bea06fc6c31621035e12090f4817b35ec1b08d84815f0d8c1b38f068103175430a407787560f02014d1151cf100961b38ea0803f0c440a38bee802f080c03b8081004a00a400f8017015e21bc43380d705ee0eec25183b90232215c8d9847900ea387497e40af877601dc25183b90282007c00b8075015e0cf41a08c5700ee123c0878025005246cc25380df05ee046405e810d024a2654426847900da34a2092c33b067a152c56c83e91c2d037e040810f1276037c41c40af80ee02040878025003e005c1dd84a3077246cc03a80af05ee24b449d883910ce037e0368438815f050400f801700ee0eec03a83b92366128c19e834118ae0204087802500520cec08c80bd015e21bc06b887908f22b6205ec029002e04640ec40af894e0cec19e83411a4a043439c407782da01dc4d3810f067a0d040a083b918ae21fc1dd89ad12420ce4429407781be020405e807709060ba405780bd077209540928081021e0cf41a089950282168462b80d7258e2452057c10f024a12e4358864309fa13ac012861901be180405e8477054609548ad87f303f602bc1ce87c10c4606747b781d50581067608784fd09d6009430c80df0c0202f423b8255071e3dd205ec25501be043c30086b102da049425c84fd09d6009430c8081067a0cfc1a08937107a0d54844899108ee456c0ce87f309420e7405e838f1ec109560b680df01020cfc1a0807708ee20cc03b80df08ee1974241810f0c021ac409284b909fa13ac012861901020ee48d982e904aa26542d0854b1a0e45b2174c33f06824224985888c80ef037c087860100ee13f427580250c32007c19d8017067a0ee41dd91b300ea2b8426784548583043c19f83410772133c8d9890f1e4d0a8e67d84cf1a0507ee19d833d068233c42678f4e80ef037c08786010d6205b409284b901020cfc1a08937107a0d5484489910c8619943fc87f30fce128470d85ab11fa01dc166887683ab))))) (q (q (q (ReplayFast.packedGroup 6 0x33d41b383891979094e08d839117c104d61288c7d026a3342128c11b07122f82117c4172211075629081d482ab046c5f0840d082e32f208dc4bb097e11340aa811b19ea08646274155897612fc22681550356069c0cc81a1195102ee3c8878d0175046e8b2811a84070ef403d411b823606ac34c819902aa3bcc35281a7056e06843f88ca88237046c7b6413597ba0d8c65e411b8a3a04d423784e90a3e046a0aac135052611bc8b28295084a0d241a5815504063db467a821b22a22f72115c3e506f9080e25d84bf089a313c8b28c7703fa32520eac56d0cee090c2ce41d39d36002c1e7418f996a45846434155897612fc2268c4e8047178401141478a1600fc1a341359fe212f425d818f028e1a640cc81351de619ec09a81ab034e06640d0815503aa0b346544155831e051c25d84bd155904d609a8155097612fc14b8449197a309c5a98c4e833b003c93d4135834e3fc40cc819d03a607540aa81ab03422f74613813503cf0a5465441d5831e051c52d41d3a21205520ced17102a9063e0aa84bb097e063c1f6819d088a14948868c26833b45d40c7c155228a06740c78cb8833b05548a28525033a4434611419d82aa45148c09184831f0fdc611841519c9055634c86a108de063c0aa867c831f051c0ce818f155d067625d84bd0406067423884771575067625e84bb04062ad423e8ab282ab06740f381d3229607541fc815483ab30bc1fb81d483cf0fac1f481d5871633220e9cced07ea0e2c65c419d828e063c557859b14f6051c0c78aaf0b3612f40ce8475160506760a3818f155e12ec2cd8b04831f051c25d84bd031e2a9c554418f897612f4240847b174d05566138c2f07d60fd461183df1835051e25d8155028e063c23b830506122c7a0c7c147097612f41828b14828f055425e83050612051a0aac4bd02aa0c14581415582aa0c241828b0a82ab12ec23983051609051e23e84711631046e212914f0835036e22f856a81af0a54147409b8b0e163c27c40738a5643a2011c51507ea197c5d587e2803f003406b8267004607840ee8073003e0be41768305127e205c491888b0d6e42bc3a887350136242c15e81e7052a0a4c73b8e2f04ae3a0c6f885170b521694159409b83c2077421f892f10ca048c03582c92085007e039800d01ae099c05b802302360e6c0f081df1026238c45c830105de0b9425a888105ce22fc5f1847b028e1adc128801f0132026c38c87590ea61d3c3ef9065205a0c5411783f30bbe3a4408f8c8c80e7035c037800d01ae099c00a801d03ba01cc0f3819c80e7003406b826702aa036c00a815900460b54186801d03ba22cc1688073251d055606d815503a622020aac0d701b6055400680d704ce00740ee8015031e06760398d4a831f003406b8267003a0054129800d01ae06fc13381ff06460c2c3ac40db801a035c13380b700460be418282e7031e229c44782510eb21bdc0ce80db012e34cc2bb85951142168c2e28547099506760358854831f035c17c830505ce003413380b70236063c150819d012e07548588711025e036c035886883ab0eb4181419d831e34cc2bb82f9054209f406b811b0b2a255c8dc83ad12a5063e27684f5031e34cc28384ca831f035c17c830505ce0034133802302360ae404b800d01ae099c05b907d04a1035e011861710a220ac25882ed060a1adc1288837104e1d643a981b50e261f7c0ce85771a66025c0c790b080470c1c01183091101008e17e81d5060e20ac32d830705e20bcc37b802302b2005405880d7001a00740ee80b711720bd411584a300d6094e0398d3484570c1c32d826b0ea21cd400680b703ba0c2c12982570456168c83088d90b223a02185c00d016e1bdc10080e085eb370483a8dc685e71d64415826b84d6411c25342e7837e06cc44742b9875a48ec4d242a185f20c1c4af426b895a22fa0e9c3050679063e08d8481031d0676322811b033a063e1d6884682cb192c921413b88f617ca08dc11b0b7a13b427a855702750556036885a8237046c15c8165031e074c179815505da24d20aac2a102aa0be4176892282ab003413586c31ffa415c840846f090211d423f8759012e1e240aa8927127e24c44958b730d8a164c325845706da0e64203846482ab055417a89988543003444584c502aa0b9c453888f05420c2a179c1d3031e059408d82f311a62204180800d08ea22fc185c26b1ff90bce0c782f2860322e40aa88ce85e70b9445c41d3831e20dc176882a831f046c1808331031e211c18582f2831f0c0417c818f0602059415c833b03a6165418841d383a6223c40d90a912bd0cee18383008623003436183112101063e180811b031e0c1c4d2418f82360c04198896b02ca227417c8953028a00342d584b904a20cec35b8751031e41fa198c30102ca046c006833104d6180c2da82f912a5180e17c888e8b6b0c0417c800d066209ac18081d310360c1c8f5895e86630c04309800c86170c84258430182ca046c415800d062e07840ee80b71102231446981b3028a12e446f885b0d76398c7f9833082cb0bec180811b02ca211c179d23b107505960b282f32476269418588d285e7257c18588be82cb00340f081dd05e60cec0e086b52476250c486843f02ca252a19dc00d03c207744a9896b122e1adc21f8f2f130a1d643c485b485e7003419d895312d6) (q (ReplayFast.packedGroup 6 0x1c067258ee51d46380475c8ed9007a1c048e546fd808612b22d4c2df0b511bee18e84ad055622c237ac2f905a507de34a81f688ef0ef423b45818a261602356c6c10d59163601d916e89f7058c27d409b81360ef400f45858b1a16141de801f09f1000e0f280028c9315040cc41498c920522374c1b121b10d4e18b835286d31aec1b446db8d722a3a369c6b922491ade13b8f488d5b153c73d4503a52a140a354caed04e2275a352c2cf14051a860a981ef24ed1a7e7968f3307f2384a34cced90cb91a5e9148dae8d233a9c5ab8e408cff08446b3467b85960b2451f467585960b2452b428f851e0b241678b8a86ab11341aa844e87af11341eb8c5685630ac415b81e109790236889833500f211340d5808d1f6a055a337ce851d59110622685470d3a1102095c6b722ba1fa2033c12b085a019a333c2131ce119865198b1d059a2bc2076c0ed01ce063a2a3c547033119460148e411a72081c718448f8b6640f2014c029091e084c1088d4c83ef077434e84bd0341028e19181f681431944756402b8142028c015439f873e3d1232eceb916ae392a32bc221042a350232ac44d089e100c62b4653963a28cc56d8b1f21922b2a0bec17d146e49ac592464d95a21ad432646519b02193e1098e5a8c9b2b2c55f91311445190e06f8b1c8c83037c519463f8362421a31ec123027a0ba4382463797e63ef231acaf524262c72317cf0316ae3982316c44d0c6205fa315c03904d5069e0d38af5059228da0d3c2cb23d1000e00181a6855b46c4295850106b1036e0cc82a304a2036c156407380e610fa312c5210c31186e0aa91328b5316a418646118c6204c494a861109f1151631685448c2f05b422645b582520b4a16ed15105b915c627284f10c310b7688981290ad10ab62b88658851f4784525423984720c742d582dd0b6908e618e8239051e15cc15645ef8bde08e2309c41917a60d9c64d46039a6a39141b18e428bf70d8c64845f38a263bc229ac2f1175109f629a853904fa022c74c45eb812248b2220cfd51f6a11022f3c3b9089913b60ff84ec882f4a7c20b855489c71ae431c42e385c6194427145e59a2e37746f042538a36155474786730cda094a082c28b05260412089c11300550c6e7cb87f6834b1a9c18d81a50882100c8a68401053517162408a948a5f028429745ab8ae616aa29dc44d0a76113a2dbc5970b1212f2010c019004116d60c782ad855a06622d5c2df047106a61288fe8832f065c0d480ee8b5317ec32c45a5864607ca2c9c1270da206622c8c6231021131633784c48b1f0d2c2274587897a06622b5c05d03f115262a48d1506ce378a150c32b054115a678782b682df0b747f0830d02de0e622abc24b001a0c7c0cc8263097a15040fc45499bb6377c1b28d128a8f42e431684f88a7710bc2114507889e367227ac1bd136d13b6128842289c7195427c44cb9fc20e6207fc0ff1fd1131633a819889830fec1fc8f2c85730ae41ae44bf897e385c69583631c3d12fe25f836706c2348a25fcd2106ca383a25ec62f0c5613e209bc1371cb912ee72b8e5f06c23962258c08f04bd04ce2b684f88043008409944ad8cda19cc0cc44a794ca2ea2251c153089911f61d7835c88ef010c94b4473889a251c227446b9e6248346ca83611b4100966aa846b004a355a235c36106c6356a230c5411191117e02d806508c1115e28d8e8c88a714dc34d4449875e0d62222cfb721f103ee07d802a883737b437940bb9dd23b546ea80bb1db5105e33681e6882b493c2ad440d8a9211921f9c5af08990f964f4826513fd0efe2ad83bf089903ce0798c7887c700e462d43df84e609a459943cf8ae20df21d2c33700f50e6e2a4846a85c30b8411f43499dc637447688edf1c963b9401c8c6e866f0ef42ad40bb81e6056c01b80bb0df604420ebc085045d074e7298e471ca238bc7268e4903ae143c2b0833708a6177c3df84e30ef61dac0e9402f805e319a19ec5a304de1aaa19dce631bb21dda198c6bb038201bc1b442f385e6084c10a8db88647018402e818e86230e94958852a8617059c0c743038d76441c7ce92e485430c6415582a9054202440c743018a9a0b3c31b42f58c8a4aba179ce531dde086c6b742e784b638f215ec619023617942f385d30bb2066208dcf130c31018e08d80628573046c29d42b3823615a2151c11b07c50a8608d92d4851f046c561428982360a2213ec11b0b6d094e08d8f7884a3046c2f541ff82364642062c11b0189079e08d91ba835b046c32640ff823603fa0d5c11b1fad069e08d8fea8343046c40140f7823603da0ccc11b0d59063e08d81ac82ab0aec8d48f3d2535002e132826713f5000600580010139046e8b2811a826b433c7d7411b831e33f40aa8253180e00ec1a184c1097e04d489d8cd122fa33d408d8be10ab644742de85d519f206647c4838119b906660aa84bf097a0f9c1f783dd19c9063e0d581a7033206840f38155189e0d0c26084bf026a44ec668917d19ea0aec0ff8c77026a069c3528733054505561288c4104a62ff40aa8cc902362f8425d84c10a2e063c1e08381071e16f465a8cc71ff63f447e3418f84a62ff401c81551992145c0c780d50dd23f12135c6e91f7108be7fd80390dd1055611784bb097e05548c3418f810a020c0c7422f82362f841178135a2ca2f7408d8be1026a) (ReplayFast.packedGroup 6 0xb9404680dd216e082206ec785089a0cd4889807b20d604c4253408d80b2055c03d92070d2a0c640e580e705f60cbc172808d014a0be48898237008a113c1f3844d082a035409a80d7216e0372094c2350e19036e81c8fe11f210166073812d0f0a080c192807b222605f43f880db034e055c0d08249060e0bb402c40db808e04a4387405980f60eec18e83352226080c227844d0c2e07dc36885af18ae448c318839900b2159406d417d840604b40be804722a24b8c0ab80e7222e015c887833500f61e141dd844d089e05fc31684130c5214c20bec07b0342055c073812d040605f42ad83bb089e0f9c31785c123dd05f60ab812d0406156c0be804522a208220bec20302ae04b43c280e700f606841dd844f07ce05f41838249060a11342ad81a509762d5c7808dd71c163bfc0ad84d0834b1b44227855b066a01ec3c2861723ee069414d84bb04d63a1a0bec55b164212ec2a89168825b039c0ab81a1040604b40239151082d04b603d80d50406156c09687f107620eec226844f0b5e04c431883e700b201947f3925520d6448c0be8134825b01ec06a82030ab63a9c09691771bf239042968b5307023aba073c0e7222e016411783a502ae08121eacf1914d908be07381a100f603546e88ee31c96075c1bf8ed081cf080c0ab855b01ce4b3c38240e781ce068403d911301aa029417c82e5046e37447718e97010608bc72540e78406055c073855b04c1039e101855b02ae01ec0738ead0fe20ec4920805b08be33041ad432b84ea164a14ec039007a36fa11cc641145105f604a839882df1c5454c415780f630c414e8157047205f20abc29d02ae1e140b781a102fa1bd4176824916ca0e6416ec4cf0c2d05f60ab807b02de0aec1018069159a0b4417e817c853b055c88982030ab605bc0d0829d18be13bc837863a853b055c101855b02de2b3416890b7116108e617c85b482af01ec11c829d05ba0c6417d82e506560eec8898335008e01e40d58157089e02347da840b0d3a0dfc23242dd80f630c42da4239853a444c03d816f0516068411c86f518be13bc837863484730a7403d80d52226080c2ad816f05260a2c14a823905a20b7409a83e72292380a11cc07b01aa444c101855b05a60f540e684d3099e039c7018135159208e21eac07b01aa444c101855b089a113c318843f07ce3ecc6328134853b0a74101855b008e4544458429d80f6035488982030ab605bc149828b052a3b6409a829d05bb0b4c17286f5046d05be149828b052a0684101855b00f6444c19a80a505a60b7400780470a4e0f540b78305060e092411a8461077612f2230c07b07760b4c101855b0a4e0cd4889807b0da2118427588b088c3031c0b1831f259a155c15481ef0be203b20b7c31f25c6049c23082a920b203b42f5816f0aea13141cc42dd866a444c0b185330d460b721eac1a107a912f60b184bd1f66031c18f844d0da210fc09881ef152603b42f8855687ab080c2ad852700f60a741dd807b02c61134227843f03de4bac30b8c5707aa13f427c90590aea0e6214ec29d0e0118ae2408a1a84d72a4c85b8231051104d66b181351b963a4c041826a826b2d5c6e08e531c72379c01d813517b114b66e48eb11c8214b4755459384e627fa296c0850c551106274859c8343080c0d0807b014a0bf422082f9253e3a3c83780dc8883080c2ad81a105f211040d082d1057601ec17e80a5040601a40bec3bb0ca619340be826915b911060d082f9088113462a785511579110603d83bb034201ec220838b071e444c19a844f089a0c6414a82e505260bec2118fb50862129e0ab80ec8883080c0d0807b05fa0e2c9739240840b08143374261a59e439a0eec4fd04c5068637d81dd0342110403d82030486098420bc55b01b90c4687d852c83ef2a4c1f941dd8342110426883f3060e0bb41218203062207720d0c07b0776110403d84d1040606849718acd024e435482c81f71fde150437e8e8e83ef444c253844c8343110410181f70fe2322c2c9866d0ce6105c0d080dc8b274a7c7478fef01b907de220807b04060c742c986730b2e162437e841703ee03722c9c203253e110403d838b25ce069c096444185a601ec268828b0c6a164c18382ed08821e14169807b09a2080c1dd81dc8e2b099454641dd8b160774368844d089e41ac62b83d50cb2000c00b471184d22a222d4cf3b07f23cd22c9c44105a60c7403d820325c62b3409382ab25ae41641dd8127052612b48b9859309d216a22dad11305a62df402385b50e1f0eec31644418516110403d84d105a618d621f924888830a4c14a82d3063a01ec268820303ba0aac15486fd0c6a166412182ed0b160c44387906f23c60eec36884408e1f01640ee83bb03de40e41aa80168c6b080c94f8e8f23aa0eec8bf82d305520aac15d92551c06358c2a8863484d7372c6fd8e43006e09aa384c48114dd1346101855b07161342130d0d500b242dc063826089a3134406e84d10e0a01ec96787088e1b07bc27c4709a5d64902382cead0f0a3c12268c2030ab6134437dc3bb00f5134637d82d3052a0a2c149858b0b3213440238c31097a0b72268c2d3053a1c043c2838f09a208545bd47019efe1c0237dc2d304060a54145829300f622c4155870500861bea382c6d1063a0a74159859d0a0a13a42918701024e164c56685a920b1))) (q (q (ReplayFast.packedGroup 6 0xf04871825c84131934104812702090826326801f05c60a2c156843f071608248c18e8f075a0d6430a42e38c9a0b4c156c2e5096209768f6810483d714b425f83fb07f24bea0b1c2ab03e904168e7820b1ad502368e7820b03d5008e08282bb05160ab4168808d07620eec1de8163159a097427a8ee105ce185c0114163970e47641d8828b07760b441de80c702c614ec8e682ab00ca07bc199852705c6010c17884c509964162171c30d0da20b8c16f856e86670eec1de80d506fe18b410582e085cf0ef41dd84f501aa0dfc34b922f05c1041617682bb05160ab4168808d07620eec1248b87020a09745b2860f0c5a185c1cc410585760a2c15682d1011a2e1c8ec82491a660eec1de83070da20bb4119853b05ce0ccc027852702090cce1d883bb066514ee96686a30ad10cce5c382ab00ca0cb60bf860e811b0ec41dd83bd01560e441c6802325c6082c032808d0ca1008e27a8e4f1c0a3a947768eef1d7a3b9c01e8022855b0b4c0e582ad0c763542156c2d3065a0bf417280a507760e141c8838d1aa2183c77e83330a760ab22b7c2ab0add1a5e1de80d5089a13d417041298a9e2f0a082c129020a0c4212ec52b04b9190e7608d6f06ce3bba2cec40f08260e622b9c68b2489151e339866d0a8d0b867b882e11bc910863218af484a3351c6d38d2d1ab904161288104883f107c1c4842081ff10c407f43cf82ca0f3c33e4143877a28d458d814316410b861708e6e8a2f3f9494042e183ae3d620cfc59d0a2d0246048819f0ae60b82096c3bd0259040e08181528cff019430a467ba4fe2c1a33acb1b0a962c722b7c56f033119be940911b0be9194630a8e6516ae1672105c551041508ae01282488127040404941358d3a1a4c09a40938126118c11545ad8b5a1942307c60f0cae1a5a31dc31923b21b542d244f58aa2153c31d43c7878e13d2334c3c70cd206e44ff444183621102334c3c709ea292a2e2c5c5153916762ce924c8a8f16242a344f5838213d22b5c3f507d23b7212fd03b0ad6097a1a6c9d113ba274c4f1834d13c1199e5688a7315820dbc5654653896612dc25c8b9a8ca3199c6d9464d871619262ca80248c831ac4829433383ea40f47ea864883c33b5c1f78eea83bb058c0ee41158d7e045207dc1e101f504ce0ef813282930b1c0a44067801e019a0c5c33303150af628e82bc87c31a842d7426b8f9e09aa1cdc39b09d20f8209cc2cf027108b604191391fb608b220bc1bd082d18ee5df80df171d14c634a85308c6b00ec8bd462f8cf62cc2314c61b1d1a00a2306cd891af20fbc6bf45fb8d72170a02ecefd1f22017209dc3c30275151696292dc873745040a7839a8a670e2c012c047004914062018ec8897705cc0b481aa8867188c0908f5088331a5429990c6864b10642fd8bd2848f3b347b58d6e804b156c01241e38976372a012c1e3077600940f182f90c2a17d4226843325d64a0a012c55b05f2090c12381e301aa0c942a48e65004a311c1498295097e14b43d690ef0e4d0c960f18247170e090c27283250dea14ac14592bb0a02005a156c44d1f6a15120f1c55b03c60ab430a82f913d5181e1b08d728b5336646d283611b150ab62cc82430b52354212ec43f0559078e1218247049616641c7838304ba1854732829305160a5429681e304261f5a272d03909c9033e6dd80cf01a60d6a2f8ce7f1dcd139612e806509ca495a2dbd077084916d61798e7518c635222d6c221042a350a2d4c25d0a55167611082151a75164e75b8ec107d63aea2c3d1891e4515f601a803f1a35145e7218ebd0436358227dc5170339078e10a822103c50e6e1f0914109e20e6a12ed03900ca13ec754825c873b0e747ca41f39c9a3b9c10d8d6880bb14ac0f9903d00ba0eaa2baca71090228822abc5a30f89034606680d08a2f05d40b5818e872b145c1ca8fc48a8b46d4233453f8a9a383203bc38300ed14ce34e86a30a8d14c634e86a30d4e151a1cbc67516ee0b3c1cb452d9b2e3d4c79083651e7513f60378d9289ef281424089c681b3036485a417d82fa4142217cbe70afd043e0099200817b158483040af821e02bc05e42a3885e0a8a277cb571a7113ae2b1800489a335a476383631d7512f605685028977374c1b38d0e894f11f403682388137151404d447d93a6037c4ee410f9e02043c6bc4461807615f2220c1b31375105e0e081b71361001628980051f8910562d68a47059e2e02205c40b05921a92205c9b7059626fa1cbc67514890cd628f8f6c863b16cc18842c5815a013a15bc51f2219082e2a78b20840b019415b41f7843e36ba050c0a103ee028410e82048053082c32880291a6105be0b78a37058a289215bc5af06b246c429f82b685870ef4060847c856714e47f1429d81ee44fa135c60d09ba181a11bc1bb2035044e08b8112845f09e40a942098b6e12b2102cd67042e392a101c38b1b0d07de33f8d40834b360c32f8d86834313dc22040e781ce3f12023c397008d009e0bb802682fb19ac0f3416f859e0b0c56f415798fe28d209ac521056619a42ce408d9b8602342d4412d824e416456640bb8176381a073c041053903762a8854f171d02366e191a707ee3dda03cc31d0b0d01660b782730e21011e0ab80e700b20cbc0468b7d008e01e403d8057240e1a540bf408d82ae016417d832f0632039c03d8415014a) (ReplayFast.packedGroup 6 0x18e1bb806285130ddc14441ff86ee07fa0a8c37702a103161bb80c483cf0ddc0f341ab86ee06aa07bc37701ed06661bb8198831f0ddc0c740ff86ee03fa08dc401023510f621e83d308d10af61bb82bc896312040db91011e1a42c21e3c3f7078d1046208909e895b466c265449f8372425a0eed1d303b91256138827313c60ef459144779c66152c2b944418f623c2c3d78747088242c2239ca430bf211c630f880a839b0734965435382460d4a228c1b9092911068a390a282570afc095435186ee10b41a84419808e35421e3c3f508a10e9e18b855686bb12a4227431f8bd244d2185c42d25590a8e2168c7280470ef42ad802284b72ccc1338a04847706d45a641df8d3e13041fb8f6e803b006400e41cf8a223f1a0e2c1bb039d026e221809a835319a426183c6830b06dc2204003877a000a0b8c17106ee0c2a0bec2a3035103b6338817c80cf0714297401d803a019a051c481011f44041b78a430f6215dc1148f0b10be092203cc0250bb500860d881b3036a26da001c003048606148b98535008619cc336856d0bd644f40ef854700f200840764003848644f405181df030a45cc23b866d0ce60bc45d4808f0032000c1c584190d3636720c2c18501470eec051859b0146096c11d831f0ada077c09384708147096c12180a284b70d741d3823b04b60c7c2b681df08e3165c23884ac88bf0ec433f43a786ba0e9c11d435d848615b42fe823b018e0ec41ae845f00ca35421aed1730a4615b42fe8245808e185211dc56d048608ec23980191d1e45cc29183b106ba17f402382450c2a072c56644738b360bc485044718a621132058c02d0162342a20cc5970b121064256446d8a1a1e443e3854f1f8d1166288863688a337bc0238d2f0426382221cc44b091611321f1d1df17590f163f880ae86ef011c21c4339808e00a2199c03f0dfd058e34e86950006058a194c07103761b042a78e25039d027e7fd87270dd61c843c880390ac202141bb9061013e11445d7426b9f5e09ac3b143259c76011c6ac82131d290c667b6802885ef14dc964913485d3011439d41978d921b148c1413385a2186a051ce8f05d215541c98047032e47641d880d507060e2c0d082f700ca028c09985050a9239946238fc50e4e1bac1f182130b51028e093812d20b2072c05142f78aaa3542174c025253e08da173c2fb00f909162b6824524d90b8e8048e62855b168c38b427780f600a207fc0ff031d09be1d6809484bb1d841a341e18b2615ac0f04257807200cc6874237808e186a113c6cd1bed0616023851b0c1d038e13b826c80fb01f450a40b58ebe0d1a03ec237150601f45408227150e1ad40de8e5d0f761d6c05a845d039e29cc0528a76816b270c036807d1502089c54386b5046e2a0c72e87b50faa04bc3d98773116a153c0c288b70b8e038c1b58fd9016a18d211bca8500fa0ef44e18a81044e2a1c11b8a7d024601ac1679266846f0ef44e1807d1502089c54386b5037a13343d7879d00d60b3c807926714ea060c1138a8700fa2a04198834f18ae43a41e18fb514fe449c8164227950a01f454082fd20aa29da0c2c9c300d601f454081bd150622d435f9013223242947a6854f0f5e1ed41a78a7314f21c5c3ce812f1f221a1c45b836d06f6061453f847108b1073e13982c9065102de02380a080fb2a1403e8a730776270c17180b70b4609bc2e5407d80fa29dc0e782cd1509073e03e8a77039e270c1138a7d024640fc3838755078a2a0c03681bb076629e405c863c839f01f453b81bb044e29f41de8a83059209cc11b87550e0e048c69b407d84ae073c36783b915062a1412e89c3018e098c7ca8ef303ca0a8403e8a7484bb0ee45418a85044e15ec53e4227950a089c1dc8a8304ba09cc53b425d950622d413480a514e5089e113825d138609b453b82e3138601b42de854b067229d403d855b059e0b446c2425d877a2a0c2d0825c844f089c4e183bd15061aac2a587d30e561f9c15683bd15061ae42a5910714ea01c416782e71e95089e1138a7506720b8a113c26d14ee089c173c1e52285089e03683b91506082c35582cf0e5a089a171c3b9150509b60dc806d0d7a0b34866855c84af167c0938a8504da2a0c1de85b10b66270c53c8a730172285403681b91f521bcc37787070f2e1cd419f909904ae29d453e81e50b5e0aec17b914314ed09b6542854b024e167c50a826d055b29dc0dd82cd024909b60938a850b3e1aac3e987e70a961ae450a910714ea1cac03882cf1e9611b40f2914314f909761da8a7884a702e47d482e90ddd08261369233093d046e28e811a83eb01ec05041eb8772113a0c8cdb11acd033e1f48c3a8137122c1e985cd09ae1a740c8408d8486023404d8243187a02340ef8547095a033c2b681df21ba49c400c84190755033e0678f90813716e446d408d875e45ca012c38b0136175403d808d063e0c6401291970d3614dc192409b87160234326831f06322b140238612811b193404685d504a5023603d82950726023404d8293071e0e2c1d7806503d61942046c09b0c9a0a4c046838b07060e3c1e082bb00ba0b44153918309ea48f2046c64d01360e2c0469183075a19fa046c64d01360b4417e82e51d1e0e0c0fc81f50032092c5d4808c8137183c14982090bae17441c583b9089e11341c7847309da026a104c64d0412)) (q (ReplayFast.packedGroup 6 0xf9c187842d08620f34174804502ea05ac06481ab00e90f36049838102aa143c25c8c51079903f625c84b509664aac5d140d9890a0ed41b981550126025c65f8377007640bc67380d917be0ba40038309197e05542598c97060a049c58f80fd0731036601d84b906c6334c64b806301b2337a242c3b506e605540498097000e18042ee8cbf06ee00ec8178ce7197e0e640318cd308920eec242836317bd121600f82e91f6e12ec2b24449896a12cc224837b1775112625c84b3174110ae174842d079b2f6c1b18cca876b0dcc0498389097201fe6298ffb0e421e441ba807e86e70f9c0aa80930a1e12e432f83f507d60fe41b9819d196e0dfc1cdcc5119b10dce1fa865f0a1e12e465d837f18a2336a0cec09302aa197c237850f012e12e40ce837307360dfc10f439b89720dfc88684e9226a31446654373800e32c40318398833b197c287819d183230fc32f8c8f06e6084c5eb4373896a12cc174815909120b6e2628ffa833b0dfc25c819d043f314460f419d856e12e46288ce1008e0d945ed4093800e05540498cc5033a0f9c62e83891a020fe461682b724fa3412042c085097212d48b38280833b001c0498cc506fe338c0ce851f1a0a3174003927c833b02140038093198a055425c84b506e61df43b587a924ba33ac94c8c2d05020e246804093800e33dc0aa8515000e067466b821f19d610b40318ce304220f9c1fa830f1a01018e21683a306b6194c04984d500c5087e00381550a2a0fbc108925d19c61dac1c08763079a34020d0cc4324b90676003836302fb011c5f4407f86fe337a003c38b000e055410f839317f648c43c08729085630fa003c2db043e0e0c0aa8515000e08441f383ef07ea0e3c1bb8ce700fe334c89a842d09e213fc1af839b033901fe1b0836319fe0e945ef400785b6087c03f817d072605545f6800707ea0e3c60440078966001c60484cf081e2c12003c4b9096a12dc25982d50ebe1d8c3b487910f1a1ea41b9837124ba121400384df1806196c1ab81a117fd0b6e10f838b072605541c78cbb0a2a4a341088c0485ab30ec5f8421f80fe0e2c1c1817d072605546008cb3183e087c1c78cde843f12d425983cd07ea1d7c3b1878d0f5249742438cd902b2087c665836317b60ba426b421f843e0fd41e6875f0f1a497466c865b19b6068689a842d09e211240d0407f87160e0c0be839302aa12d4259807f05aa32cc1fd84fa85ab05541c9817d07060e2c03f83b50a1213b429183b50a1201fc276850c850312d425991dc80ff12e425a8bfb18023ebc3af87370f22021c1b9837117ea01fc2af823d05aa0b6c1408bf6876b14bc2888bfb1802302c28d85d5071e3ebc604875f0ec61e443d48087076a2fd432d91728a2314bc25a84b30a2232cc27dc38f1f5e337c27d87628a5f0fec291c3f9071e32fa288c50d0a2a0842286c4b509660e3c9189285197d13ee0ad856689db0fec1084447896a12cc5ed928717bd087e25a84b3079a0fd4800417d871605f2017c08524623e940174211a4623efc8e3417d8c9205f410884ed1945084610f8649088e05f4108815489af145401d83470ebe1e449188cda8423145401d8383068e1d7c3c89231194e00ec28a8383068e1d7c3c892310422312210fc21f0baa156a10fc3930c922fe4605821f02f9111e1c9815502fa111c26b8bfa89db084461f44d7870632cc04292310f021bb401784cb808e2f5a223c3f5071e30241c18cdf24621e04394842b18a505f6223815481fb0f9c1f7837719ce33bc07e84d302f9131639487aa888f30e41c7838b192e38d4647444188822f341118c588883086410b8be4876b12d4259848486ef0fd41fd8c28864b09c41338b2c8387070c91f41cf86ea070e7c381ce82ab31840aa8213193d05565f58fff074a3422081c083010a0c92062c103088d02a6054804705762e1c8ec91cd018a031c0aa906d005105062dd81410496070a09ec06d03721ecc3da8707025e04f40c4849e86531204220420d967e0ca44f3820d166a28f40dc8377167a1ae47a6437787720ed2106cb3f06ee2cec1d784cb0652279c35d83d90f761d6c1068b2b0eee28f21dacb3f16760ca44f38331069e1274593855100de070435d8a3d089e0b3c7d190e916710dde1bb83b316790dde19489e700de09d42de855b167e152c0238d6a8653135c0e1c3b5060e070a0e2c2730651070e1da80c7008e029c1bb83bd0776070c27d8273038a13b47fe41c58d8613140e244fb8642297c16492d88387070c1de8bad14ba09cc82e87570faa0b2413983290d5a07948718b9688770b2406f41c3838606ec52e43b586ee0ef458386c1145a07143ab87d50eb21edc356843b15f20ed4582406780ce4732276c62b14c5135e26b83bb1675135e26b8b4109da0ddc8558a8b060a2b1a276c37709da28f226bca3d06ee135c276c2cd167d135e1bb83bd167a1b0451e81bb06420c1c33d90b2898b1d643db843a86ef0ddc26280a509970be456344c5877a2dfc2a58a47077a156c03883bb089e011c6d743779702029459f4105860e0ee42ad83bb05fa460c03dc07b020906ce03e81b50366274a011c377004503261bb80c889770ddc25d429d86ee0a72261c37709f505f61bb817c81db0ddc076406786ee019a09ac377026913061bb84c485730ddc15c446986ee1692191c3770645) (ReplayFast.packedGroup 6 0x312c1b285e91fd210b4622408799c2341403f8c58805f03641bf80d9003a00bc64980870716338a043c08717b6084c6244087800e431460f838919be056c8848f1107ce33640798c48805f001c862802f07120e2c0728c2c805f001c25c8389005e0f9c203808519ce476c3c7877b06ea021c6808c890baa0752017c00707124314884838b01ca2fa40178c9c81cb001c25c84b509660dd403f877d1822314c3d4815b010a12241f3865b0579036606c8c6d191e07f461f40d9a4c2330c05ac53920a2001a053c6930879024e1f691da80eb14742ec805783ce156202ac491029e07240bd4035a4623e9430440318bc603d41e8401d803a2fb4013c299000d007600384b9096a00741f3802717f600fc0188c0d0706300460284011806476c3c7876b0ef61d8c1b884db068d00c60138bfb007e00741f380070fc61d7c3c691db180610046024027803a0f9c00384071806476c3c7877b06fe300491f838b181900760038c05003a302c15e8105089d007600e8bff004e0d845fd4027800e44241b28bc6803b00745e3836717f60dfc1c58c0117e23034236923e803b301400e8c09000e12dc259910917f60fdc0a3875f0f1a476c601842d22760eb45d2401d803a0e245fd401d803a001c1f88c03180a009c60586790579009e267836124562ffa00ec38917f600fc1c08c01071e0324606400780ea0074013800707123022003c075004e00c45f68007181a00740aa83f921860dfc6004031804e01d40188c03000e303400e8155071246846044031803a01d40038027181a055425a84b317e200c45e3838906fe3024600865f247e30143be82e90f520564244403180ea009c00e8409056e086c6054027871a007603a800702aa00740138bfb198a30fc01887211f9900c63c88385005748fc6594027804e0074049800702aa0fd41f7928d1a02339c6298fcd0e421e441b1923f19a6018c66f40278126009c00e8035033a00c40158007070a085c02a8d010192337a02ac155000e05e41498cae8063024c013801d006a0674003815500aa0d8c3c6803124ba0e140ba80d919d60954641820118b90156013801d006a055428a80b48063001c0aa8cd302f2335a015c00702aa314c0bc8c5c804f024c03a800702aa2fec662802b197d00760498075000e05540138bfb198a32fc00e802ba1860e14659401d804e2f5c0498cbf00ea2fec00e815507f20fac65d8c19006232da013c01d01260554013802b07ea0fbc1bb928d17be339c018d0f105d2015c02a81708057009c0498007005634046298041019206aa015c00702aa00c401f802a80630074018800702aa31746088bcd248e43c488587a500b630cc3b48053188900c60038155008200ae0bc817c804f0554049807518120fd40ce804117e1007600e802700ea011c5e34027897212cc1dd83b101562bea00ec031012601d4003815500d203a45fd8cc5197e3064072865f009200740158cb7004e32ea015d1a102a9009e39d8403014e0c24585401d812600c4074807517f6306407280eb01ee001c6628155197e197c03484b707ce0fac013829d197632dc0b380a700560c24191801d162503a603a815501d2068410f83f507de0ddc6048ce7009205dc39d421f806a05540ce80c902f206ae1c28cde82f314540bc41a1806a0554946819d019203fe1c28cda81d3001c6168cf7000e01d460681551a020fd402480e501d601a425a84b701d233ac39d840302ce029c07f8b0307b62c02074c155000e34041fa80350a2a0682018c0e9012600c46478221066e330a018c03102aa041c1bb8515000e12d41a3875f0f1a0d8c95a817519ee335c675842d077e0d9c682417582aa14541a387630f5203249238ce719be334c0318cee81d3041c049800702aa05d41bb803f033a03a45f480c9070a2f6a0cec1550a2a01d40038c0d181205e612e924682eb01d45fd80e917ad0366003815519ee309466d803f07f603267f6923e812701d4003815507220e046068bfb180248fc3c8875f1f5e2fb416a807502aa0fbc6018c0517e201d4149817917f20ba410b8bc680eb0554049850f00ea032401d902f068e08443b187a9248e036466c838119cd036603a80c902aa024c2878211096a12dc25980d902ea0e0460f840519b6133c5d38ba5093210aa0bac03b0a1e0d1c3b187a9248e1d9c0b5c7291ff6314a06cc155012601d4064803b0a1e0d1c3b387290f5a1d8c3d4924701b20e0462940d98076143c1a387670e521eb41088c48819301d40498155019203641bf838902d6041c0ba416b819203641c4837f19be05ac60f8409033a336a0bacc4919be307c92384c50f5905ae06c80c900ea024c0aa816b19b249743c787a7248e0e2466f416b86fe036207ec4b90966194c1e98b9681b3032465980750126055461f8381197e0b6c92340c980ea055404984b906ea1e0439480c91ff630fa064c38909720dd43be87a9248e314c03fc4b901b101d6049815509720dcc03a80c9251a01fc65f40c980ea024c064838901fa0e0465940fd897230fc06cc37518ea1e02064c68f097206040c6868300760e0466d90b50212073a03ac1550126143c1da848501b201d425c838118a232ca03ac48501b20554049850f097200ec81783fb01920e0403a821e819312e41c0839a80a712e425b805280eb121406c84cf01fa)))) (q (q (q (ReplayFast.packedGroup 6 0x246158383185a3f64046875e80130074009803b097212d425b84b302b6121c3d287ab0f521da43818763238e13641ab80090221021e03f800300260074043805b19a60d8467f80c90ed20e0c3af8fd91a01016e00084d30006001c1d1805b23a244ec7e782b903fe110c94e864b0c31021e5ef8c53000e086c67f851d1eda325c0fe8c7a80ff004c03f83f707e233bc673808719a6029c009807f07ee33bc1f88ce7010e334c00383e7003a0af433b809b019205ac3b740c9800e014c8de8c7a80ff009c0098c29184a0fa46108087183a00bc03f8c2a811b1da402991bd1829021e031800280ff001c1f380ed0579000e0018027003a004c00384b5096601fc66f8c1f19b6056c1fb80eb090e1ea43b181471fb2338467185d50cee046a03fc003004e0074009803b000e12d425b92310efa1e443b587a90ebe01fc04380c9042230ec07284dd079202342ea86770236312a046c013003a0844285802719fe0a0461540878002135400180270026001c1f3808d18520fa461080e118560d9c5e48361010e3072070c00300260d0c0708006811b0f9c00180130686001c1fb83f119ce023467f80e1857a19dc1cc408d800213540018013000e0d9c5ef836119a6021e216913b07520d4203fc027002600746778c2507ee0a0201ac3f123b5000e000848d0006000425c84b5075a2e52001c003000212e425a83ad094a2a8a001c001000e17dc34484b9096a061c3418679075a2e7c3748a52800312d4259800109722e743478181031a1a0c1d883af141604245dc40018026001c2fb86890972061c0c0818d0d0612cc000846f0702124c24b8003211200d45cb8bb116d20ec41d78a07175a19943fe87f30ff61bdc3a387d505b208a481c820d07c62edc1b380e0806b000424b8493071e0e04013801d000e00d460f8c2d246215843c882bd0f8e30ac7e58c16806b000c000838f0702004c1a1801d254e0fc466c807f1895000e0008497070200d400384b9096e12cc1e1800315622a941d780f702360412001c00109261a3c0c0818d0d0612cc00180fd07620ebc50381091759000e000838f0702009c00e80e9097212cc0868a5500260d140008497071e0e041d7846f0006009c0098343003a001c07380f30e42046c3c8923119c200bc665842d0871000e00e80130076001c2fb8689097206040c686831892313462e90b5039e046c6288c590cca17041b386f0800300042de8035004e004c00e84b9096a12dc25983af154a2bec2ca808d0006021c7ec84610ebe13843c683c91842056c6734087800612e4259803500020ebc5528013000e17dc344818703021a0c0438ba30d0a120c1f88ce6810f12e4259830715f5000e0098343000212e41d784b315f616541cc80fd05f22dd407184b9096600d45528653000e035c224859116a9000604380d5006a12e425983b1154a2bec52a8003011a0004071c3071745000625c84b3006a2a94013801d002600ec00385f70d1212d40c38683096e1ba407e8fd90f361d7c3b38b670f1a1bb45d0800117b236f41e5815b1841000e25c84b3006a0ec45528a5515f60354013801d002600ec00385f70d12061c34183830006166c0818ba3013a1ba437380fd0f2248c4075408780260d0c00384b709660f041bd8399010e2c3409a84650bd20f4c33b8624810f0be400983430d1e12e4259808715f62c6c57889dd06f60e642bb86b6811b009c046801c810f021c1bd83c0811b30b40ad8d00810f00d40098343000e17dc344868309660e6434085770b360f0404380e317822dbc5c486630fe61ffc3a3875b2146023485740e38d021a3c071827320f5038e00385f70d1e1a2434184b316be2e3433187f30ff61d1c3ea90a30b92023611490391419021e34784b313922adc35b8a96806b009c00e80130076001c2598159010e0ec41d780e30a420e0c1c7808d01ea053c0bd81c7207200d45068c9281eb038c2bb8087075e0ec434784b509662ee450586b7170a0bfc58a40e382b2004c00384b5096e12cc0718381093212bc2558bb5174e03d41f880f7057a041600e8013007600d46708cd9005e0de207bc01d002600ec01a8cda81eb009c00e8013007600d460f40e380260d0c1cc84b5010e0ec4259837b14160ebc5dc8159003a004c01d80070bee1a3c3468689030e1a0c071814d16da2eec2a586330fca1fac3a387d505b217ec19e85630459038e25a8087076212cc50583af1772009c0bd81c714ce2e140718bba81b30d846824087810e12d425984b9173a053c01380070bee1a340c0838102f629540e38b7517420b3461a40a7805e33fa04dc027002630b41fb8d00810f12d425984b9173a053c329802700260d0c00385f70d12060424d8ba309320e640bd857714aa071c06b8b7502562d52042c09b0d2a029a017c3610027007406c802f000e43141c4837f0716021c00991091e220f9c075808501cb039461640eb896a12cc66f8c1f23fa3362042d2310ac21df43c8876b0f8e3f2c60b808523b6339a009c007218a004c074cc1f185a01fc60840138712004c223821b18a6021462440e59a0202146714013800e14941f38f810026039466f8c5300fe3402072c3e7000e0fb407280eb0bd23fa4079842d01d20d94951807f17b503ce66d807f19ed03ae66c807f19d503a666b807f199503960038bcd189a) (ReplayFast.packedGroup 6 0xc0c286cd13c22ba458e8aff04ce01ac05c8acf003a3bcc0ca903b0452290c3a2401d828a0c4c15d926f003900360068a3480630d3c198400d8012003200ec06322f100364ef8ae7238247b40018127003a3e5413182291fc200c419782a100ba2bf405c800c80632c6c52182fd164500768e091ed000602cc06983c1001b2b9c0a2831313be0cbc168808715b900261de91e7077a28d40018047006a156c0994007814a000e00180310286049c00183bd159a002402590fb22c604b412c8047001a09cc0d38031003a48140de854d0c4e2bbc033807d235e1ecc395877301aa156c04c8007046d0266004800322c6079403890eb16ae0892004c0090005012e00183bd006200748b181e5006a48145a59224806b2b740ed8b2080630eec001c09909ce000c8c18031158a00d48ce80f6806b02642738031158a049c0078019003631a41ce40038006460c018810107720d72001d183006202642ea80ff066a049c0068197158a43ec27381ef000604041dc80471eda1414184865b0b7a092c5a881ad075e12b47f2804b006a032c22791cf0a020f9c05882510afe1f2c3e687650e520d1c7e28d3a8203011c04c80ff024e460c0188ac521f60cd42ea865b0b7a0ebc7f29235029615fc10987cd179e363a07fc09909ce460c562803101ef0bc47cd40998062460c0cb812722ad00c607b8a2901ee2bd40188af70c020b3c04c8af10aa20b8a07bc27101fe00c408089b313aa01f404c82ef069902661dc91828063011c0d380f700fa06cc0188af71452274c0358af50d6222f446091830b7a15447cf8fa315aa2bbc1dc8af1243e169c84790bf210642a4240861d069e042c04c8ae302da047c1418d74806301f40d3918304e2278c85583b9006103de8e78159034e1aa48c180ff0aa20404358810513a628a407b8e6915de040c57884cd211e42fc17187b3023a17fc3b9833321d504163588551230609c44d981bb1f46276408192130061040e36586dc8203125457b40ff93c209c457a40fd95fe28ac1668aea81ef06fc0dc8a2881eb0fec75e40f3875e19fa076c123037201b412940eb8d7a3cfa074c32507c9039e5a38209171903961b18dfc81c73f443d640e18bde08f206cc5850cf903261de848f05a61b3403c40b58f1618e2053c72509c21b6204dc0332175024e31885e6811b0abc2a081f900360a22000c001074d021e000845080ff00047c74069800241fa031c0010dbd016e00087c080ab19c4335819880a709b45784035a33200d47ca404ba30640ec5624035a072032c1e7403184e22772017c9d313ba27444ed86e120ad00368e1800c80571a7c0ef83c71c45009e22681f4802726cc13f80130f66009c17e89e2804f440417340138c460b1c09086bb0e0e1d043f3911f256e0a92003c2bb024e001c009802713ba273409189d90c620b444e98e21215627444f181ad2305009e00382d1077a004c08681b1057600744e6847f098e060c806401d963609cc5784013800e26cc1688009877a489c51a4007800e26cc1de8a3502ae09cc0528a28800f0aec023800713ba0ef458d827304d22bc40528aca800f04340d889cd08fe060c09084c7139e1ec41de8f0b15ba057c1398269012e2b5436a8abe800714740ff84f88003001c017851d000614dc00080130aa6018c00e8008800300ac0008027000600bc0158537000e147400085530b7a070c07f402b803a00bc00180070a3a14dc2a98063001300bc1de801f000614dc003851d000212e425a84b3070a0ee41d7840d1739000e0048c45001200040158009000200bc1c68cb10082333c0018cd7000e00c466685e9009610049528ccb0cb602fa018c00900020e346588007019e1d7c3c68035006230741488ca0805f0024000802f00a60024017808719a900be02a805b00d200bc2208cac805f021c017805a80ab016c02a802f802600bc661821b187d018e00e80070bd2100421682a300c60f7400d8101209a15c41af402f805e000202ac05b00aa001c00e8297010e33fc615808d00fe33a2046cc59006a1dac3b180ce810f0d9c02dc007052a016a03fc401085a112a02dc0090002016c5ea86051949016e220805b001201fc10c8c4480ff1814000405b8012000466a860517c901561b38cf280a70e34658402b8722334a013c39319ed004e0098cba80130024023805a8013009c1b18009009602d401580530eda1dec91f804717b500ae0238bd0804f001c004851d002600ac3bc86d700a63db46364009800200241c9801300a90026009802700960d84670923f00121de202dc01300b6000c662405b86c6000c5f4405581b23312015c00107260e140158cc480970e14000402f80961044003402799860d94265401d87220002009c38d0001002636b805306c6001c1b0804717ca46f45e84003872600060018381004e00246128001001201fc013801d09720eb40098055005e021402d8a9e805f009c000801300aa0eb4004801d097212dc02d8aa080270004017800900060074137801300b7056c677401380fe004c00e8fd90ec61ea425a84b3090e1634644402f8012000c1c18cf6801301fc001801d002612d42598087001200bc0ad84870f4a1ea43c6876301263f641c1800319ae018c675402f804e004c0038c1d00b62f241b38c2b0a3a40d2004c01d0026000c0138007005e)) (q (ReplayFast.packedGroup 6 0x11c1c8810f01820b0c75f860301b20594836808b00d20e745ab802d09d63a4a017c3af00ca1b142ea80550a7241440b283b9060e026400d84e705e200bc25680e109520312017c5d500aa14e482882f1075e01941dc83070132006c27383bd0ba6447436282b3005e195414d402f80ca059413c808d0caa0c2403e82fd00061304017839900d24a84037837d16ae3edc6b0405580aa0e3418483bd00ae0c1c00180c1075e145a02bc309077a0c1c2224055801a015c02a830700060a4c34c40578cd601d202ac5d30d8a147c02b869d00aa17541c4837f060e000c1a4404394be010c07c80d316fd02160e08e5d010a04da021c00905f2002452f8b7f03760414555804317660bb45b583bb01462eb2084c02504910416182800881f30c845048b7f059209c407c83ad208e2e643ac86f708a9040e0de871681f3037c5d64013885a004a012c0f9004904062d681f281f30ef429983bd01f203fe2ad841881f3115c02380030716117a07bc0b700f2009207ac52b1dfa43441f08faa81db03b43038d7681db0d8c1b38ef881a70be40044043860e0022009c35906b613c4009400980122bcc07b8b2300862c3c590862101da2c6c51a812301f203fc1688add01ea01f41a084810f6645ac383874101a64b9207ac00901e903fe07c80ed0086113403340f9a4222c8207bc0f700132c8451a8043161e002489b40ed946a010c587800907760eb44ef80ed15f9010e0218a3481b7438488840438086036c07ac2fb15e5036e92f804301b61b3c36e830901ea00544ef40f5960e2c8c59086010d6206e403680f505d62b7207ac2c70865036e0048af3164209b415a404380fa010c59180db15e603e456e82bf01ea07a458340f5a1562c6c07a8009215e1d4c3ef87590e9e1c4c23d83152442482c32385f707862c6c0838443083d03e65908043164601f400480db15e642bc3ac87b706820b344ea8b1b160e110c00e8fab02762c5a07ac01d162d036e06d832f01b6010c591807d05a22b7459081af24462c1a06dc043164601f458d86b516420d043d987070e821f9c06d82d101e9036e0218b23163601f459083410f5e1d1c3d987e70e821c1c35a80db01eb2b748948623256e4b9206dc0db02a502160c490248087002459080f91636010c5838da3039a2bcc13689de80872c8403e81b100120bf45798085027e0c9c23c8755162e1c1c590807d021a03e458d86c701ea192c0cc80430272277a07ccb210012398c3dd875b0eee03de17e8af281eb01f4004863115ba2c8409082c705fa2bcc11d87550e0e18fc58380f506762c6a07ac1cd067e277a06dc27905060b5c57340d38446083c15240cb9dde03d470240bb9ada088410a8d4681631fc41698066813701b420d849e8133156c14a83a50036000c14980991a6a35846b792591a3902661de91ce811b1a5404640918d7214fa043c2c903890136020809a803b110c00e404587f609aa01dc5b304bd005603c9206802306fc0dc8a4c801f0a4c1468117008a186c014800f233a054c0078011008a0134225866e80230a4c00780150022044c0018045009a0be4014828d0076467477e83c48077054c01490d1089600346ce40058076001468883931b0e09046a98d790b7a34e402084ea8077000c6af40058bda35e469c803b0486361c6bc8519005214e42de830716ae3f1400283e70e4615843e48d7d0afe0ee48288d890c1a197c22d8d82810b1af435c8af280f30be41dd81cb077a0b4405280470006156c1058ee11aa203e42348163033605fc30a405f87fa44d42788435225a017c261406987ce380c7fb81e080cf3ab40338d81074a0982033c64f1d5901861a582c4809714e403085830ab600340fc81310bcd00fe0b48173031d00d6020857c806300fc01e8e72803b122c042401b87160e3400e851f0ba6176402b824905be156434e837f0712006c929809100223e041ff8467060e3f5200dc51f0ba6176402b8f6d206e1a741dc801b04c5007688e84e70a3e3db42e985d900ae00742d582df03b900767c1838d0712000c1c583a51a16147c2ac85291eda16f41bf801d18e23e041f383ff03a602ec27591ff000900761dc858e8037068c0bf401380363fa2006c3a50141001e6fc8de90426011c68f4003801216f400391ed04964704006800304ea277413a882d0d720bf417282fb13c6274403e814522020bd41b784290f5e17e42ff85bf002601a2003c00d0012000c17e800718fe09a4567854d059e2b444568acb05f60b9403e8ac10cce0514214848105ea143c239916a802711c4521400d801a004c00482751c6e000a009cc7f001100361dd800904ea000c19782bb0b7a470435c854d05f60b4403e89cf0362473c7d0400980060b94004807d05f6000a004c009001a0ee40098a371366289c519925b0d76007451583d90f661ebc3b9879d146626cc51b91cf066212742a89041069e289451790e918ae41ac1e18a3108ea39b200ec03101b5004e00683af001200341dc8003008e049c00e82cf006a27444ee8013028a1aec4e782d100520bf44f1834109020dbc32284290f5e4a442bb80370e8e4acc16c833508b2473c6bc403587720074167806b006a099c00186cd024e01e4168812709ce012c7cd8acb03b62afa025c53901c20aca01ac0470052028422783e724960cd42778d78803b) (ReplayFast.packedGroup 6 0x27c205bc001138d02d600089ca815700044d840a98002283a052c0011421027600089b6812300044ff408f8002280a043c0011409021600089fc803f000400f402f805e1602041c5e10636472a040c6010dd101fe7538e43042e358203ec1f90c62140a03cc02900ca141a031c0ed1dee3bd41b28d7080a706a4210847d0472129c0298e630f6a04bc06d405d802a2d6202cc38300b901567768eef0cbe3b9a01bc0cb1ac5005602385950029008e0b08ad706ce4be200ac0030716020401283af00ca0ce2000c3b100020c1c00182fd01520eec6a783bd001201f404780fd0cc246bc2d087bb1c661d6c82f8af48003005400080a9077a01640528023006e01fc5c840378046005402c8037241602941de83d4806f008c00a80a9077a01e40118059014a02a400a920900a9008e00a803700c63ff40318059076200dc00a80a50152153c1dd8d4f018e020c24080850b3e16841318023143102166a780d90249020e38b859f0b42098c0118a5880c701641d8803700c6029400a80a9010602145288b790a9e1684081408380020ec401b8015077a016405283a101520eec6a790210f6a1f542a791590b8e167c2d0857704622de4548808716b500de2a7827300c601640528b9304e6018c00a83bd00b202941d080a90776353c00080ab010a408404187b70aee0bb454d803716c5021e05483bb014a353c0008329002902162408a9a810744ac343902a80c7005402c80a501521534031808301b20b3c50b910109021ed43ea8085043a1fc415d83bb008e0ef41d8855b040a034c30b8db2810b1b4c1d88396810702a41dd8059014a353c00a847700b2018c00a80a9077602946a7854d0c4e09cc0418a171492440424087b30fce153404283bb008e0ef41d8855b08320b040328a4102da2b62041c0150a9a018c1de8001010a011c06a8e6305c61b6c2bb865f076202ac2ad841900ca15340388ad9070202da031c54d00b2029400a80a907764bbc031827314a2398c17186db0f661ebc28787e70f0602d430e861f12c2257452883b1086e2de42b08fc3031241a2031c3bb1a9e4bbc23b4059802a02a4031809d0106016413980de81070be400040598d7e0eec1de8d4f010640843d987b50ee61f9c3ea80eb010e0244134805911d62cc42a68301016a1b6c30f85792522062c08240918776024408a8b308123153405a868b0d55021e5c980911665020e1dd8d4f077a020c1d8808701ba12040708716813b018c00a800101520eec1de82f91a9e036404e80830762021c24080e6813b02a400a806300020be406c83bb1a9e1afc81087b50faa03ac167862f04d20272075ca3b0122293a06cc27305960b242ba8ffc813b168c2a79158810f285c22e8a8881070f7c240805880f30b243848a1e80c700541de800101520be41ea805500c602a400a800105f20ef41ea805500f201fe54c8481011a0bb45b04079a1562af402c833a80c72e445e18b4904ca0cea02ac3bd143e29bc8558a4c802b000417c8014806f1d2c83890a2804707940434015802a02a41dd8d4f0046292c53580d90b420ec452a4023802a008c1dd8b8b0a9a021402383bd0ab601c46c98daf089e303c6a2402381520054000827307760a3c6a780230a9e0492011c3bb1a9e0a3c80d86870b3e168c0118b45046241645b88229220a2ae2011c3bb051e128200ac3bb077a2f045c480a9156e29a400082c9049a1d443a3801516860eec1de80a9156e021401182ed16de428c114822b20720152011c3bb077a02a455b8085008e0bb45b790a30452139419b80ae80030ef40008008802b0eec1de8a6900e20b240548ab70362011c5df855b0aa21cf40758d850bee041c01280228003000400180a9006e029403c801505ca1abc03f403780060eec1d88afb0b42153c578827b209e2872000c00301520ef4004807d036e000401b8af7014a2c94568854d055900de21d8a388003000400180a900fa44043dd875b215e0b941d8810e8003000c054807d22021eec3ad90af0f6a1f541de80090d7e00dc18681cb000100de1de800915c6029457480911581000688087b10fbe3c2c3d787470f6e12040db804701aa0c4c1b78a43096219140a2900b05ae025c041877f006e03c4077809d01661b9c031872f0e6e46fc8c6829f000101fe1dd83bd001201f45728acb163e168c3228313163a19d4355807f0fa218843118747161a2b6c11782d6822336b41c885e4821f02a41de80090776353c5788aeb0b4238cc57a410d852a4a4a054c2fb008e0c14086800301520eec085c10b1abd0436023802505260a5401140fb883202641cf40b79b6e34646d281d71a8902161c683bb016e0e2c1bf8085077a03ea085c071047104162a7836b022a01c451d40fb8ab602dc1dd8237255203ea073c54f01c21c5c07340fb808e0e2c01140f985be196205bc0b700f20aec1c6837f07160eec02383bd01aa156c170865709e903862d085a3166d036613981d881a708740fb40bb81763e4a042c59d089d01b60368084818b144c7e240c1801e03ea047c42108ee2bc480d84a1084102360db808e811701347e240758b423c248344031806237aa034c267138d015e28e82950631015605583c0805f3f447e2402d877a01540168277060e0262016c05500360ef42e9911d0612175436285bd0a7241441838003005e))) (q (q (ReplayFast.packedGroup 6 0x1ae47c5809508c63ed4225801309aa109c2188eb306ca063c0288357016601d2010c01b003200541c88dcb00520e0475a401b80360e4400d8019002a2d5c1f78021005200ac1c080271d9d00ae1c08d648053133c04f402786ce0d8c267809f1d86017c76940219b9e343c1b181e300be373200dcb57000217dc1fa81e10be20bdc268401987ce104c2078403008e2d5c00a850f1ac23aec75b80330cbe177c30587e10e52031200ac00d008e02ea006c55b000300040238029001a011c000861a801b000400d8027004200541768249008e139c00c906d0466003429c80010772113c226805900f9006600c81ed047d009e00d82f90fe20004023861b0002011c0028efd066a3b2c1098d3e8037011c000800300363bf40138c551d960cd430d40278036123c000807b024205bc01c401b8002011c05080030772006c3668ef3075e009c090819300ca18c40bf8034803700041dc80470055000600082d305f2000c023802d000204846b3801b019203ea016c3b9005a000c0238121006900b637a800180020ee4023828b087e11341cf4001804200ec149833509ce0054000800b20da012c00c8c5f0131000601d802d05a20aec1dc85d9000216cc1558199004200ec1498047066a013c88e84e705520b441dc8109060a0c7412c80f90236054201dc2ab0552011c1dc83af00ca00ec00583b9008e0aa415583af00ca00ec0018021021208d40f681ef002a0a540248d9d0a4e0d5407e404987720cb201dc61502fe3b1201acd611a6a359c8fa8b56806301c404e402b834e000c0854021808e00ec01a8031071a008414a8097070a0ebc015800b0006092c56982411a4e48d40888b53027d00ae0108391007600d41c682950056197201dc293004100d60f58021052600841d7803100920e4401d800b052a0e34211830b002a16f42688035048e3afc30180e309e500ee0188021009202642ec85d300ee09041dc80ad09ca00ec1eb839c809300840188295071a174c0298391084a16dc024813b0739014e00583e7071a1972000c003000100c6010838d05260e440108031002a16f414a819f020202ec2da83c700a5015e0328418804300841c6807f0042017402b83e700ce2d5c69a406782420be4037813080bb00841c6805707ce1a42010c029004214e4005800300ba090401d405d80420034049800b0b66022401481ed097a000a010c3af01420e34014806500ba01cc033800b076e00842d98003015e02b43f883d70621019e1c680f30051015e02b81eb0019015e1dc83af071a01e2025ceb9021a197201cc3a50009001e32f8006800b00146bc82031a7200fc6c4804b1a2200e42bb80051af20e241bf81a5017e35f2025c005071a35e2003c3f900c100160028d87071e34e401f8d891c6a360a002cd3916ae001c0028d8306860fd41f48d8900ce35fc02b831f015d00161c883430009001e1a18007000b001401440079a7235e4003839116a6360a01fc0570c3500162bb8d5f0016000c12482590c3634e46bc80570096362492c8007007e00142ad40818a961ae404087db0fde304a040c6f90e16127c0c4903e80ef09f403b407b802a4aca03bc0151bed01ce00a8e3e80d3156c03d40618a263fec053906080b3045c03040359a3a03946fd401f883a404a00bc01f002e005494f8025046d007e00a8017000616242cb811d004a156c20c80590716091486885430c21005e00b801501fd005e00b801500d1005e0398035002a009402384a3050a0a1c00b853d03e2150c08e80770716033400f80c1058901ce01a802507e501a602c811c80b700540128628806b00d407b80b0806b166401a805b008e409a02dc035004a081402380250716162c2fa80f521c6002a01ac0250a361a6c22984e70b9e14e415881a3002a01da010c015044d00762a68303040e2d2a005c00305f2000c093811f060a0bb4183800b003a09c45448139165200841dc80e8804323bc47591ea803b002c0018307060a049c07880ed01de0364165824d036a1d643db83b91ef603a2005c003060e0bb4182826504ce04e40348105011e1ac43228145003a002c310805b0f5e008409680e902661322010c26704ca049c1d980e704ca00841a98034803b000c182826500d20bb41338105028a0c1c09c8645011e1ac40938021006a0204092808d01d20ecc221801d01ce02140618149018e33041458072811b000c1768105060e0c14099808c81031ac4040405b8c8a0c5c3a3805b049e428a026c37f1f22047201ac09d04ce28ea018c035009a00c209fcf331d3a399c2c38e1280a7067c080865f085d0006000805280d30004034413b8002435a074c00101d101de0008076804f000401341398002096a010c001004104de000854480f7000403d40d1800206a200fc01f01a104d600084168267000427b41318002102a097c0010655002e000800a825b00040fd412b80024b42093c00113d504960008b2e8233000408c4017803e005a091c0012589048600091ce823f0004372411d80020f0208dc00103a1045600089bc822700044d9410f800227d2082c00113e5040e00089b481fb007c27c40f180022712077c00113dd03b600089e481d700044dc40e7800227da070c0011381037e00089f881b7000450040d9800227b206ac0011375034e00089be8197000450940c78002) (ReplayFast.packedGroup 5 0x41c3f882dd089e11348918001060e008a00dc00f0036024414780811495006e007804f01a2018426687170f661a2c3f384e30262069c182800f001a0cc41a7806f0036353c0308275003e38cc059859f075601541c083070b8a011c6d9400f801e00460378030801f003c008808f00ea2e4c3598a4f03720eb47a68b76801f011c02280270042018400680111a8a003c020840f080636cc74f8daa8083291c20a80df00ba0202007c00d00c2003c2528db307ea0a646dc400f808236ac007873a8083351402085191f8a1c9c3b280cf008501160068021068636741d68056804f01840068daf00c200346a2802716ae003469583f70087133c6d94021801a011c0108027808e00442a78027099e017a013c011004e1acc2a7836b075a1dd43b987eb0fa6010c073804b0b423e142e180530cbe0c02021c0110a9e009c1b587730fa61dd43f583ad04ea3e1446b85a10cbe29141808b76804f00442a78075010e048c528809b01720eb45bc402180c236ba008c02700c200a401d8011008e01bc03a8021008601a4019800d0d62479430080450069017e0068db2804f00a401d8011008e01bc03a80210066017c00680610d623e8c6d78443004d01a601d80210066004402186010076017c0148021004e01ac320404581ae36e2011c00d004612fc296865f00d2032c02284fc80c7008c296846b00c6020c25f404b8226012c18380e0809701ec03c80d5075a03ac03b80ab0096034c36987db0eb642bc17c809c80f70be4028407980ee04d405582ed0146040a03bc30502250196001806480eb0c1c001830700c901ce0068293046d01a62a8806880ab0dec00d401380aa004a003cd1d1ad234d40038d0e809b35bc68e8faf1ac10006000804c808700040214069800204a2004c00100110046000801080cf000409b4065800201a2030c00101b9017e00083d480bb00040a0405980023c62029c001025501460008118809f000438f404b80020452024c001021d00ee00080da8073000405a403580022d3a019c001171d00be0008b88805b0004054402b80020292014c0011499009e0008b82804300045c840139dc2393c1c68dd31dde08dc01280150026381401380070041009e05e8ed280430e1c773401b8002047200cc00100322a6413880b4803309d413980b68027004c00c801b001a190a00dcf8305e5006614b803e8027005412b80131f060dfc1c481010cbe02fc769821905263aaa009c0150036358401980211d76197c00980bf1d69004e1b680150036008475d865f1ac200cc00c850f0bee00bc74983851b963fec83080610e421c8c26f84e103c21da43e4839509e6)) (q (ReplayFast.packedGroup 4 0x400680470005000600082f9002d000600680010aa2153c016806f000d000e0028002800f011c00340018002393a003c0011a69000e6a2800180020094008400180e60004007801b05350006149800d0002002400180470832002c1c680068017067c5ab854f0bea185412a8e7c800f0a5400680471a1600040018015018a1c9c3b28007006e086c02640078002000c003400185260aec023830505f20bb4183800100260064033827104e606d43f4804900161d640a282290e26042404b815d007a13ac00680ba80270a5402385f3003a0e34009808a803b001c2f980471a163f14009c7270eca013410d800d006d001e00a80470712001c10d8012800f011c6b78389000d004e00680128037011c01f400f8516003a00bc55100a50046023861b0a36016a007c047001a186a005c039009200ac976803a800b01bc038804a8003011c0078061001a005c008803b005e00cc02c802900de499435d8331093a0b8c09e86e3000a36bc1a780350bee002c08382dd00020a2c0314011801e03440238061001a005c00d8053001604bc13a80510832013c008836902620b8c00e90bf000a06441a785f7018e041c15382dd0002018a00dc00f01a2011c030800d002e006c5c5808f15ea293c8d786bf0fb201bc856806d027a2cc46d78db7069e) (ReplayFast.packedGroup 0 0xca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26772 : (runProg 6 (evenMask 217) (s26772,get4 s26772 0) p26772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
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
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h36 h44 h76 h82 h88 h90 h94 h100 h102 h104 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26772 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z973 20),Z4856,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2165,Z6071,Z2165,Z2165⟩,⟨Z2977,(R (R Z7090 u44 44) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z195 1),(R Z4126 u22 22),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1260 u26 26),(R Z5084 u22 22),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2364,Z6286,Z2364,Z2364⟩,⟨(R u63 Z3234 63),(R Z7318 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4360,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1541 94),(R Z5397 u22 22),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u113 Z2539 113),Z6695,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3418,Z7649,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z730 15),Z4672,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5736 u124 124),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6824 u44 44),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3966 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z989 20),(R (R Z4919 u76 76) u124 124),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2186,Z6147,Z2186,Z2186⟩,⟨(R u63 Z3024 63),(R Z7158 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z275,Z4178,Z275,Z275⟩,⟨Z1361,Z5166,Z1361,Z1361⟩,⟨Z2387,Z6415,Z2387,Z2387⟩,⟨(R u127 Z3255 127),Z7458,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4468,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1606,(R (R Z5415 u22 22) u124 124),Z1606,Z1606⟩,⟨(R u113 Z2572 113),Z6738,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3488,Z7740,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z750 79),(R Z4714 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2002 u40 40),(R Z5833 u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2814 63),Z6854,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4024,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 Z1110 94),(R Z4980 u76 76),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2241,(R Z6196 u82 82),Z2241,Z2241⟩,⟨(R u63 Z3126 63),(R (R Z7203 u82 82) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4271 u22 22),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1401,(R Z5315 u22 22),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6556,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3273 63),(R Z7530 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z618,Z4512,Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5493,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),(R (R Z6759 u44 44) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,Z7783,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z767 15),(R Z4750 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5870,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2872,(R (R Z6903 u82 82) u88 88),Z2872,Z2872⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4062 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1179 u88 88),(R (R Z5040 u76 76) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2338,(R Z6231 u82 82),Z2338,Z2338⟩,⟨Z3198,(R Z7236 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4308 u22 22) u124 124),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1493,(R Z5351 u22 22),Z1493,Z1493⟩,⟨(R u49 Z2518 49),Z6619,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,(R (R Z7558 u44 44) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R Z694 u30 30),Z4551,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u36 Z1821 36),Z5660,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2706 49),(R Z6796 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3635,Z7817,Z3635,Z3635⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4797 u22 22) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2133,Z6016,Z2133,Z2133⟩,⟨(R u49 Z2921 49),(R Z7004 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z977 20),Z4886,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2171,Z6087,Z2171,Z2171⟩,⟨(R Z2989 u26 26),(R Z7094 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z221 65),Z4140,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1287,Z5091,Z1287,Z1287⟩,⟨(R Z2372 u38 38),Z6335,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3239 63),Z7356,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z460,Z4368,Z460,Z460⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R Z5401 u22 22) u124 124),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2543 49),Z6707,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,(R Z7662 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z735 15),Z4684,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5747,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u102 Z2787 102),Z6828,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3980,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z4941 u22 22) u76 76),Z1023,Z1023⟩,⟨(R Z2212 u44 44),Z6155,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3056 127),Z7167,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4188,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1375,Z5174,Z1375,Z1375⟩,⟨(R u102 Z2391 102),(R Z6474 u44 44),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3260 127),(R Z7503 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4484,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1631,Z5443,Z1631,Z1631⟩,⟨Z2594,Z6744,Z2594,Z2594⟩,⟨Z3496,Z7755,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z754 79),(R Z4724 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2010 104),(R Z5845 u124 124),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2824 63),Z6870,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4036,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5006 u76 76),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6203 u82 82),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u63 Z3140 63),(R (R Z7209 u82 82) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4288 u22 22),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u20 Z1411 20),(R Z5321 u22 22),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R Z2477 u44 44),Z6568,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3294 127),(R Z7536 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4528,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1755 102),Z5507,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u36 Z2661 36),(R Z6763 u82 82),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3591,(R Z7789 u44 44),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z788 79),Z4764,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2104,Z5959,Z2104,Z2104⟩,⟨(R Z2883 u40 40),(R Z6947 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3813⟩⟩,⟨⟨⟨Z141,(R Z4078 u76 76),Z141,Z141⟩,⟨(R u20 Z1189 20),(R Z5051 u76 76),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2344,Z6246,Z2344,Z2344⟩,⟨Z3208,(R Z7254 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u104 Z392 104),Z4322,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u94 Z1529 94),(R (R Z5361 u22 22) u124 124),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2527 113),Z6663,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,(R Z7562 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u94 Z703 94),Z4632,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5689,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u113 Z2727 113),(R Z6802 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3642,Z7839,Z3642,Z3642⟩⟩,⟨⟨Z935,Z4809,Z935,Z935⟩,⟨Z2141,Z6023,Z2141,Z2141⟩,⟨(R u113 Z2946 113),(R Z7041 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3910 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z981 20),Z4902,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z2176,(R Z6103 u82 82),Z2176,Z2176⟩,⟨(R u90 Z3001 90),Z7131,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z237 65),Z4148,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1324 90),Z5140,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2378,(R Z6366 u88 88),Z2378,Z2378⟩,⟨(R u63 Z3247 63),(R Z7398 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4440,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5406 u22 22) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2547 49),Z6719,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3455,(R Z7680 u44 44),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z742 79),Z4696,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5751,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u102 Z2793 102),Z6844,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3990,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1051,(R (R Z4947 u22 22) u76 76),Z1051,Z1051⟩,⟨Z2219,(R Z6170 u82 82),Z2219,Z2219⟩,⟨(R u127 Z3063 127),(R Z7176 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z294,(R Z4261 u22 22),Z294,Z294⟩,⟨Z1388,Z5179,Z1388,Z1388⟩,⟨Z2397,Z6535,Z2397,Z2397⟩,⟨(R u63 Z3265 63),(R Z7509 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4494,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1659,(R Z5462 u124 124),Z1659,Z1659⟩,⟨(R u49 Z2610 49),(R Z6748 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3524,(R Z7761 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z759 15),(R Z4733 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5849,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2840 127),(R Z6876 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4046,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1136,(R Z5011 u76 76),Z1136,Z1136⟩,⟨Z2295,(R Z6218 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R (R Z7213 u82 82) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4296 u22 22),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1421 90),(R Z5326 u22 22),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u104 Z2494 104),(R Z6584 u44 44),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R Z3316 u124 124),(R (R Z7541 u44 44) u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 Z657 79),Z4536,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1770 36),(R Z5606 u124 124),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 (R u20 Z2667 20) 36),Z6776,(R u36 (R u20 Z2667 20) 36),(R u36 (R u20 Z2667 20) 36)⟩,⟨Z3614,Z7794,Z3614,Z3614⟩⟩,⟨⟨(R Z810 u76 76),(R Z4787 u22 22),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2109,Z5967,Z2109,Z2109⟩,⟨(R u104 Z2888 104),(R (R Z6954 u44 44) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3826⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),(R Z4098 u76 76),(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,⟨(R u20 Z1199 20),(R (R Z5056 u76 76) u124 124),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2349,Z6262,Z2349,Z2349⟩,⟨(R u94 Z3216 94),(R Z7287 u82 82),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u1 Z414 1),Z4328,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z5369 u22 22),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2531 113),(R Z6676 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3393,(R Z7566 u88 88),Z3393,Z3393⟩⟩,⟨⟨Z708,Z4640,Z708,Z708⟩,⟨(R Z1892 u38 38),(R Z5703 u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2743 113),Z6808,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3652,(R Z7846 u44 44),Z3652,Z3652⟩⟩,⟨⟨Z963,Z4827,Z963,Z963⟩,⟨Z2145,(R Z6035 u82 82),Z2145,Z2145⟩,⟨(R u113 Z2956 113),(R Z7054 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3930,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z985 20),(R Z4913 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2182,Z6131,Z2182,Z2182⟩,⟨(R Z3012 u124 124),Z7139,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z249,Z4170,Z249,Z249⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5145,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u102 Z2383 102),(R Z6388 u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3251 127),(R Z7429 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4456,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5411 u22 22),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2551 49),Z6728,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3463,(R Z7736 u44 44),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z746 79),Z4706,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1975 102),Z5820,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2798 102),Z6848,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4004,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1071,(R (R Z4951 u22 22) u76 76),Z1071,Z1071⟩,⟨Z2236,(R (R Z6179 u82 82) u88 88),Z2236,Z2236⟩,⟨(R Z3096 u44 44),(R (R Z7188 u82 82) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4266 u22 22),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1393,(R Z5188 u124 124),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6548,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z7526 u44 44) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4502,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5488,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),(R Z6752 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3559,Z7766,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z763 15),(R Z4743 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5863,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z2852 127),Z6882,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4057 u22 22) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,(R Z5035 u76 76),Z1167,Z1167⟩,⟨Z2319,(R Z6223 u82 82),Z2319,Z2319⟩,⟨Z3175,(R Z7229 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z365,(R Z4302 u22 22),Z365,Z365⟩,⟨(R Z1471 u30 30),(R Z5346 u22 22),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2509 49),Z6607,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3322,(R Z7554 u88 88),Z3322,Z3322⟩⟩,⟨⟨Z671,Z4544,Z671,Z671⟩,⟨(R Z1812 u100 100),(R Z5650 u124 124),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),Z6785,(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩,⟨Z3618,(R Z7809 u44 44),Z3618,Z3618⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4793 u22 22),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2115,Z5994,Z2115,Z2115⟩,⟨(R u104 Z2902 104),(R Z6977 u44 44),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3831⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4112 u76 76),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1235,(R Z5080 u22 22),Z1235,Z1235⟩,⟨Z2355,Z6278,Z2355,Z2355⟩,⟨(R u94 Z3222 94),(R Z7308 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u65 Z437 65),Z4346,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R u90 Z1537 90) 94),(R Z5390 u22 22),(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u113 Z2535 113),(R Z6684 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3399,Z7602,Z3399,Z3399⟩⟩,⟨⟨(R u94 Z716 94),Z4656,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1897,Z5731,Z1897,Z1897⟩,⟨Z2755,Z6819,Z2755,Z2755⟩,⟨Z3663,Z7851,Z3663,Z3663⟩⟩,⟨⟨(R Z967 u84 84),Z4852,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2155,Z6055,Z2155,Z2155⟩,⟨Z2966,(R Z7083 u88 88),Z2966,Z2966⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z974 20),(R Z4857 u124 124),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2166,Z6079,Z2166,Z2166⟩,⟨Z2979,(R Z7091 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z200 1),(R Z4128 u22 22),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1262 90),(R Z5085 u22 22),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2367,Z6287,Z2367,Z2367⟩,⟨(R u63 Z3235 63),(R Z7319 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4362 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1542 94),(R Z5398 u22 22),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2540 113),Z6697,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,Z7650,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z731 15),Z4676,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5740,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6825,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3970,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z990 20),(R (R Z4937 u22 22) u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2187,Z6148,Z2187,Z2187⟩,⟨(R u63 Z3025 63),(R Z7163 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z284,Z4180,Z284,Z284⟩,⟨Z1364,Z5167,Z1364,Z1364⟩,⟨(R u102 Z2388 102),Z6455,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3257 127),(R (R Z7496 u44 44) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4470,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1627 u30 30),(R Z5416 u22 22),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2573 113),Z6739,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3491,(R Z7743 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z751 79),(R Z4716 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2004 104),Z5834,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2815 63),Z6855,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4028,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 Z1111 94),(R (R Z4989 u76 76) u124 124),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2269,(R Z6198 u82 82),Z2269,Z2269⟩,⟨(R u63 Z3127 63),(R (R Z7205 u82 82) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4272 u22 22),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u20 Z1402 20),(R Z5316 u22 22),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2454,Z6559,Z2454,Z2454⟩,⟨(R u63 Z3274 63),(R Z7531 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4522,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1712,Z5503,Z1712,Z1712⟩,⟨(R u113 Z2636 113),(R Z6760 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3578,Z7784,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z768 15),(R Z4752 u22 22),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2083,(R Z5872 u124 124),Z2083,Z2083⟩,⟨(R Z2880 u40 40),(R Z6905 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4072 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1180 u88 88),(R Z5041 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2339,Z6234,Z2339,Z2339⟩,⟨(R Z3199 u30 30),(R Z7237 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4310 u22 22),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1499,(R Z5352 u22 22),Z1499,Z1499⟩,⟨(R u49 Z2524 49),Z6623,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3333,(R (R Z7559 u44 44) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R Z695 u30 30),Z4552,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u36 Z1822 36),(R Z5661 u124 124),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2707 49),(R Z6797 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3637,(R Z7834 u44 44),Z3637,Z3637⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z4798 u22 22),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2134,Z6018,Z2134,Z2134⟩,⟨(R u49 Z2932 49),Z7006,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z978 20),Z4894,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2173,Z6091,Z2173,Z2173⟩,⟨(R Z2990 u26 26),Z7108,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z226 65),Z4142,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z5095,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2375,(R Z6354 u88 88),Z2375,Z2375⟩,⟨(R u63 Z3241 63),Z7361,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z470,Z4422,Z470,Z470⟩,⟨(R u94 Z1546 94),(R Z5402 u22 22),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u49 Z2544 49),Z6713,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3439,(R Z7673 u44 44),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z737 15),(R Z4688 u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5748 u124 124),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u102 Z2789 102),Z6840,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3986 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1038,(R (R Z4944 u22 22) u76 76),Z1038,Z1038⟩,⟨(R Z2214 u44 44),Z6159,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3057 127),Z7169,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4254 u22 22),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1376,Z5175,Z1376,Z1376⟩,⟨(R u102 Z2392 102),(R Z6476 u44 44),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3261 127),(R Z7504 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4486,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1644 94),Z5457,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2597 49),Z6745,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3510,Z7756,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z755 79),Z4726,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2029,Z5846,Z2029,Z2029⟩,⟨(R u63 Z2826 63),Z6871,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4038,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R Z5008 u76 76),Z1129,Z1129⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z6211 u82 82),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3153 127),(R (R (R Z7210 u44 44) u82 82) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4290 u22 22),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u20 Z1412 20),(R Z5323 u22 22),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2478 u40 40),Z6571,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3298 127),(R Z7537 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4530,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1756 102),Z5595,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u36 Z2664 36),(R Z6765 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3595,(R Z7790 u44 44),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z792 79),Z4765,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2105,(R Z5962 u82 82),Z2105,Z2105⟩,⟨(R Z2884 u40 40),(R Z6949 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3816⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4080 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1190,(R (R Z5052 u76 76) u124 124),Z1190,Z1190⟩,⟨Z2345,Z6254,Z2345,Z2345⟩,⟨(R u94 Z3210 94),(R (R Z7260 u44 44) u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u104 Z394 104),Z4325,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u94 Z1530 94),(R Z5365 u22 22),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2528 113),Z6667,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,(R Z7563 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z704,Z4634,Z704,Z704⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z5690,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u113 Z2731 113),(R Z6803 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3644,Z7841,Z3644,Z3644⟩⟩,⟨⟨Z937,Z4810,Z937,Z937⟩,⟨Z2142,Z6027,Z2142,Z2142⟩,⟨(R u113 Z2952 113),(R Z7043 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3911 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z982 20),(R Z4903 u124 124),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2177,Z6106,Z2177,Z2177⟩,⟨Z3008,(R Z7132 u44 44),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z238 65),Z4160,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5141,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u102 Z2379 102),(R Z6371 u88 88),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3248 127),(R Z7401 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4444,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5407 u22 22),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2548 49),Z6721,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3456,(R Z7681 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z743 79),Z4698,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5752 u124 124),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2794,Z6845,Z2794,Z2794⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3992,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1052,(R (R Z4948 u22 22) u76 76),Z1052,Z1052⟩,⟨Z2223,(R Z6171 u82 82),Z2223,Z2223⟩,⟨(R Z3092 u44 44),(R (R Z7183 u44 44) u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z300,(R Z4262 u22 22),Z300,Z300⟩,⟨Z1389,Z5183,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6539,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7522 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4496,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5463,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),(R Z6749 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3525,(R Z7762 u44 44),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4735 u22 22) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2064 104),Z5851,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2841 127),Z6878,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4048,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1150,(R Z5031 u76 76),Z1150,Z1150⟩,⟨Z2300,(R Z6219 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3164 127),(R (R Z7214 u82 82) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4298 u22 22),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5340 u22 22),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u104 Z2497 104),Z6587,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3317,(R Z7543 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),Z4538,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1771 36),Z5607,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6781,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3615,Z7795,Z3615,Z3615⟩⟩,⟨⟨Z811,(R Z4788 u22 22),Z811,Z811⟩,⟨Z2110,(R Z5974 u88 88),Z2110,Z2110⟩,⟨(R u104 Z2891 104),(R Z6956 u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4100 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z1200 20),(R Z5073 u22 22),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2351,Z6270,Z2351,Z2351⟩,⟨(R u94 Z3218 94),(R Z7290 u82 82),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u1 Z415 1),Z4338,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1534 94),(R Z5370 u22 22),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2532 113),(R Z6679 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3394,(R Z7573 u44 44),Z3394,Z3394⟩⟩,⟨⟨(R u94 Z709 94),(R Z4644 u124 124),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1893 u38 38),(R Z5705 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2744 113),Z6809,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3654,(R Z7847 u44 44),Z3654,Z3654⟩⟩,⟨⟨(R Z964 u84 84),Z4838,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2146,Z6038,Z2146,Z2146⟩,⟨(R u113 Z2958 113),Z7058,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3931,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z986 20),(R Z4914 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2183,Z6132,Z2183,Z2183⟩,⟨Z3018,(R Z7140 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z258,Z4172,Z258,Z258⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5146 u124 124),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2384,(R Z6390 u88 88),Z2384,Z2384⟩,⟨(R u127 Z3252 127),Z7444,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z512,Z4458,Z512,Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5412 u22 22),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2568 113),(R Z6731 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3464,Z7737,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z747 79),Z4708,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1977,Z5824,Z1977,Z1977⟩,⟨(R u102 Z2799 102),Z6850,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4006,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1072,(R Z4955 u76 76),Z1072,Z1072⟩,⟨Z2237,(R Z6182 u82 82),Z2237,Z2237⟩,⟨(R Z3097 u44 44),(R Z7194 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4268 u22 22),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1394,Z5189,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6551 u44 44),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3270 63),(R Z7527 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4504,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5490,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6754 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3560,Z7767,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z764 15),(R Z4747 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5864 u124 124),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2855,Z6883,Z2855,Z2855⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4058 u22 22) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1168,(R Z5037 u76 76),Z1168,Z1168⟩,⟨Z2326,(R Z6226 u82 82),Z2326,Z2326⟩,⟨Z3177,(R (R Z7233 u44 44) u82 82),Z3177,Z3177⟩⟩,⟨⟨Z374,(R Z4303 u22 22),Z374,Z374⟩,⟨(R u94 Z1478 94),(R Z5348 u22 22),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2510 49),(R Z6611 u44 44),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3323,(R Z7555 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z689,(R Z4548 u124 124),Z689,Z689⟩,⟨(R Z1813 u100 100),Z5655,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),Z6790,(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩,⟨Z3619,(R Z7811 u44 44),Z3619,Z3619⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4794 u22 22),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2121,Z5999,Z2121,Z2121⟩,⟨(R Z2907 u88 88),Z6992,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3832⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4116 u76 76) u124 124),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1247,(R Z5081 u22 22),Z1247,Z1247⟩,⟨Z2358,Z6279,Z2358,Z2358⟩,⟨(R u94 Z3223 94),(R Z7310 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u65 Z440 65),Z4354,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z5393 u22 22),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2536 113),(R Z6685 u44 44),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3412,Z7643,Z3412,Z3412⟩⟩,⟨⟨Z719,Z4660,Z719,Z719⟩,⟨(R u102 Z1899 102),Z5733,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2764,Z6820,Z2764,Z2764⟩,Z3665⟩,⟨⟨Z969,Z4853,Z969,Z969⟩,⟨Z2156,Z6063,Z2156,Z2156⟩,⟨Z2968,(R Z7085 u88 88),Z2968,Z2968⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z975 20),Z4858,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z2169,(R Z6083 u44 44),Z2169,Z2169⟩,⟨(R Z2987 u26 26),(R Z7092 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z201 1),Z4130,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1264 90),(R (R Z5086 u22 22) u124 124),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2369 u38 38),Z6290,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3237 63),(R Z7338 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z455,(R Z4364 u124 124),Z455,Z455⟩,⟨(R u94 (R u90 Z1543 90) 94),(R Z5399 u22 22),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨Z2541,Z6703,Z2541,Z2541⟩,⟨Z3432,(R Z7655 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z732 15),Z4678,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5743,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2781,Z6826,Z2781,Z2781⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3976 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z994 20),(R (R Z4939 u22 22) u76 76),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z2188,(R Z6151 u44 44),Z2188,Z2188⟩,⟨(R u63 Z3036 63),(R Z7164 u44 44),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4184 u124 124),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1366,Z5168,Z1366,Z1366⟩,⟨(R u102 Z2389 102),Z6459,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3258 127),(R Z7498 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4472,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1629 u30 30),(R (R Z5417 u22 22) u124 124),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2575 113),Z6742,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3493,Z7744,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z752 79),Z4718,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2006 104),Z5839,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2821 63),Z6860,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4032,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1112,(R Z5004 u76 76),Z1112,Z1112⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z6199 u82 82),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u63 Z3128 63),(R (R Z7206 u82 82) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4282 u22 22),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u20 Z1403 20),(R Z5319 u22 22),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6563,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3292 127),(R (R Z7534 u44 44) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4524,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1726 36),(R Z5504 u124 124),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2645,(R Z6761 u82 82),Z2645,Z2645⟩,⟨Z3579,(R Z7787 u44 44),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z786 79),Z4753,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2084,Z5891,Z2084,Z2084⟩,⟨Z2881,(R Z6914 u82 82),Z2881,Z2881⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4074 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1187 20),(R Z5044 u76 76),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2342,(R Z6238 u88 88),Z2342,Z2342⟩,⟨(R Z3200 u30 30),(R Z7248 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4312 u22 22),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z5359 u22 22),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2525 113),(R Z6656 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3341,(R (R Z7560 u44 44) u88 88),Z3341,Z3341⟩⟩,⟨⟨(R Z697 u30 30),Z4624,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u36 Z1828 36),Z5662,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2712 49),(R Z6798 u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3639,(R Z7836 u44 44),Z3639,Z3639⟩⟩,⟨⟨Z917,Z4802,Z917,Z917⟩,⟨Z2135,Z6019,Z2135,Z2135⟩,⟨(R u113 Z2940 113),(R Z7028 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z979 20),Z4898,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2174,Z6095,Z2174,Z2174⟩,⟨(R Z2991 u26 26),(R Z7113 u44 44),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z227 65),Z4144,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5099,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u102 Z2376 102),(R Z6362 u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3242 63),Z7387,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z472,Z4426,Z472,Z472⟩,⟨(R u94 Z1550 94),(R Z5404 u22 22),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u49 Z2545 49),(R Z6714 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3451,(R Z7678 u44 44),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z739 15),Z4692,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5749,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2790,Z6842,Z2790,Z2790⟩,Z3697⟩⟩,⟨⟨⟨Z35,(R Z3987 u22 22),Z35,Z35⟩,⟨(R Z1046 u22 22),(R (R Z4945 u22 22) u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2217,Z6163,Z2217,Z2217⟩,⟨(R u127 Z3061 127),Z7171,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4255 u22 22),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1377,(R Z5176 u124 124),Z1377,Z1377⟩,⟨Z2393,Z6483,Z2393,Z2393⟩,⟨(R u127 Z3263 127),(R (R Z7507 u44 44) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4488,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1645 94),Z5460,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2598 49),Z6746,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3515,(R Z7759 u44 44),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z757 79),Z4728,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5847,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2834 127),(R Z6874 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4040,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1130,(R Z5009 u76 76),Z1130,Z1130⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z6215 u44 44) u82 82),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3154 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4292 u22 22),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1413,(R Z5324 u22 22),Z1413,Z1413⟩,⟨(R (R Z2479 u40 40) u44 44),Z6579,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3299 127),(R Z7538 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4532,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1762 u100 100),Z5601,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u20 Z2665 20),Z6767,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3596,Z7791,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z793 79),(R Z4784 u22 22),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2107,(R Z5963 u82 82),Z2107,Z2107⟩,⟨(R Z2885 u40 40),(R Z6950 u88 88),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3817⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4092 u76 76),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1191,(R (R Z5054 u76 76) u124 124),Z1191,Z1191⟩,⟨Z2347,Z6255,Z2347,Z2347⟩,⟨(R u94 Z3212 94),(R Z7262 u82 82),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u104 Z397 104),Z4326,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u94 (R u90 Z1531 90) 94),(R Z5366 u22 22),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u113 Z2529 113),Z6672,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,(R Z7564 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u94 Z705 94),Z4636,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1871,Z5698,Z1871,Z1871⟩,⟨(R u113 Z2733 113),(R Z6804 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3645,(R Z7843 u44 44),Z3645,Z3645⟩⟩,⟨⟨Z960,(R Z4811 u124 124),Z960,Z960⟩,⟨Z2143,Z6031,Z2143,Z2143⟩,⟨(R u113 Z2953 113),(R Z7050 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3915,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z983 20),(R (R Z4905 u22 22) u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2178,Z6107,Z2178,Z2178⟩,⟨(R u90 Z3009 90),Z7133,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z239 65),Z4164,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z5143,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2380,(R (R Z6384 u44 44) u88 88),Z2380,Z2380⟩,⟨(R u127 Z3249 127),(R Z7403 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4452,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5408 u22 22),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2549 49),Z6722,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3458,Z7733,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z744 79),Z4700,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1967 102),Z5818,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2795 102),Z6846,(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4000,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1053,(R (R Z4949 u22 22) u76 76),Z1053,Z1053⟩,⟨Z2224,(R Z6174 u82 82),Z2224,Z2224⟩,⟨(R Z3094 u44 44),(R Z7185 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4263 u22 22),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1390,Z5186,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6540,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7523 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z579,Z4498,Z579,Z579⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5481,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3536,Z7763,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z761 15),(R Z4739 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2065 104),Z5853,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2847 127),Z6880,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4050 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1153,(R Z5032 u76 76),Z1153,Z1153⟩,⟨Z2312,(R Z6220 u82 82),Z2312,Z2312⟩,⟨(R u127 Z3165 127),(R Z7224 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z353,(R Z4300 u22 22),Z353,Z353⟩,⟨Z1447,(R Z5341 u22 22),Z1447,Z1447⟩,⟨(R u104 Z2498 104),Z6591,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3318,(R Z7544 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),Z4540,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1785,Z5628,Z1785,Z1785⟩,⟨(R (R Z2695 u84 84) u124 124),Z6783,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3616,Z7796,Z3616,Z3616⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4791 u22 22),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2112,Z5983,Z2112,Z2112⟩,⟨(R u104 Z2897 104),(R Z6957 u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4104 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u20 Z1201 20),(R Z5075 u22 22),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2352,(R Z6274 u44 44),Z2352,Z2352⟩,⟨(R u94 Z3219 94),(R Z7291 u82 82),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u1 Z426 1),Z4340,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1535 94),(R (R Z5371 u22 22) u124 124),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2533 113),(R Z6680 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,Z7588,Z3395,Z3395⟩⟩,⟨⟨Z710,Z4648,Z710,Z710⟩,⟨(R Z1894 u38 38),Z5728,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2745 113),Z6814,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3656,(R Z7848 u44 44),Z3656,Z3656⟩⟩,⟨⟨(R Z965 u84 84),Z4846,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2153,Z6043,Z2153,Z2153⟩,⟨Z2961,Z7062,Z2961,Z2961⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3946,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z987 20),(R Z4917 u76 76),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2184,Z6135,Z2184,Z2184⟩,⟨(R u63 Z3019 63),Z7141,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4174,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1341,Z5147,Z1341,Z1341⟩,⟨(R u102 Z2385 102),(R Z6395 u88 88),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3253 127),(R Z7448 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4460,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5413 u22 22) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6734 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3465,Z7738,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z748 79),Z4710,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1989,Z5828,Z1989,Z1989⟩,⟨Z2801,(R Z6851 u44 44),Z2801,Z2801⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4008,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1074,(R Z4959 u76 76),Z1074,Z1074⟩,⟨Z2238,(R Z6194 u82 82),Z2238,Z2238⟩,⟨Z3124,(R Z7199 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z315 15),(R Z4269 u22 22),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u20 Z1399 20),(R Z5190 u124 124),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6552 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3271 63),(R Z7528 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4508 u124 124),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5491,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6755 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3561,Z7773,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z765 15),(R Z4748 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5865,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2859,(R Z6884 u82 82),Z2859,Z2859⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4059 u22 22) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1176 u88 88),(R Z5038 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2328,(R Z6227 u82 82),Z2328,Z2328⟩,⟨Z3185,(R Z7234 u82 82),Z3185,Z3185⟩⟩,⟨⟨(R Z375 u40 40),(R Z4304 u22 22),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u94 Z1481 94),(R Z5349 u22 22),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2511 49),(R Z6612 u44 44),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,(R Z7556 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R Z692 u30 30),Z4549,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1814 u100 100),Z5656,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),Z6791,(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩,⟨Z3620,Z7814,Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4795 u22 22),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2130,(R Z6012 u44 44),Z2130,Z2130⟩,⟨Z2912,(R Z6996 u44 44),Z2912,Z2912⟩,Z3842⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4118 u76 76),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1248,(R Z5082 u22 22),Z1248,Z1248⟩,⟨Z2360,Z6280,Z2360,Z2360⟩,⟨Z3224,(R (R Z7315 u44 44) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u65 Z441 65),Z4356,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z5394 u22 22),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2537 113),(R Z6688 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3415,(R Z7647 u44 44),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z727 15),Z4664,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1923,Z5734,Z1923,Z1923⟩,⟨(R (R Z2776 u22 22) u38 38),Z6821,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3666⟩,⟨⟨(R u20 Z971 20),Z4854,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2163,Z6064,Z2163,Z2163⟩,⟨Z2971,(R Z7086 u88 88),Z2971,Z2971⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3883,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z976 20),Z4885,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2170,(R Z6084 u44 44),Z2170,Z2170⟩,⟨(R Z2988 u26 26),(R Z7093 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z213 1),Z4132,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1265 90),(R Z5087 u22 22),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2370 u38 38),Z6312,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3238 63),Z7340,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z459,Z4366,Z459,Z459⟩,⟨(R u94 (R u90 Z1544 90) 94),(R Z5400 u22 22),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u49 Z2542 49),Z6705,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,Z7657,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z734 15),Z4680,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1955 102),Z5746,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 Z2782 102),Z6827,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3978,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z995 20),(R (R Z4940 u22 22) u76 76),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z2189,(R Z6152 u44 44),Z2189,Z2189⟩,⟨(R u63 Z3037 63),(R Z7166 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z287,Z4186,Z287,Z287⟩,⟨Z1369,Z5173,Z1369,Z1369⟩,⟨Z2390,Z6463,Z2390,Z2390⟩,⟨(R u127 Z3259 127),(R Z7502 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4482,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1630 u30 30),Z5436,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z2593 u82 82),(R Z6743 u44 44),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3495,(R Z7754 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z753 79),Z4720,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2009 104),Z5843,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2823 63),Z6861,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4034,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 Z1122 94),(R Z5005 u76 76),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6202 u82 82),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u63 Z3136 63),(R (R Z7207 u82 82) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4284 u22 22),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1404,(R Z5320 u22 22),Z1404,Z1404⟩,⟨(R (R Z2476 u40 40) u44 44),Z6564,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3293 127),(R Z7535 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4527,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1737 u38 38),Z5505,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2647,(R Z6762 u82 82),Z2647,Z2647⟩,⟨Z3589,(R Z7788 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z787 79),Z4757,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2089,Z5955,Z2089,Z2089⟩,⟨(R Z2882 u40 40),(R Z6918 u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3810⟩⟩,⟨⟨⟨Z139,(R Z4076 u76 76),Z139,Z139⟩,⟨(R u20 Z1188 20),(R Z5047 u76 76),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2343,Z6242,Z2343,Z2343⟩,⟨(R Z3201 u30 30),(R (R Z7252 u44 44) u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u104 Z386 104),Z4318,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u94 Z1528 94),(R Z5360 u22 22),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u113 Z2526 113),Z6659,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,(R Z7561 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z702,Z4628,Z702,Z702⟩,⟨(R u36 Z1834 36),Z5683,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2719 49),(R (R Z6801 u44 44) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3641,Z7837,Z3641,Z3641⟩⟩,⟨⟨(R u20 Z922 20),Z4806,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2136,Z6020,Z2136,Z2136⟩,⟨(R u113 Z2943 113),(R (R Z7039 u82 82) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3898 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z980 20),(R Z4901 u124 124),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2175,(R Z6102 u82 82),Z2175,Z2175⟩,⟨(R u90 Z2998 90),Z7128,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z232 65),Z4146,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z5124,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2377,(R Z6363 u88 88),Z2377,Z2377⟩,⟨(R u63 Z3244 63),(R Z7389 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4428,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1553,(R Z5405 u22 22),Z1553,Z1553⟩,⟨(R u49 Z2546 49),(R Z6717 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3452,(R Z7679 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z741 15),Z4694,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5750 u124 124),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u102 Z2791 102),(R Z6843 u44 44),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3988 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1048 u22 22),(R (R Z4946 u22 22) u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2218,Z6168,Z2218,Z2218⟩,⟨(R u127 Z3062 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4256 u22 22),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1382,Z5177,Z1382,Z1382⟩,⟨(R u102 Z2394 102),Z6487,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3264,(R Z7508 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z556 79),Z4490,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1657 u88 88),Z5461,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2608 49),Z6747,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3517,(R Z7760 u44 44),Z3517,Z3517⟩⟩,⟨⟨Z758,(R Z4732 u124 124),Z758,Z758⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5848 u124 124),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2837 127),(R Z6875 u44 44),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3758⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4044 u124 124),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1133,(R (R Z5010 u76 76) u124 124),Z1133,Z1133⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R Z6216 u44 44) u82 82),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3162 127),(R (R Z7212 u82 82) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4294 u22 22),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u20 Z1414 20),(R (R Z5325 u22 22) u124 124),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u104 Z2491 104),(R Z6583 u44 44),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3300 127),(R Z7540 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4534,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,Z5605,Z1765,Z1765⟩,⟨(R u36 (R u20 Z2666 20) 36),(R Z6774 u44 44),(R u36 (R u20 Z2666 20) 36),(R u36 (R u20 Z2666 20) 36)⟩,⟨Z3613,Z7793,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z794 79),(R Z4786 u22 22),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2108,Z5966,Z2108,Z2108⟩,⟨Z2886,(R Z6953 u88 88),Z2886,Z2886⟩,Z3823⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),(R Z4096 u76 76),(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,⟨Z1192,(R Z5055 u76 76),Z1192,Z1192⟩,⟨Z2348,Z6258,Z2348,Z2348⟩,⟨(R u94 Z3213 94),(R (R Z7284 u44 44) u82 82),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z400 u88 88),Z4327,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z5367 u22 22),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2530 113),(R Z6675 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,(R Z7565 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u94 Z707 94),Z4638,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1885,Z5702,Z1885,Z1885⟩,⟨(R u113 Z2739 113),(R Z6805 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3651,(R Z7845 u44 44),Z3651,Z3651⟩⟩,⟨⟨Z961,Z4812,Z961,Z961⟩,⟨Z2144,(R Z6034 u82 82),Z2144,Z2144⟩,⟨(R u113 Z2955 113),(R Z7052 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3927,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z984 20),(R Z4910 u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2179,(R Z6115 u88 88),Z2179,Z2179⟩,⟨(R u90 Z3010 90),Z7134,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z247,Z4168,Z247,Z247⟩,⟨(R u90 Z1330 90),Z5144,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u102 Z2382 102),(R Z6387 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3250 127),(R (R Z7406 u44 44) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4454,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5409 u22 22),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2550 49),(R Z6726 u44 44),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3460,Z7735,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z745 79),(R Z4704 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1969 102),Z5819,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2796 102),Z6847,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4002,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1070,(R (R (R Z4950 u22 22) u76 76) u124 124),Z1070,Z1070⟩,⟨Z2230,(R (R Z6178 u82 82) u88 88),Z2230,Z2230⟩,⟨(R Z3095 u44 44),(R Z7186 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4264 u22 22),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1392,Z5187,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6547,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),(R Z7525 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4500,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5487,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6751 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3553,Z7765,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z762 15),(R Z4740 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2066 104),Z5857,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2850 127),Z6881,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4052 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1154,(R (R Z5034 u76 76) u124 124),Z1154,Z1154⟩,⟨Z2318,(R Z6222 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R Z7228 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z356,(R Z4301 u22 22),Z356,Z356⟩,⟨(R Z1470 u30 30),(R Z5345 u22 22),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2503,Z6595,Z2503,Z2503⟩,⟨Z3320,(R Z7553 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z669,Z4542,Z669,Z669⟩,⟨Z1791,(R Z5636 u124 124),Z1791,Z1791⟩,⟨(R (R Z2696 u84 84) u100 100),Z6784,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3617,Z7804,Z3617,Z3617⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4792 u22 22),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2113,Z5991,Z2113,Z2113⟩,⟨(R u104 Z2899 104),Z6972,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4108 u76 76),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1202,(R Z5077 u22 22),Z1202,Z1202⟩,⟨Z2354,(R Z6276 u44 44),Z2354,Z2354⟩,⟨(R u94 Z3221 94),(R Z7307 u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u65 Z434 65),Z4344,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1536 94),(R Z5372 u22 22),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2534 113),(R Z6683 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,Z7594,Z3397,Z3397⟩⟩,⟨⟨(R u94 Z714 94),Z4652,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1896 u38 38),(R Z5730 u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2753,Z6815,Z2753,Z2753⟩,⟨Z3661,Z7850,Z3661,Z3661⟩⟩,⟨⟨(R Z966 u84 84),Z4851,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2154,Z6051,Z2154,Z2154⟩,⟨Z2965,Z7067,Z2965,Z2965⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3958,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z988 20),(R Z4918 u76 76),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2185,Z6139,Z2185,Z2185⟩,⟨(R u63 Z3023 63),Z7142,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4176,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1357,Z5165,Z1357,Z1357⟩,⟨Z2386,(R Z6399 u88 88),Z2386,Z2386⟩,⟨(R u127 Z3254 127),Z7450,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4464 u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5414 u22 22),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2570 113),Z6736,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3467,Z7739,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z749 79),Z4712,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2001 u40 40),Z5831,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2806,Z6852,Z2806,Z2806⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4020,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1075,(R (R Z4964 u76 76) u124 124),Z1075,Z1075⟩,⟨Z2240,(R Z6195 u82 82),Z2240,Z2240⟩,⟨(R u63 Z3125 63),(R (R Z7202 u82 82) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4270 u22 22),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1400,(R Z5314 u22 22),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6555,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),(R Z7529 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4510,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5492 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6756 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,(R Z7782 u44 44),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4749 u76 76) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2076 104),(R Z5869 u124 124),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2863,Z6891,Z2863,Z2863⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4060 u22 22) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1177 u88 88),(R Z5039 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2329,(R Z6230 u82 82),Z2329,Z2329⟩,⟨Z3194,(R Z7235 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4306 u22 22) u124 124),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u94 Z1482 94),(R (R Z5350 u22 22) u124 124),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2514 49),Z6615,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R (R Z7557 u44 44) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z693,Z4550,Z693,Z693⟩,⟨(R Z1815 u100 100),Z5659,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2700,(R Z6794 u88 88),Z2700,Z2700⟩,⟨Z3632,Z7816,Z3632,Z3632⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4796 u22 22),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2131,Z6015,Z2131,Z2131⟩,⟨(R u49 Z2920 49),Z6998,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3847⟩⟩,⟨⟨⟨Z194,(R Z4120 u76 76),Z194,Z194⟩,⟨(R Z1259 u26 26),(R Z5083 u22 22),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2361,Z6282,Z2361,Z2361⟩,⟨(R u63 Z3233 63),(R Z7317 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4358,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1540 94),(R (R Z5395 u22 22) u124 124),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u113 Z2538 113),Z6691,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,Z7648,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z728 15),(R Z4668 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5735,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6823,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3668⟩,⟨⟨(R u20 Z972 20),Z4855,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2164,Z6067,Z2164,Z2164⟩,⟨Z2976,(R Z7089 u88 88),Z2976,Z2976⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26772 ok26772)
