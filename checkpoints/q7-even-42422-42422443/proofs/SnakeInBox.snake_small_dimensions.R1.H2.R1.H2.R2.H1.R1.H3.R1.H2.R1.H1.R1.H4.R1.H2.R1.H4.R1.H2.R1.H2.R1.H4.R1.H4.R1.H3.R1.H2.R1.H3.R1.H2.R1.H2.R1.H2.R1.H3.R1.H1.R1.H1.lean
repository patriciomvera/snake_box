import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s36821 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658067569) (lf 6789149493632830849036) (lf 57349)) (node (lf 1564827) (lf 100066497314856) (lf 1564827) (lf 1564827)) (node (lf 1564859) (lf 8043591149838238384156) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 9298059835337991585850) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490004103) (lf 3457321) (lf 111060607123476) (lf 13490004103)) (node (lf 57727112241161) (lf 1135014320159031342) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241738765) (lf 837768490630152232) (lf 6241738765) (lf 6241738765)) (node (lf 1135039063399416036) (lf 1135039055815114836) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731956877) (lf 3293523) (lf 828753594928267302) (lf 9731956877)) (node (lf 102816619602099) (lf 1008916280780783688) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834326425623) (lf 1135039055815114792) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306045013) (lf 1004423675128807474) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1220745) (lf 3506557) (lf 120958627840056) (lf 1220745)) (node (lf 9076653869361651925158) (lf 1134986279256424464) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 6862999539014284247086) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615675) (lf 8707529810309797806088) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1335431) (lf 3187075) (lf 101164465455116) (lf 1335431)) (node (lf 1319057) (lf 136350381572136) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 85767544635420) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500738633) (lf 1008919572671742016) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476885643) (lf 3277107) (lf 8707610890496253411364) (lf 11476885643)) (node (lf 102816082649227) (lf 107214598209590) (lf 102816082649227) (lf 102816082649227)) (node (lf 16040714383) (lf 1080963973643681832) (lf 16040714383) (lf 16040714383)) (node (lf 16175194287) (lf 14966390792) (lf 16175194287) (lf 16175194287))) (node (node (lf 10134659219) (lf 3293533) (lf 8707755006783841157158) (lf 10134659219)) (node (lf 64325255864371) (lf 136352529055828) (lf 64325255864371) (lf 64325255864371)) (node (lf 1843401) (lf 981883680853491756) (lf 1843401) (lf 1843401)) (node (lf 9298276040563618513076) (lf 129757338239036) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12550643867) (lf 878301992559493136) (lf 1044946171204288572) (lf 12550643867)) (node (lf 12416639157) (lf 1008885487811166224) (lf 12416639157) (lf 12416639157)) (node (lf 1585337444088922204) (lf 98961684168756) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 68727329366109) (lf 7305658325498614562824) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 11074084997) (lf 3195149) (lf 8707754992490189996044) (lf 11074084997)) (node (lf 88255274414894044227608610) (lf 109964249595948) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7896134315035445444742) (lf 981870486714220572) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129425608) (lf 7896134315027861192776) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 80999653353768227677749252) (lf 3408193) (lf 7305739405685070168100) (lf 80999653353768227677749252)) (node (lf 59926403915789) (lf 1008913531397734458) (lf 59926403915789) (lf 59926403915789)) (node (lf 1080987069697294480) (lf 131948912050216) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16175194349) (lf 122605479100436) (lf 16175194349) (lf 16175194349))) (node (node (lf 10182981059645553156100) (lf 3178857) (lf 127554758180906) (lf 10182981059645553156100)) (node (lf 64324987297813) (lf 1117024662070427760) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410684874907) (lf 1008908577555300396) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577781943) (lf 15571083368) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280076) (lf 89620666974236) (lf 120960372670546) (lf 85837127663781805736280076)) (node (lf 855786745484361882) (lf 9150593946049359642640) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925349) (lf 8265105214304626065460) (lf 1925349) (lf 1925349)) (node (lf 9445872513900345131228) (lf 8707691939896383438856) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355901063) (lf 3522845) (lf 7305658332095684329492) (lf 13355901063)) (node (lf 88858040197222780681601030) (lf 138546787147820) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012041) (lf 102258474057768) (lf 15638012041) (lf 15638012041)) (node (lf 9224444023324234301610) (lf 9298239987019668127816) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745239183) (lf 3162443) (lf 134151425392676) (lf 11745239183)) (node (lf 1425552) (lf 123151745286179) (lf 1425552) (lf 1425552)) (node (lf 120410953375891) (lf 123151745450024) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986896947) (lf 12819152934) (lf 7986896947) (lf 7986896947))) (node (node (lf 1761431) (lf 3277173) (lf 115460666966066) (lf 1761431)) (node (lf 1098977826827436180) (lf 819734300642836496) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8389369947) (lf 1080973869248479276) (lf 8389369947) (lf 8389369947)) (node (lf 16712130745) (lf 6051162634893771505672) (lf 16712130745) (lf 16712130745))) (node (node (lf 270363) (lf 963877533110681628) (lf 8707908153360427843666) (lf 270363)) (node (lf 35738221977629) (lf 819740897712635932) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852597349) (lf 9298059833138968330294) (lf 7852597349) (lf 7852597349)) (node (lf 2105591) (lf 8707908112678497615880) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 155655) (lf 8658034785) (lf 8560036924712169029644) (lf 155655)) (node (lf 1826967) (lf 10939269160) (lf 1826967) (lf 1826967)) (node (lf 11806492703664705601592) (lf 6863008536317934354460) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257831) (lf 9150593969139103825978) (lf 15638257831) (lf 15638257831))) (node (node (lf 900799099506311300) (lf 3244331) (lf 129752305074196) (lf 900799099506311300)) (node (lf 57728185999369) (lf 878304193998700596) (lf 57728185999369) (lf 57728185999369)) (node (lf 182525104832524) (lf 963869282075574312) (lf 182525104832524) (lf 182525104832524)) (node (lf 138554371817700) (lf 9298167937122211463254) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 88520417976457) (lf 3359063) (lf 8707691956389057855526) (lf 88520417976457)) (node (lf 133603213615283) (lf 113262784577614) (lf 133603213615283) (lf 133603213615283)) (node (lf 16577650899) (lf 837765192095219756) (lf 16577650899) (lf 16577650899)) (node (lf 112434676557187077582389332) (lf 12348809272) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1515681) (lf 3408255) (lf 8560280143281303289912) (lf 1515681)) (node (lf 1515577) (lf 8264952072126085890064) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520860) (lf 819754092523339828) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599027) (lf 6567779555349635563528) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1597579) (lf 3260675) (lf 9395732492) (lf 1597579)) (node (lf 319523) (lf 95668450738220) (lf 319523) (lf 319523)) (node (lf 47833655336967) (lf 1116978477548437532) (lf 47833655336967) (lf 47833655336967)) (node (lf 66527500509225) (lf 136347495596096) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1155085) (lf 3359031) (lf 93469494558756) (lf 1155085)) (node (lf 1053944579064422562) (lf 1008913531129298998) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13893181585) (lf 102260219002920) (lf 13893181585) (lf 13893181585)) (node (lf 16040911023) (lf 1004384090159480844) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 3408225) (lf 97867943788586) (lf 12013723795)) (node (lf 29140480991253) (lf 1080981571400237142) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 1135006070465789996) (lf 1794139) (lf 1794139)) (node (lf 1135043461982748852) (lf 14966898758) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12550627467) (lf 79169334018064) (lf 1062977062656868412) (lf 12550627467)) (node (lf 136351858475188) (lf 7896107262643771342864) (lf 136351858475188) (lf 136351858475188)) (node (lf 1585337444088922144) (lf 1135006070465888308) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 114852675792889672658419804) (lf 765686707470549000) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 738671712145571973) (lf 3440913) (lf 8560280119092047478796) (lf 738671712145571973)) (node (lf 125906229436549) (lf 13086916652) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 1134992876326518812) (lf 1646665) (lf 1646665)) (node (lf 7315742795) (lf 981894675970031688) (lf 7315742795) (lf 7315742795))) (node (node (lf 702640716170477700) (lf 3522881) (lf 9002839860469435924516) (lf 702640716170477700)) (node (lf 25841409253391) (lf 1135009371618508858) (lf 25841409253391) (lf 25841409253391)) (node (lf 63227757764691) (lf 109956800512040) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175177961) (lf 1004423673115541524) (lf 16175177961) (lf 16175177961))) (node (node (lf 10537312389) (lf 3342697) (lf 8707773023381373927466) (lf 10537312389)) (node (lf 101716973740181) (lf 702640709660016656) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191345281055680184474) (lf 109955995140140) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528306077753) (lf 16376127604) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506572230805) (lf 878297595318222876) (lf 127558113624156) (lf 121506572230805)) (node (lf 9224227823600260169882) (lf 819740897712603164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 8855446060660679245876) (lf 1925351) (lf 1925351)) (node (lf 1139548161054703836) (lf 1062924286098374664) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 22541129293831) (lf 3178789) (lf 97866467393556) (lf 22541129293831)) (node (lf 127005875364007) (lf 878304193596047406) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214667) (lf 5637505064) (lf 5302214667) (lf 5302214667)) (node (lf 7315742765) (lf 1135020364117213262) (lf 7315742765) (lf 7315742765))) (node (node (lf 11745222791) (lf 3391821) (lf 8707854084876131860516) (lf 11745222791)) (node (lf 16107552912) (lf 131952334995520) (lf 16107552912) (lf 16107552912)) (node (lf 1089990970752647314) (lf 981902372551442472) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846332147) (lf 122606955495466) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642887) (lf 3375481) (lf 134152364916786) (lf 14429642887)) (node (lf 30239992635415) (lf 963849490866176016) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057749) (lf 1008919572671741996) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114409) (lf 630578718649188360) (lf 16712114409) (lf 16712114409))) (node (node (lf 221207) (lf 1080971123422527516) (lf 221207) (lf 221207)) (node (lf 68723839311901) (lf 927827290380140572) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564517) (lf 9298276005921082507318) (lf 7852564517) (lf 7852564517)) (node (lf 2056439) (lf 6789068428839538032652) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8657838145) (lf 93467883945996) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 13086916648) (lf 4362346525) (lf 4362346525)) (node (lf 1597507) (lf 837755296893321244) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 927851479636181056) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885902347) (lf 3391789) (lf 8707908119275567382548) (lf 2885902347)) (node (lf 1400875) (lf 107214463991860) (lf 1400875) (lf 1400875)) (node (lf 61028197556295) (lf 1116991671687872552) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584210991) (lf 9150666047623862812768) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187981) (lf 3490135) (lf 1062940778772791334) (lf 1187981)) (node (lf 8929061901273753084066) (lf 1008919579315667022) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116066455) (lf 1008901980485435436) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028083) (lf 1004423675531460664) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3959660571) (lf 13086556195) (lf 13288128572) (lf 3959660571)) (node (lf 35737953558569) (lf 8264961079325340647440) (lf 35737953558569) (lf 35737953558569)) (node (lf 778331) (lf 9150404814656219037748) (lf 778331) (lf 778331)) (node (lf 16846315739) (lf 8117306057544056471560) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 872488965) (lf 3482023) (lf 1062926485121630220) (lf 872488965)) (node (lf 1368227) (lf 100066497314860) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 7896107269240841109532) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487591464) (lf 1117012562409111616) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 24740152582149) (lf 3359035) (lf 8707628904894762926116) (lf 24740152582149)) (node (lf 33538124898341) (lf 102265520652346) (lf 33538124898341) (lf 33538124898341)) (node (lf 16175079625) (lf 1116994970222805032) (lf 16175079625) (lf 16175079625)) (node (lf 13577380161132323242088) (lf 12818939916) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161436819) (lf 3514795) (lf 11408998442) (lf 14161436819)) (node (lf 33538930286613) (lf 1008926176385433690) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357895706) (lf 100061195714604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986667575) (lf 14094426194) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 107212048072720) (lf 127556637229126) (lf 1286173)) (node (lf 67623924949035) (lf 7896134284241535614992) (lf 67623924949035) (lf 67623924949035)) (node (lf 2105569) (lf 9150485879449511854132) (lf 2105569) (lf 2105569)) (node (lf 114852675792886373586534460) (lf 97865662087176) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4765048839) (lf 3178773) (lf 6125057704176870785044) (lf 4765048839)) (node (lf 1026919682161262724) (lf 119859854393388) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1477237857281687560) (lf 9150593952646429409308) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16846266603) (lf 1135017065582329928) (lf 16846266603) (lf 16846266603))) (node (node (lf 85771571798148) (lf 3227975) (lf 1062939679261163556) (lf 85771571798148)) (node (lf 11745452199) (lf 109955995164736) (lf 11745452199) (lf 11745452199)) (node (lf 50033618214931) (lf 1117002666804314152) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974509) (lf 860288694903832612) (lf 1974509) (lf 1974509))) (node (node (lf 810733704834072708) (lf 3375473) (lf 828760191998033970) (lf 810733704834072708)) (node (lf 134702322573461) (lf 702640711002193936) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810525) (lf 119852807749676) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466164280) (lf 1099000918181838922) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 121506840682637) (lf 878304192388087836) (lf 134155988795496) (lf 121506840682637)) (node (lf 68723839311931) (lf 85767544438812) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 9298276004821570879540) (lf 1990891) (lf 1990891)) (node (lf 1056879) (lf 120955406614536) (lf 1056879) (lf 1056879)))) (node (node (node (lf 40134926016521) (lf 3309861) (lf 8117396136133673811988) (lf 40134926016521)) (node (lf 1035923583015338118) (lf 927848737299611694) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314800843) (lf 131948911886376) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194605) (lf 8855419053356566134862) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187857) (lf 3408207) (lf 9003074047650059616292) (lf 1187857)) (node (lf 32439150206995) (lf 138549404860480) (lf 32439150206995) (lf 32439150206995)) (node (lf 64327135158293) (lf 1135024762163740712) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 1004423674591936554) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237141) (lf 3473785) (lf 12348522552) (lf 1237141)) (node (lf 101717107957927) (lf 810727101253910544) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057693) (lf 1008926169741606956) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956185273) (lf 8707493781512778776584) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86441664369572614215221262) (lf 10939105320) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570745373) (lf 1008892084880769052) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443613413) (lf 1008908577555349562) (lf 16443613413) (lf 16443613413)) (node (lf 2023663) (lf 6789140486433576091660) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1335429) (lf 17249018097) (lf 8707628891700623392780) (lf 1335429)) (node (lf 6510092321) (lf 123156241842216) (lf 6510092321) (lf 6510092321)) (node (lf 1630403) (lf 8855274910680699322396) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 1008916274136809536) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476770955) (lf 3522863) (lf 747687702123823140) (lf 11476770955)) (node (lf 58827831894059) (lf 878304194132918326) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 900819985864507432) (lf 16040714443) (lf 16040714443)) (node (lf 7449731119) (lf 860280996443275272) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422724115) (lf 3473755) (lf 120957419880486) (lf 3422724115)) (node (lf 1482805) (lf 117660831105108) (lf 1482805) (lf 1482805)) (node (lf 1843415) (lf 900818886352863276) (lf 1843415) (lf 1843415)) (node (lf 139104933028021) (lf 778300) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6107127819) (lf 89619861667856) (lf 15570108476) (lf 6107127819)) (node (lf 66524816023605) (lf 9297996761853464100880) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827035) (lf 8264979113515059462196) (lf 1827035) (lf 1827035)) (node (lf 16846119099) (lf 6272640657369000624136) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2483134469) (lf 3260681) (lf 120955675049996) (lf 2483134469)) (node (lf 29140078370853) (lf 107214866432044) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393151111) (lf 9150485866255372320796) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803273) (lf 1135030259721961536) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3020038157) (lf 3277117) (lf 8560090981101837107236) (lf 3020038157)) (node (lf 59927477723179) (lf 107214866645050) (lf 59927477723179) (lf 59927477723179)) (node (lf 131956429406408) (lf 5637668904) (lf 131956429406408) (lf 131956429406408)) (node (lf 1657395039200723048) (lf 1099000914021089292) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10182836931262867980292) (lf 3228003) (lf 108863060230186) (lf 10182836931262867980292)) (node (lf 64325255864341) (lf 1080987066810892384) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139083) (lf 102258876825644) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130743) (lf 14764728412) (lf 16712130743) (lf 16712130743))) (node (node (lf 51131384569877) (lf 1008913528579162128) (lf 120959835799626) (lf 51131384569877)) (node (lf 102816351084699) (lf 1134986279256752144) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 1008905279020630068) (lf 876647) (lf 876647)) (node (lf 141304224719085) (lf 828737102253850632) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13355786375) (lf 3375389) (lf 90169885884436) (lf 13355786375)) (node (lf 30239321546759) (lf 131954482479148) (lf 30239321546759) (lf 30239321546759)) (node (lf 13490512009) (lf 9298275991627431346204) (lf 13490512009) (lf 13490512009)) (node (lf 16040943787) (lf 9298140907827865796680) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301739535) (lf 3424585) (lf 115459727441956) (lf 5301739535)) (node (lf 16040452263) (lf 13086916672) (lf 16040452263) (lf 16040452263)) (node (lf 102157552558725185994768402) (lf 981897974504865832) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2105585) (lf 11006631972) (lf 2105585) (lf 2105585))) (node (node (lf 5838921751) (lf 3482023) (lf 1044932977064640562) (lf 5838921751)) (node (lf 134702322458773) (lf 9150287701274697891856) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332555816989) (lf 138546787123244) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712130805) (lf 1099000919389798492) (lf 16712130805) (lf 16712130805))) (node (node (lf 990879889489084564) (lf 900827138327379996) (lf 8707908146763358076998) (lf 990879889489084564)) (node (lf 33539064438813) (lf 1080949679992406044) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990819) (lf 100061195796534) (lf 1990819) (lf 1990819)) (node (lf 974959) (lf 8117459179931387346952) (lf 974959) (lf 974959)))) (node (node (node (lf 9740205152082650513412) (lf 3260711) (lf 990873288056471572) (lf 9740205152082650513412)) (node (lf 22542605918217) (lf 1008913530592428078) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053955576127045770) (lf 95661806960680) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389500973) (lf 1080987063388209236) (lf 8389500973) (lf 8389500973))) (node (node (lf 1224996691971784716) (lf 3539279) (lf 8560054953404329705510) (lf 1224996691971784716)) (node (lf 92484965266054652776169490) (lf 963880284506996808) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12544308438262509879316) (lf 1080987063388209192) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007157) (lf 12819251250) (lf 2007157) (lf 2007157))) (node (node (lf 10805747849) (lf 3219847) (lf 1098979471933276216) (lf 10805747849)) (node (lf 135802102669479) (lf 900799095143497744) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369885) (lf 1135030259721961516) (lf 8389369885) (lf 8389369885)) (node (lf 2056315) (lf 81372987424776) (lf 2056315) (lf 2056315))) (node (node (lf 1564833) (lf 98959536488483) (lf 1564833) (lf 1564833)) (node (lf 532543) (lf 6862999529118679597084) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 7600959380553625829434) (lf 1892455) (lf 1892455)) (node (lf 1958079) (lf 8117306059743079727116) (lf 1958079) (lf 1958079)))))) (node (node (node (node (node (lf 90117) (lf 8658067553) (lf 747674507984289804) (lf 90117)) (node (lf 1826971) (lf 107214597963816) (lf 1826971) (lf 1826971)) (node (lf 1564855) (lf 8264952078723155656732) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 1135009369000935482) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731907717) (lf 3506473) (lf 115458653700116) (lf 9731907717)) (node (lf 31338833158153) (lf 819754099167117364) (lf 31338833158153) (lf 31338833158153)) (node (lf 7315480589) (lf 98960341893160) (lf 7315480589) (lf 7315480589)) (node (lf 1135039063399416036) (lf 1135043453861691476) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731956877) (lf 3342675) (lf 101166210285606) (lf 9731956877)) (node (lf 100617462112403) (lf 1080973874818842696) (lf 100617462112403) (lf 100617462112403)) (node (lf 12618104422856248672278) (lf 1135043453861691432) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528305913909) (lf 1099000916571226162) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1515669) (lf 3539325) (lf 127555697705016) (lf 1515669)) (node (lf 9076653869361651925142) (lf 6715425569931664982032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218653) (lf 9150395804158429397038) (lf 139103322218653) (lf 139103322218653)) (node (lf 8255332411) (lf 9002677715489687502856) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1597575) (lf 3195139) (lf 8117396131735627300876) (lf 1597575)) (node (lf 1843361) (lf 136352529055784) (lf 1843361) (lf 1843361)) (node (lf 56630151028807) (lf 981870486714056732) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642313) (lf 119852807913536) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624369291) (lf 3309875) (lf 9002758795676143108132) (lf 13624369291)) (node (lf 129205167055019) (lf 963877534855512118) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 1116992771199516712) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 1044940126038065160) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403094675) (lf 3342685) (lf 8707773021182350671910) (lf 10403094675)) (node (lf 33538661834789) (lf 138551552344148) (lf 33538661834789) (lf 33538661834789)) (node (lf 2040033) (lf 1008905279020367916) (lf 2040033) (lf 2040033)) (node (lf 1135043461982863540) (lf 134155384815676) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14698127515) (lf 837759150552727568) (lf 1044956066809086012) (lf 14698127515)) (node (lf 136901614297269) (lf 1116971880478670864) (lf 136901614297269) (lf 136901614297269)) (node (lf 1585320401457348640) (lf 1008905279020466228) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 68727329366077) (lf 8117315064743311228936) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10000375941) (lf 3293453) (lf 8707773006888699510796) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 113260637044780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 1008892084881096732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664621465800) (lf 8265069196502723313736) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 86321394720907) (lf 3440961) (lf 8117396144929766834212) (lf 86321394720907)) (node (lf 59927477723149) (lf 1080966176089964602) (lf 59927477723149) (lf 59927477723149)) (node (lf 131956429357200) (lf 136347495432232) (lf 131956429357200) (lf 131956429357200)) (node (lf 16175194345) (lf 12819005460) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537312403) (lf 3211625) (lf 129753781469226) (lf 10537312403)) (node (lf 93091568025198314593337380) (lf 1135039060579942512) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 138003407855771) (lf 1080966172666970156) (lf 138003407855771) (lf 138003407855771)) (node (lf 16577650871) (lf 15839256684) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663780156267462668) (lf 107212853018652) (lf 127557442535506) (lf 85837127663780156267462668)) (node (lf 1126004372998078634) (lf 9298167898639304491024) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990885) (lf 9150548929844295155764) (lf 1990885) (lf 1990885)) (node (lf 1153060609606975724) (lf 9127297032) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 8560036929110215540756) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 138551552344108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012041) (lf 4295327784) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 9298276015816687157320) (lf 1941613) (lf 1941613))) (node (node (lf 13892722831) (lf 3244363) (lf 8707755005684329529380) (lf 13892722831)) (node (lf 1966254) (lf 123156241842240) (lf 1966254) (lf 1966254)) (node (lf 1089990970954113218) (lf 131948912214056) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255332403) (lf 11140849702) (lf 8255332403) (lf 8255332403))) (node (node (lf 12282159251) (lf 3309941) (lf 120958225186866) (lf 12282159251)) (node (lf 1098979476296204436) (lf 79169132494864) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6241869853) (lf 1117002666804314156) (lf 6241869853) (lf 6241869853)) (node (lf 141303956283625) (lf 6124949611188743929864) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 270359) (lf 981891931620196380) (lf 8707908158857985982556) (lf 270359)) (node (lf 68723839311925) (lf 837755296490553372) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047258149) (lf 1116992771199762486) (lf 7047258149) (lf 7047258149)) (node (lf 2105583) (lf 9003056017858387312648) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 155659) (lf 8658034753) (lf 8707610877302113878028) (lf 155659)) (node (lf 8191210140627507527822) (lf 13086752808) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 96718788228421268288241696) (lf 819740898383806492) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 9298167921729048674362) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 3260715) (lf 134150351650836) (lf 1138699)) (node (lf 10920940896786378440740) (lf 98966985769012) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1495254456089526284) (lf 981883680853491752) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 138554573168868) (lf 8855446081551400173658) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9731940489) (lf 3408215) (lf 11140562982) (lf 9731940489)) (node (lf 102816619585683) (lf 963883583041880142) (lf 102816619585683) (lf 102816619585683)) (node (lf 14430134423) (lf 95661806960684) (lf 14430134423) (lf 14430134423)) (node (lf 112434676557187077582389300) (lf 14966784056) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1515657) (lf 3441023) (lf 9003002001051137835064) (lf 1515657)) (node (lf 35737953558581) (lf 9150395787665754980368) (lf 35737953558581) (lf 35737953558581)) (node (lf 1135030266232520860) (lf 7379517383576880857140) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599019) (lf 6789140484234552836104) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597587) (lf 3285391) (lf 909804095509331980) (lf 1597587)) (node (lf 352291) (lf 98966985670700) (lf 352291) (lf 352291)) (node (lf 98531217821735768226848834) (lf 1134992876326354972) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807751488355205487820840) (lf 138546787287104) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 24740152582155) (lf 3424567) (lf 7305676355290286866468) (lf 24740152582155)) (node (lf 1053937981793255562) (lf 1080971125167358006) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16175079631) (lf 963872580610506792) (lf 16175079631) (lf 16175079631)) (node (lf 16040714415) (lf 1004392886252634124) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161207443) (lf 3440993) (lf 828755793951522858) (lf 14161207443)) (node (lf 64324987412517) (lf 1117010368419266646) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133398278219) (lf 837769590141796396) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023543) (lf 13557555274) (lf 2023543) (lf 2023543))) (node (node (lf 14698111115) (lf 107212047908880) (lf 111063962566726) (lf 14698111115)) (node (lf 1531963) (lf 8265042144118633463824) (lf 1531963) (lf 1531963)) (node (lf 1843421) (lf 900818887158333492) (lf 1843421) (lf 1843421)) (node (lf 114852675792889672658288700) (lf 93467615510536) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1105927) (lf 3457297) (lf 8707854071681992327180) (lf 1105927)) (node (lf 98967120789636) (lf 117658683621420) (lf 98967120789636) (lf 98967120789636)) (node (lf 57729259986953) (lf 8265105201110486532124) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 1008916274136907848) (lf 7315742763) (lf 7315742763))) (node (node (lf 79174300680324) (lf 3547567) (lf 11006345252) (lf 79174300680324)) (node (lf 61026049810471) (lf 1135014320964337722) (lf 61026049810471) (lf 61026049810471)) (node (lf 47834460741651) (lf 981894675969933352) (lf 47834460741651) (lf 47834460741651)) (node (lf 16175177961) (lf 1062972117538930708) (lf 16175177961) (lf 16175177961))) (node (node (lf 12147990677) (lf 3178861) (lf 8707854088174666743850) (lf 12147990677)) (node (lf 134702591025331) (lf 6641530507245635469328) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029675162) (lf 113254932676652) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710259515496) (lf 16375513183) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 121506572230797) (lf 878300893853155356) (lf 129757136912476) (lf 121506572230797)) (node (lf 35738222026805) (lf 837755296490520604) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990887) (lf 9150593965840568942644) (lf 1990887) (lf 1990887)) (node (lf 1153060609204256988) (lf 108860778528776) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 40133315338247) (lf 3195173) (lf 8560090972305744085012) (lf 40133315338247)) (node (lf 127005338427527) (lf 95668450885678) (lf 127005338427527) (lf 127005338427527)) (node (lf 7181393995) (lf 117653515894824) (lf 7181393995) (lf 7181393995)) (node (lf 7584194661) (lf 8043744299713359953998) (lf 7584194661) (lf 7584194661))) (node (node (lf 13892706439) (lf 3457357) (lf 9003001990056021557284) (lf 13892706439)) (node (lf 1966224) (lf 131954482479168) (lf 1966224) (lf 1966224)) (node (lf 8929206034056095482002) (lf 1008923970718318632) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662547) (lf 12819185706) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 3408249) (lf 8560235103986494619698) (lf 14429905047)) (node (lf 93696104730989123407855654) (lf 1008885487810969616) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555767837) (lf 123151745450028) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905641238713) (lf 76974940848136) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 221199) (lf 1116999920441557020) (lf 221199) (lf 221199)) (node (lf 33538661785629) (lf 85767544471580) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906709733) (lf 900822184887844922) (lf 15906709733) (lf 15906709733)) (node (lf 2056431) (lf 81373255860236) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1106053) (lf 17249050873) (lf 7305676342096147333132) (lf 1106053)) (node (lf 6509830173) (lf 117660831105064) (lf 6509830173) (lf 6509830173)) (node (lf 581699) (lf 7379535384781250838556) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 109956800512064) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 3359023) (lf 6272640672762163413028) (lf 5033517067)) (node (lf 32438747504683) (lf 1008913530995081268) (lf 32438747504683) (lf 32438747504683)) (node (lf 12322920488879339945998) (lf 1135006070465789992) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449960527) (lf 9298240000213807661152) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187977) (lf 3359067) (lf 108862791794726) (lf 1187977)) (node (lf 8929043885775664726162) (lf 1080977173353726030) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 819754091852234796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641320629) (lf 1044940129259290680) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 6107144219) (lf 13086752803) (lf 13556596796) (lf 6107144219)) (node (lf 66524816023607) (lf 9150404794865009737744) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 837768491032854580) (lf 778327) (lf 778327)) (node (lf 16846315707) (lf 8560027915313891016712) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 108861046964236) (lf 1409359877)) (node (lf 1400995) (lf 107214597963820) (lf 1400995) (lf 1400995)) (node (lf 98531217821735768159698950) (lf 8043681221830785957916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751488355205353373736) (lf 1135026961187029056) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1140957189) (lf 3391803) (lf 6789203550022498926628) (lf 1140957189)) (node (lf 24741897609229) (lf 107214866481210) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101141137) (lf 1135009369000722472) (lf 15101141137) (lf 15101141137)) (node (lf 13577380161132323242088) (lf 9396019212) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1220629) (lf 3539297) (lf 990885382684377130) (lf 1220629)) (node (lf 64325524332597) (lf 1080983770423492698) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733439179) (lf 1008906378532012076) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130803) (lf 14093639762) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537319477269) (lf 963877532305375248) (lf 129755660517446) (lf 33537319477269)) (node (lf 94905178124558541550665754) (lf 8265069165716397735952) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843361) (lf 9298059832039456702516) (lf 1843361) (lf 1843361)) (node (lf 139105067245805) (lf 7748434226463977652232) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 9597689991) (lf 3277077) (lf 6567779561946705330196) (lf 9597689991)) (node (lf 1026919682161262724) (lf 123156241842220) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 180326886875144) (lf 9298167905236374257692) (lf 180326886875144) (lf 180326886875144)) (node (lf 15906726091) (lf 8043744296414825070664) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 3260743) (lf 1098968476816998436) (lf 1171471)) (node (lf 11745452175) (lf 109964249595968) (lf 11745452175) (lf 11745452175)) (node (lf 63227757748243) (lf 1135017065582231592) (lf 63227757748243) (lf 63227757748243)) (node (lf 17248952553) (lf 1004403882979688484) (lf 17248952553) (lf 17248952553))) (node (node (lf 1237015) (lf 3408241) (lf 101167015591986) (lf 1237015)) (node (lf 101716973625493) (lf 7379400270195359711248) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332555817045) (lf 123151745286188) (lf 53332555817045) (lf 53332555817045)) (node (lf 13872528070710259417144) (lf 1098993770618060882) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 121506572181645) (lf 89620667170844) (lf 134156257230956) (lf 121506572181645)) (node (lf 33539064504365) (lf 963856087935942684) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925315) (lf 837769590544482358) (lf 1925315) (lf 1925315)) (node (lf 1056863) (lf 127552476479496) (lf 1056863) (lf 1056863)))) (node (node (node (lf 9740061023700435124228) (lf 3326245) (lf 9002839851673342902292) (lf 9740061023700435124228)) (node (lf 1035927981061849222) (lf 107214061338670) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416439435) (lf 136347495268392) (lf 120410416439435) (lf 120410416439435)) (node (lf 8389501029) (lf 9298140911126400680014) (lf 8389501029) (lf 8389501029))) (node (node (lf 18143082815497) (lf 3440975) (lf 6789167522324991524902) (lf 18143082815497)) (node (lf 63225878454323) (lf 138551552344128) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327672045589) (lf 1008926169741606952) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315731) (lf 1004403883919212594) (lf 16846315731) (lf 16846315731))) (node (node (lf 12416376969) (lf 3506553) (lf 990893079265771576) (lf 12416376969)) (node (lf 101717107957911) (lf 819734300642869264) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369941) (lf 1135026961187029036) (lf 8389369941) (lf 8389369941)) (node (lf 17249018041) (lf 6051198663690790535176) (lf 17249018041) (lf 17249018041))) (node (node (lf 1319067) (lf 4496654376) (lf 1319067) (lf 1319067)) (node (lf 95509714830349899919687724) (lf 1080949679992438812) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15906676901) (lf 1080966172667019322) (lf 15906676901) (lf 15906676901)) (node (lf 2023647) (lf 738667308729532428) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1597573) (lf 17248952545) (lf 9002776796880513089548) (lf 1597573)) (node (lf 1319069) (lf 123158389325864) (lf 1319069) (lf 1319069)) (node (lf 1663171) (lf 9150422815860589019164) (lf 1663171) (lf 1663171)) (node (lf 62129454243881) (lf 1080973869248479296) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624254603) (lf 3162419) (lf 91270471270436) (lf 13624254603)) (node (lf 90068884532267570048622626) (lf 107214598045750) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13893197967) (lf 100061195714600) (lf 13893197967) (lf 13893197967)) (node (lf 16175194347) (lf 122604673794056) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570207763) (lf 3490139) (lf 127554489745446) (lf 5570207763)) (node (lf 33538930286643) (lf 119859854393428) (lf 33538930286643) (lf 33538930286643)) (node (lf 16711868617) (lf 927840484519739436) (lf 16711868617) (lf 16711868617)) (node (lf 136905641205941) (lf 1826876) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 6107389979) (lf 107212047712272) (lf 15838576700) (lf 6107389979)) (node (lf 66524279119913) (lf 900799095143661584) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827031) (lf 9150422829054728552500) (lf 1827031) (lf 1827031)) (node (lf 9298289549712696230074) (lf 6789149491433807593480) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 2483200005) (lf 3293449) (lf 127552744914956) (lf 2483200005)) (node (lf 24741763391493) (lf 10939269164) (lf 24741763391493) (lf 24741763391493)) (node (lf 127007486173319) (lf 9298059818845317169180) (lf 127007486173319) (lf 127007486173319)) (node (lf 9150666052579048063176) (lf 1117024657037197376) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1946263557) (lf 3309885) (lf 9002812838871671652388) (lf 1946263557)) (node (lf 59926403964941) (lf 981886984287633466) (lf 59926403964941) (lf 59926403964941)) (node (lf 123159128375440) (lf 117653516058664) (lf 123159128375440) (lf 123159128375440)) (node (lf 1657395039200706664) (lf 1004392886789505044) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10182981059645553156114) (lf 3260771) (lf 111062083518506) (lf 10182981059645553156114)) (node (lf 33538661720085) (lf 1080987068958376032) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733373595) (lf 900822184887795756) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577880279) (lf 14967079004) (lf 16577880279) (lf 16577880279))) (node (node (lf 51131384569869) (lf 1080971122617221136) (lf 127556905664586) (lf 51131384569869)) (node (lf 138001260109995) (lf 8265105194513416765456) (lf 138001260109995) (lf 138001260109995)) (node (lf 942183) (lf 1080962874132299828) (lf 942183) (lf 942183)) (node (lf 141304224719069) (lf 101164197019656) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11208351879) (lf 3391773) (lf 8560027921910960783380) (lf 11208351879)) (node (lf 56628540153895) (lf 136350381572140) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638012103) (lf 95660598984744) (lf 15638012103) (lf 15638012103)) (node (lf 16846250187) (lf 8855446071655795523656) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301985295) (lf 3457353) (lf 120957285662756) (lf 5301985295)) (node (lf 131403384971431) (lf 117660831105088) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438002440724053245970) (lf 1117005965339246632) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 14966620196) (lf 1990771) (lf 1990771))) (node (node (lf 1237139) (lf 3506545) (lf 1098976173398392882) (lf 1237139)) (node (lf 828761849185206420) (lf 9297861653864642740240) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6241869909) (lf 927851479636181036) (lf 6241869909) (lf 6241869909)) (node (lf 136905775554745) (lf 1062977062656868447) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 990879889489084556) (lf 927831143905607708) (lf 8117513259410799607882) (lf 990879889489084556)) (node (lf 68723570860077) (lf 1116978477548240924) (lf 68723570860077) (lf 68723570860077)) (node (lf 8929278100447367282850) (lf 1008906378532094006) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 909407) (lf 8707773004689676255240) (lf 909407) (lf 909407)))) (node (node (node (lf 9740205152083120300038) (lf 3309863) (lf 1044916484390223892) (lf 9740205152083120300038)) (node (lf 57727112241189) (lf 1080971124630487086) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173196812426) (lf 900815587817930792) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 110016824881924623630630956) (lf 1117015860944044116) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1224996691971784712) (lf 3162451) (lf 8707628905994274553894) (lf 1224996691971784712)) (node (lf 92487031301390908245950482) (lf 981894683016511560) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1531287651155091476) (lf 1117015860944044072) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 66528306159701) (lf 11946156082) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12416458901) (lf 3375485) (lf 108863999754296) (lf 12416458901)) (node (lf 135801968418983) (lf 927820693310373904) (lf 135801968418983) (lf 135801968418983)) (node (lf 105181121531399715726983196) (lf 1117024657037197356) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8389615731) (lf 7305577260705321746440) (lf 8389615731) (lf 8389615731))) (node (node (lf 1826977) (lf 98966985670696) (lf 1826977) (lf 1826977)) (node (lf 516155) (lf 810733699129049116) (lf 516155) (lf 516155)) (node (lf 7986815079) (lf 900822185693216826) (lf 7986815079) (lf 7986815079)) (node (lf 9445859000902036996286) (lf 8560027917512914272268) (lf 9445859000902036996286) (lf 9445859000902036996286)))))) (node (node (node (node (node (lf 155653) (lf 8658067521) (lf 91268860657676) (lf 155653)) (node (lf 1237135) (lf 102265520603176) (lf 1237135) (lf 1237135)) (node (lf 1564847) (lf 9150395794262824747036) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 8265123232001670463546) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490004101) (lf 3522857) (lf 120956211920916) (lf 13490004101)) (node (lf 57728185999397) (lf 878301994975412276) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315628045) (lf 900818886352863272) (lf 7315628045) (lf 7315628045)) (node (lf 131957302051044) (lf 8265123247394833252438) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 9731956873) (lf 3391829) (lf 8117396146029278461990) (lf 9731956873)) (node (lf 133602945179827) (lf 1117002671837872200) (lf 133602945179827) (lf 133602945179827)) (node (lf 12618104422856248573974) (lf 810743593928343596) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329300565) (lf 122607895019576) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12416458889) (lf 3359103) (lf 129754720993336) (lf 12416458889)) (node (lf 9076653869361651826838) (lf 810727102059282448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553499295962) (lf 1008901980485582894) (lf 138553499295962) (lf 138553499295962)) (node (lf 8255266875) (lf 6125057697579801018376) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1204363) (lf 3219847) (lf 8560117989505461846028) (lf 1204363)) (node (lf 15100813457) (lf 138549404860456) (lf 15100813457) (lf 15100813457)) (node (lf 43435608825863) (lf 1008892084880932892) (lf 43435608825863) (lf 43435608825863)) (node (lf 66528037642281) (lf 123151745450048) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624500363) (lf 3326259) (lf 6789167521225479897124) (lf 13624500363)) (node (lf 129204361715851) (lf 981891933365026870) (lf 129204361715851) (lf 129204361715851)) (node (lf 15101190345) (lf 102258876825640) (lf 15101190345) (lf 15101190345)) (node (lf 16040943791) (lf 1044909887320743944) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013707411) (lf 3318163) (lf 8560280133385698639910) (lf 12013707411)) (node (lf 33538661834773) (lf 981902379597906006) (lf 33538661834773) (lf 33538661834773)) (node (lf 2040009) (lf 1080962874132037676) (lf 2040009) (lf 2040009)) (node (lf 1117027414004498612) (lf 13289119814) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12550627475) (lf 878304191582781456) (lf 1062970465587003452) (lf 12550627475)) (node (lf 16711622839) (lf 1134986279256588304) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450695200) (lf 1080962874132135988) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329235005) (lf 8560036922513145774088) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11074117765) (lf 3375377) (lf 8117513225325939146764) (lf 11074117765)) (node (lf 88255274414891845003001860) (lf 113262784528428) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 1080949679992766492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664621449416) (lf 9150512912042392404040) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 86321394720901) (lf 3473729) (lf 8560118002699601379364) (lf 86321394720901)) (node (lf 11068532865973856010252) (lf 1080971125435793466) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1728595) (lf 138546787123240) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 9932890132) (lf 16175194345) (lf 16175194345))) (node (node (lf 12147925139) (lf 3228009) (lf 134151828045866) (lf 12147925139)) (node (lf 93091568025198314593222676) (lf 1135043458626453624) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 138003407790235) (lf 1116994970222805036) (lf 138003407790235) (lf 138003407790235)) (node (lf 9150697582724241866934) (lf 15838576735) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736230924) (lf 89620667007004) (lf 129756465823826) (lf 85837127663781805736230924)) (node (lf 1126004372998078618) (lf 85764860084252) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876163) (lf 8265123228703135580212) (lf 1876163) (lf 1876163)) (node (lf 1153060609606975708) (lf 990866690986704904) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 7305658333200028598407) (lf 3490079) (lf 93468420816916) (lf 7305658333200028598407)) (node (lf 88859811120682653817520134) (lf 878301994572759086) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 109955994976296) (lf 1663051) (lf 1663051)) (node (lf 7584194667) (lf 981897974504915022) (lf 7584194667) (lf 7584194667))) (node (node (lf 11745222795) (lf 3342667) (lf 8707773020082839044132) (lf 11745222795)) (node (lf 16107552912) (lf 123151745310784) (lf 16107552912) (lf 16107552912)) (node (lf 981902380672499858) (lf 136347495596072) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7718199347) (lf 14966636582) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642899) (lf 3342709) (lf 127555295051826) (lf 14429642899)) (node (lf 1499191) (lf 900799095143464976) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 1135017065582231596) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018101) (lf 6272523563778688778248) (lf 17249018101) (lf 17249018101))) (node (node (lf 270351) (lf 1008895937198424092) (lf 9003074085033454960744) (lf 270351)) (node (lf 35738221912093) (lf 85766202294300) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852630117) (lf 8265105215404137693238) (lf 7852630117) (lf 7852630117)) (node (lf 2105567) (lf 6051198665889813790732) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 548875) (lf 8657969249) (lf 6789167508031340363788) (lf 548875)) (node (lf 1318945) (lf 109964249595944) (lf 1318945) (lf 1318945)) (node (lf 11806492703664705601568) (lf 7379517370382741323804) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911015) (lf 9298239979323086733370) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 3309867) (lf 8560181044298291658772) (lf 2885787659)) (node (lf 10920940896786378440712) (lf 107214463828020) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 182526178721804) (lf 1008905279020367912) (lf 182526178721804) (lf 182526178721804)) (node (lf 1957999) (lf 9298167939321234718810) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 3424599) (lf 891803990382575654) (lf 9731940489)) (node (lf 133603213631667) (lf 981897981551394894) (lf 133603213631667) (lf 133603213631667)) (node (lf 16577650887) (lf 900815587817930796) (lf 16577650887) (lf 16577650887)) (node (lf 112434528969722038816768052) (lf 1004413779926663224) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 828750302433935496) (lf 3473791) (lf 8707908139066776682552) (lf 828750302433935496)) (node (lf 31339772813353) (lf 9297969740255699828752) (lf 31339772813353) (lf 31339772813353)) (node (lf 138553499295900) (lf 819754093865517108) (lf 138553499295900) (lf 138553499295900)) (node (lf 16980599003) (lf 738665109706276872) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 7158066364012550996100) (lf 3293443) (lf 990868890009960460) (lf 7158066364012550996100)) (node (lf 417827) (lf 98960543219756) (lf 417827) (lf 417827)) (node (lf 98530627489893313900199942) (lf 7600959364060951412764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807456308923179341512744) (lf 1008923970718318656) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1140957195) (lf 3506487) (lf 8117333094534983532580) (lf 1140957195)) (node (lf 1053944578863022218) (lf 1135007172595253302) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101190289) (lf 1008908577555300392) (lf 15101190289) (lf 15101190289)) (node (lf 8855513644349823500462) (lf 1004403881369075724) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013756563) (lf 3473761) (lf 101166478721066) (lf 12013756563)) (node (lf 64324987412501) (lf 1135024766928781398) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626072694859) (lf 100059853537324) (lf 67626072694859) (lf 67626072694859)) (node (lf 8121147479) (lf 13556768842) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698373275) (lf 900827137522073616) (lf 115462009143366) (lf 14698373275)) (node (lf 33539064487979) (lf 9150485859658302554128) (lf 33539064487979) (lf 33539064487979)) (node (lf 17248821469) (lf 8265042163909842763828) (lf 17248821469) (lf 17248821469)) (node (lf 114852675792889672121417788) (lf 8560054936911655288840) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2617319431) (lf 3490065) (lf 8707908114877520871436) (lf 2617319431)) (node (lf 125356406513826) (lf 117660831105068) (lf 125356406513826) (lf 125356406513826)) (node (lf 180326886875206) (lf 8265123215508996046876) (lf 180326886875206) (lf 180326886875206)) (node (lf 7181262891) (lf 1080973869248577608) (lf 7181262891) (lf 7181262891))) (node (node (lf 85771571798154) (lf 3162439) (lf 990882084149493796) (lf 85771571798154)) (node (lf 11142328850567594852366) (lf 109955995140131) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63228026200147) (lf 1008916274136809512) (lf 63228026200147) (lf 63228026200147)) (node (lf 17248952557) (lf 1099000914557960212) (lf 17248952557) (lf 17248952557))) (node (node (lf 12147925125) (lf 3244397) (lf 8707908131370195288106) (lf 12147925125)) (node (lf 99517816152213) (lf 6715317483540607893520) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029609626) (lf 5637668908) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 113643749955258445950943288) (lf 16376389748) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521223348365) (lf 878301993364799516) (lf 134155183489116) (lf 88521223348365)) (node (lf 35738222026797) (lf 85766202261532) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892547) (lf 9298167918430513791028) (lf 1892547) (lf 1892547)) (node (lf 1056891) (lf 111059801817096) (lf 1056891) (lf 1056891)))) (node (node (node (lf 40133315338245) (lf 3227941) (lf 828743699323617300) (lf 40133315338245)) (node (lf 819750800901554310) (lf 107214061174830) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829174300683) (lf 119852807585832) (lf 58829174300683) (lf 58829174300683)) (node (lf 8389533805) (lf 8265105228598277226574) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892968591) (lf 3539277) (lf 8707908128071660404772) (lf 13892968591)) (node (lf 1466419) (lf 136350381572160) (lf 1466419) (lf 1466419)) (node (lf 64327672045651) (lf 1080981565829988392) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 11409285162) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659209) (lf 3424633) (lf 8560280139982768406578) (lf 10134659209)) (node (lf 93696104730989123407855638) (lf 1116971880478474256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389402717) (lf 136347495596076) (lf 8389402717) (lf 8389402717)) (node (lf 16712114361) (lf 8117197971152999383048) (lf 16712114361) (lf 16712114361))) (node (node (lf 188431) (lf 1134996726765027356) (lf 188431) (lf 188431)) (node (lf 68723570810925) (lf 963856087935975452) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443580645) (lf 102260219052090) (lf 16443580645) (lf 16443580645)) (node (lf 2056415) (lf 6125057699778824273932) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1138821) (lf 17249050865) (lf 8117333081340843999244) (lf 1138821)) (node (lf 4362346513) (lf 119857706909736) (lf 4362346513) (lf 4362346513)) (node (lf 614467) (lf 837755298235498524) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 963880277192015936) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 3440943) (lf 6567788577942053109796) (lf 9597722763)) (node (lf 32438613270539) (lf 1080971125033140276) (lf 32438613270539) (lf 32438613270539)) (node (lf 12322920488879339913230) (lf 837769590141796392) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449960495) (lf 9298276029010826690656) (lf 7449960495) (lf 7449960495))) (node (node (lf 1319057) (lf 3391835) (lf 111061815083046) (lf 1319057)) (node (lf 8929061900174174208146) (lf 1117005970372755534) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101255881) (lf 837768490630152236) (lf 15101255881) (lf 15101255881)) (node (lf 139104664576181) (lf 1099000916973879352) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3959644179) (lf 138551552344099) (lf 14093533244) (lf 3959644179)) (node (lf 66524279136297) (lf 837748699823554576) (lf 66524279136297) (lf 66524279136297)) (node (lf 778319) (lf 7379535397975390371892) (lf 778319) (lf 778319)) (node (lf 16846250203) (lf 8707601867903835865096) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2483101701) (lf 3178761) (lf 111060070252556) (lf 2483101701)) (node (lf 1466531) (lf 102265520603180) (lf 1466531) (lf 1466531)) (node (lf 118211393167559) (lf 8265042150715703230492) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803303) (lf 1080987063388209216) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 24740957921293) (lf 3440955) (lf 801730897652367396) (lf 24740957921293)) (node (lf 59926403964965) (lf 900827140340645946) (lf 59926403964965) (lf 59926403964965)) (node (lf 16174882961) (lf 109955995140136) (lf 16174882961) (lf 16174882961)) (node (lf 1657386792662171752) (lf 14966423564) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 46732801122323) (lf 3162467) (lf 1044928579018129450) (lf 46732801122323)) (node (lf 31339638464533) (lf 1117012567442522202) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003542139091) (lf 1116992771199516716) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130791) (lf 14966997074) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537050976269) (lf 981891930814890000) (lf 134153707094086) (lf 33537050976269)) (node (lf 94905178124558541550600218) (lf 981863889644453904) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 9150512901047276126260) (lf 843877) (lf 843877)) (node (lf 139105067245789) (lf 8560090965708674318344) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 10134560903) (lf 3293461) (lf 6789140490831622602772) (lf 10134560903)) (node (lf 1368103) (lf 123158389325868) (lf 1368103) (lf 1368103)) (node (lf 1646791) (lf 9150666010240467468316) (lf 1646791) (lf 1646791)) (node (lf 15906726059) (lf 8265105225299742343240) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973579) (lf 3293511) (lf 108862657576996) (lf 1140973579)) (node (lf 16040452267) (lf 113260637044800) (lf 16040452267) (lf 16040452267)) (node (lf 63228026183699) (lf 113255335444520) (lf 63228026183699) (lf 63228026183699)) (node (lf 17248952553) (lf 122606552842276) (lf 17248952553) (lf 17248952553))) (node (node (lf 3691175955) (lf 3441009) (lf 9002839868166017318962) (lf 3691175955)) (node (lf 134702591025317) (lf 7600761199080276983824) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510321755) (lf 131948912050220) (lf 6510321755) (lf 6510321755)) (node (lf 13872528070710125199416) (lf 1099000918718709842) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 720662262378037388) (lf 107212853215260) (lf 7748542346939895201862) (lf 720662262378037388)) (node (lf 33539064504349) (lf 981870486713860124) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925283) (lf 8264979114614571089974) (lf 1925283) (lf 1925283)) (node (lf 1007735) (lf 129751499767816) (lf 1007735) (lf 1007735)))) (node (node (node (lf 9740205138888510980100) (lf 3162407) (lf 9932603412) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 963877534318641198) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 138546786959400) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68726792429613) (lf 1008926169741606996) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10035172900632860393480) (lf 3457359) (lf 765703200144965670) (lf 10035172900632860393480)) (node (lf 32439284424723) (lf 927851487487967304) (lf 32439284424723) (lf 32439284424723)) (node (lf 1531287651155091538) (lf 1117012562409111592) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16846315699) (lf 122607492366386) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237129) (lf 3539321) (lf 1044936275599523896) (lf 1237129)) (node (lf 135802102669491) (lf 837748699420786704) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241820701) (lf 1080987063388209196) (lf 6241820701) (lf 6241820701)) (node (lf 16712016057) (lf 6567707497755597504520) (lf 16712016057) (lf 16712016057))) (node (node (lf 1319063) (lf 13086588968) (lf 1319063) (lf 1319063)) (node (lf 95509714816837451367415836) (lf 1116978477548273692) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16443547813) (lf 1116994970222854202) (lf 16443547813) (lf 16443547813)) (node (lf 2023615) (lf 90169349013516) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1138823) (lf 1157563659344281824) (lf 97865930522636) (lf 1138823)) (node (lf 10805813393) (lf 131952334995496) (lf 10805813393) (lf 10805813393)) (node (lf 1728707) (lf 9297996768450533867548) (lf 1728707) (lf 1728707)) (node (lf 66527500755017) (lf 1117002666804314176) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476787339) (lf 3195187) (lf 8117315080136474017828) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 900827140072210486) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 963870381587218472) (lf 16040714439) (lf 16040714439)) (node (lf 16175194343) (lf 12818907144) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570256915) (lf 3539291) (lf 129753513033766) (lf 5570256915)) (node (lf 31339638579237) (lf 123158389325908) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761481) (lf 98961684070444) (lf 1761481) (lf 1761481)) (node (lf 139104664461493) (lf 122609640030268) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537361555) (lf 89619861700624) (lf 16375513148) (lf 10537361555)) (node (lf 66524816023593) (lf 79170474868752) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827023) (lf 9297996781644673400884) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 747672308961034248) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9463472261) (lf 3326217) (lf 129751768203276) (lf 9463472261)) (node (lf 55528357437477) (lf 13086752812) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023044231) (lf 7896134290838605381660) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117024664621465828) (lf 1135039055815114816) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3020005381) (lf 3350935) (lf 828752495416639524) (lf 3020005381)) (node (lf 33538124849165) (lf 981891933633462330) (lf 33538124849165) (lf 33538124849165)) (node (lf 131955221397648) (lf 119852807749672) (lf 131955221397648) (lf 131955221397648)) (node (lf 132507192107241) (lf 1004396185324437524) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182981059645083369476) (lf 3309923) (lf 115460130095146) (lf 10182981059645083369476)) (node (lf 64325524299813) (lf 1117015865977405536) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003542139035) (lf 102260219002924) (lf 138003542139035) (lf 138003542139035)) (node (lf 16577880247) (lf 15570821224) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127537679366701088780) (lf 1116999919636250640) (lf 129755928952906) (lf 85837127537679366701088780)) (node (lf 138001260109979) (lf 8265123208911926280208) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 1116991671688134708) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224653533) (lf 8117396129536604045320) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13355835527) (lf 3473693) (lf 9002749779680795328532) (lf 13355835527)) (node (lf 30239724199943) (lf 136352529055788) (lf 30239724199943) (lf 30239724199943)) (node (lf 1908937) (lf 98959536521256) (lf 1908937) (lf 1908937)) (node (lf 16846250155) (lf 9150593976835685220424) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 3490121) (lf 127554355527716) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 119857706909760) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020455122562727954) (lf 117653516222504) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 1044940127917113380) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237127) (lf 3539313) (lf 108863597101106) (lf 1237127)) (node (lf 1098979476296319140) (lf 79167790317584) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725718605909) (lf 109956800512044) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712130793) (lf 1099008066416705644) (lf 16712130793) (lf 16712130793))) (node (node (lf 990878240020267148) (lf 927848736091652124) (lf 8560280153176907939914) (lf 990878240020267148)) (node (lf 68723570860061) (lf 1134992876326158364) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 1116992771199598646) (lf 1876069) (lf 1876069)) (node (lf 115457138689183988937637950) (lf 8560280116893024223240) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 9740205152083120300036) (lf 3375401) (lf 1098959680723976212) (lf 9740205152083120300036)) (node (lf 31338833174537) (lf 1116999921649516590) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634058124478159274122) (lf 963865983540641832) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091627) (lf 1135030259721961556) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1224996691971768328) (lf 3195219) (lf 801731997163995174) (lf 1224996691971768328)) (node (lf 92487031319405306755432466) (lf 1008916274136809507) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1761367) (lf 1135030259721961512) (lf 1761367) (lf 1761367)) (node (lf 68727597867093) (lf 14966734898) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1319061) (lf 3391869) (lf 111063023042616) (lf 1319061)) (node (lf 135801968418967) (lf 1008885487811002384) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103322218715) (lf 1135039055815114796) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615723) (lf 8117233999950018412552) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269911) (lf 98960543219752) (lf 1269911) (lf 1269911)) (node (lf 516151) (lf 7379508363183486566428) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 8265042167208377647162) (lf 7047274567) (lf 7047274567)) (node (lf 2105473) (lf 8707601870102859120652) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 548869) (lf 8658034801) (lf 7305658327697637818380) (lf 548869)) (node (lf 1564823) (lf 107214866432040) (lf 1564823) (lf 1564823)) (node (lf 11806208975238779568160) (lf 9297969746852769595420) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257863) (lf 9150566947541339553850) (lf 15638257863) (lf 15638257863))) (node (node (lf 13490069641) (lf 3162411) (lf 127553281785876) (lf 13490069641)) (node (lf 57727112224777) (lf 837768497676632116) (lf 57727112224777) (lf 57727112224777)) (node (lf 182526178721866) (lf 98961684070440) (lf 182526178721866) (lf 182526178721866)) (node (lf 138554573168874) (lf 8855446079352376918102) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1187983) (lf 3424597) (lf 8560118003799113007142) (lf 1187983)) (node (lf 102816485367955) (lf 1135017070347386952) (lf 102816485367955) (lf 102816485367955)) (node (lf 14430134471) (lf 819750793317302316) (lf 14430134471) (lf 14430134471)) (node (lf 68727329169461) (lf 12819300408) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1319049) (lf 3383707) (lf 134152767569976) (lf 1319049)) (node (lf 9076653868811560468630) (lf 7379508356586416799760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160135155868) (lf 6863008549512073887796) (lf 123160135155868) (lf 123160135155868)) (node (lf 8255135803) (lf 6272631650169745866760) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1335435) (lf 3227907) (lf 8707691942095406694412) (lf 1335435)) (node (lf 303139) (lf 138551552344104) (lf 303139) (lf 303139)) (node (lf 56630687899719) (lf 1080949679992602652) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129453998121) (lf 131948912214080) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7453250302387237781643) (lf 3424565) (lf 765702100633337892) (lf 7453250302387237781643)) (node (lf 837765199679471754) (lf 1008906383028650038) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16174932169) (lf 900822184887795752) (lf 16174932169) (lf 16174932169)) (node (lf 16040911055) (lf 1062954524547579912) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 3375457) (lf 8707908129171172032550) (lf 14161191059)) (node (lf 64325524299827) (lf 1008923977362178134) (lf 64325524299827) (lf 64325524299827)) (node (lf 136354475983048) (lf 1116991671687872556) (lf 136354475983048) (lf 136354475983048)) (node (lf 1135041812513980596) (lf 13288333382) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14698111123) (lf 89619861864464) (lf 1098999263142838332) (lf 14698111123)) (node (lf 16711622837) (lf 900799095949033488) (lf 16711622837) (lf 16711622837)) (node (lf 12987084341976450695200) (lf 1116991671687970868) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68726792364093) (lf 8707610875103090622472) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11074183301) (lf 3408145) (lf 8560235083095773691916) (lf 11074183301)) (node (lf 88255274414894044026257412) (lf 10939433004) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466157489704943750) (lf 1116978477548601372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 9298086864632337252424) (lf 1925227) (lf 1925227))) (node (node (lf 702640716170477700) (lf 3506497) (lf 8707691955289546227748) (lf 702640716170477700)) (node (lf 1433647) (lf 1116999922454822970) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 927851479636181032) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974511) (lf 14966489108) (lf 1974511) (lf 1974511))) (node (node (lf 99516339626131) (lf 3309929) (lf 8707755008982864412714) (lf 99516339626131)) (node (lf 101716973740197) (lf 702640709391581200) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029675210) (lf 1135009369000722476) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2039929) (lf 15839518828) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 107212853051420) (lf 134154512400466) (lf 86322065875085)) (node (lf 1126004372998013082) (lf 810733698323644444) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876131) (lf 9150566944242804670516) (lf 1876131) (lf 1876131)) (node (lf 1153060609606910172) (lf 1044909887320457224) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1122313) (lf 3522847) (lf 801722101559345172) (lf 1122313)) (node (lf 100617059360903) (lf 837765199141748782) (lf 100617059360903) (lf 100617059360903)) (node (lf 6107553867) (lf 113254932512808) (lf 6107553867) (lf 6107553867)) (node (lf 8389501035) (lf 1008919572671791182) (lf 8389501035) (lf 8389501035))) (node (node (lf 13892706443) (lf 3375437) (lf 8560280132286187012132) (lf 13892706443)) (node (lf 16107552912) (lf 123158389325888) (lf 16107552912) (lf 16107552912)) (node (lf 1089988771729391762) (lf 138546787287080) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577896691) (lf 1004423674323501094) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 3252619) (lf 129754318340146) (lf 12282159239)) (node (lf 31339772796967) (lf 79170474672144) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321749) (lf 113255335444524) (lf 6510321749) (lf 6510321749)) (node (lf 141303956283577) (lf 6789032397843495747592) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 778273) (lf 1008913529384468508) (lf 778273) (lf 778273)) (node (lf 68723839311917) (lf 900805692213264412) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315693605) (lf 9150593966940080570422) (lf 7315693605) (lf 7315693605)) (node (lf 2105535) (lf 6567707499954620760076) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 286739) (lf 8657969217) (lf 765688906493804556) (lf 286739)) (node (lf 2214830097) (lf 113262784528424) (lf 2214830097) (lf 2214830097)) (node (lf 11806492703664705568800) (lf 9150404801462079504412) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 9298276008120105762874) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033271307) (lf 3326251) (lf 8560280123490093989908) (lf 5033271307)) (node (lf 10920940896786378424328) (lf 900827139937992756) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1695823) (lf 1080962874132037672) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 9298276025712291807322) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715085) (lf 3473751) (lf 1044926379994873894) (lf 10805715085)) (node (lf 6863008549520194945170) (lf 1008919577168183374) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430036119) (lf 95663149137964) (lf 14430036119) (lf 14430036119)) (node (lf 112434676543674628493180980) (lf 1004418177973239864) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1269787) (lf 3506559) (lf 9003056044246666379320) (lf 1269787)) (node (lf 66524279136309) (lf 819734301314039824) (lf 66524279136309) (lf 66524279136309)) (node (lf 794719) (lf 8264961099116549947444) (lf 794719) (lf 794719)) (node (lf 16980598971) (lf 90169080578056) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1089541) (lf 3326211) (lf 1044912086343712780) (lf 1089541)) (node (lf 1351843) (lf 107214463729708) (lf 1351843) (lf 1351843)) (node (lf 98531217785703672605851654) (lf 900805693018800156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 1008926169741606976) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1946263563) (lf 3277113) (lf 8560054952304818077732) (lf 1946263563)) (node (lf 8633913991695749628042) (lf 1135014320695902262) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16174932113) (lf 1080966172666970152) (lf 16174932113) (lf 16174932113)) (node (lf 1974385) (lf 122604942229516) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 3490145) (lf 8707691958588081111082) (lf 14161240211)) (node (lf 33538930286629) (lf 1008926169741606947) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825608357357961242) (lf 900819985864507436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147447) (lf 14966931530) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043618171440365453450) (lf 927848735286345744) (lf 120959567364166) (lf 8043618171440365453450)) (node (lf 33539064487963) (lf 9298059812248247402512) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101304993) (lf 8855337974269622157364) (lf 15101304993) (lf 15101304993)) (node (lf 114852565098911132447113276) (lf 8707628889501600137224) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764803079) (lf 3522833) (lf 9003056020057410568204) (lf 4764803079)) (node (lf 125355399856260) (lf 119857706909740) (lf 125355399856260) (lf 125355399856260)) (node (lf 180324806475784) (lf 9298140883638609985564) (lf 180324806475784) (lf 180324806475784)) (node (lf 16040960235) (lf 1117002666804412488) (lf 16040960235) (lf 16040960235))) (node (node (lf 85771370446980) (lf 3211591) (lf 1044925280483246116) (lf 85771370446980)) (node (lf 11142328850567594819598) (lf 109962102112320) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033483997203) (lf 1080973869248479272) (lf 50033483997203) (lf 50033483997203)) (node (lf 17248952557) (lf 1004400584444756004) (lf 17248952557) (lf 17248952557))) (node (node (lf 99516339626117) (lf 3285391) (lf 9003056036550084984874) (lf 99516339626117)) (node (lf 134702322573477) (lf 6862891436130552741904) (lf 134702322573477) (lf 134702322573477)) (node (lf 9224371956382669815962) (lf 117653516058668) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872528070710259515448) (lf 1062972121162809418) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121506840682645) (lf 837759151358033948) (lf 129757942218856) (lf 121506840682645)) (node (lf 35738222026781) (lf 900805692213231644) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 9150666023434607001652) (lf 1892515) (lf 1892515)) (node (lf 1056887) (lf 115457848393736) (lf 1056887) (lf 1056887)))) (node (node (node (lf 40134925950981) (lf 3260709) (lf 101165002326036) (lf 40134925950981)) (node (lf 1035927981531652258) (lf 900827139535339566) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291233317385788735498) (lf 123151745122344) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930605) (lf 8265123242996786741326) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7600842263877932630150) (lf 3359055) (lf 9003056033251550101540) (lf 7600842263877932630150)) (node (lf 32439284441139) (lf 136352529055808) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995624981) (lf 1117010363385823272) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 14966669354) (lf 16577880275) (lf 16577880275))) (node (node (lf 12416376981) (lf 3449251) (lf 9003056040948131495986) (lf 12416376981)) (node (lf 93696104730989123407757334) (lf 783705503087034384) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321693) (lf 138546787287084) (lf 6510321693) (lf 6510321693)) (node (lf 17249018089) (lf 8559919828922833928200) (lf 17249018089) (lf 17249018089))) (node (node (lf 778255) (lf 1135014318951071772) (lf 778255) (lf 778255)) (node (lf 68723570810909) (lf 981870486713892892) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638241445) (lf 981886979388473402) (lf 15638241445) (lf 15638241445)) (node (lf 2056383) (lf 6272631652368769122316) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1204357) (lf 17249050849) (lf 8560054939110678544396) (lf 1204357)) (node (lf 6509830161) (lf 119859854393384) (lf 6509830161) (lf 6509830161)) (node (lf 680003) (lf 8264979100320919928860) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 981894675969933376) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3506479) (lf 6789149506826970382372) (lf 10403029131)) (node (lf 58827831877675) (lf 1135014320561684532) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 100059853537320) (lf 13893198023) (lf 13893198023)) (node (lf 7449927759) (lf 1564767) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 3440987) (lf 115459861659686) (lf 1204243)) (node (lf 8929061901273685835922) (lf 1135020368882270286) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711950551) (lf 98960341893164) (lf 16711950551) (lf 16711950551)) (node (lf 139104933028069) (lf 1564732) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3959644171) (lf 878287698908119056) (lf 14764703804) (lf 3959644171)) (node (lf 35737953542185) (lf 8264979093723850162192) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843423) (lf 837768492375031860) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 9002749773083725561864) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 115458116829196) (lf 1409392645)) (node (lf 1351717) (lf 102259078152236) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 8855337961075482624028) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803301) (lf 1117015860944044096) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1946296333) (lf 3178813) (lf 97867541135396) (lf 1946296333)) (node (lf 33538124898317) (lf 927848738104918074) (lf 33538124898317) (lf 33538124898317)) (node (lf 16175079569) (lf 113254932676648) (lf 16175079569) (lf 16175079569)) (node (lf 1657395039200723052) (lf 1004423672578670604) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 46732801187861) (lf 3195235) (lf 1062942977796046890) (lf 46732801187861)) (node (lf 64325255864357) (lf 1135026965952036954) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733439131) (lf 1135007169977434156) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130775) (lf 14765514844) (lf 16712130775) (lf 16712130775))) (node (node (lf 51129237020685) (lf 1008895936393117712) (lf 115462277578826) (lf 51129237020685)) (node (lf 94905178124557991190806554) (lf 1008885487811330064) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 942181) (lf 981883680853753908) (lf 942181) (lf 942181)) (node (lf 139105067180253) (lf 9002812823478508863496) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 11208302727) (lf 3326229) (lf 738671706776043540) (lf 11208302727)) (node (lf 30239724216359) (lf 131952334995500) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638012103) (lf 9298239962830412316700) (lf 15638012103) (lf 15638012103)) (node (lf 16040943819) (lf 8265123239698251857992) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154255887) (lf 3342663) (lf 111061680865316) (lf 3154255887)) (node (lf 11745419407) (lf 113262784528448) (lf 11745419407) (lf 11745419407)) (node (lf 102158438020456222141603906) (lf 963883575726948392) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974505) (lf 12819136548) (lf 1974505) (lf 1974505))) (node (node (lf 5838659603) (lf 3457393) (lf 11945869362) (lf 5838659603)) (node (lf 134702591025301) (lf 8264843985735028801552) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725987057755) (lf 136347495432236) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775554793) (lf 1062972122370768988) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8117288054694580748428) (lf 900809546141335580) (lf 8560280150977884684358) (lf 8117288054694580748428)) (node (lf 68723570860085) (lf 1008892084880736284) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990851) (lf 900819985864589366) (lf 1990851) (lf 1990851)) (node (lf 1007727) (lf 134149546344456) (lf 1007727) (lf 1007727)))) (node (node (node (lf 79791760605864921497911300) (lf 3211559) (lf 909808493555843092) (lf 79791760605864921497911300)) (node (lf 31338833174565) (lf 981891932828155950) (lf 31338833174565) (lf 31338833174565)) (node (lf 981897982089117834) (lf 837765192095219752) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315693613) (lf 1135026961187029076) (lf 7315693613) (lf 7315693613))) (node (node (lf 1224988445433233416) (lf 3490127) (lf 7305676356389798494246) (lf 1224988445433233416)) (node (lf 63225878470707) (lf 109964249694280) (lf 63225878470707) (lf 63225878470707)) (node (lf 1531274456545771540) (lf 1135026961187029032) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16309182643) (lf 11945893938) (lf 16309182643) (lf 16309182643))) (node (node (lf 1515671) (lf 3187075) (lf 1062950674377441336) (lf 1515671)) (node (lf 101717107859607) (lf 79169132527632) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718556701) (lf 1117015860944044076) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445854497302812360888) (lf 666607515668217864) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319055) (lf 107214061027368) (lf 1319055) (lf 1319055)) (node (lf 1564735) (lf 1134992876326191132) (lf 1564735) (lf 1564735)) (node (lf 1099008067021611172) (lf 1135009369000771642) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 1958111) (lf 7305649320498383061004) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 828739301277106188) (lf 1204359)) (node (lf 15100813469) (lf 131954482479144) (lf 15100813469) (lf 15100813469)) (node (lf 1630279) (lf 900805692213428252) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 1135017065582231616) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624270987) (lf 3227955) (lf 8560036937906308562980) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 927848737836482614) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893165199) (lf 1008906378532012072) (lf 13893165199) (lf 13893165199)) (node (lf 16175194319) (lf 9127583752) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570453523) (lf 3178845) (lf 134151559610406) (lf 5570453523)) (node (lf 31339638579221) (lf 131954482479188) (lf 31339638579221) (lf 31339638579221)) (node (lf 2040023) (lf 963869282075574316) (lf 2040023) (lf 2040023)) (node (lf 1135043461982863588) (lf 122610311200828) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537361547) (lf 878297594512916496) (lf 990900775847247932) (lf 10537361547)) (node (lf 11511308765289750364200) (lf 981863889644290064) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1843297) (lf 900818886352961588) (lf 1843297) (lf 1843297)) (node (lf 70926889558077) (lf 91268592222216) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 10000343173) (lf 3178765) (lf 134149814779916) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 109962102112300) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489772093634) (lf 8265069172313467502620) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1080992019110461640) (lf 1135043453861691456) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3020136461) (lf 3375425) (lf 101166076067876) (lf 3020136461)) (node (lf 59927477723173) (lf 1008908582051905594) (lf 59927477723173) (lf 59927477723173)) (node (lf 131956429406352) (lf 123151745286184) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194349) (lf 1004403881905946644) (lf 16175194349) (lf 16175194349))) (node (node (lf 83418980840616371454885892) (lf 3342691) (lf 120957688315946) (lf 83418980840616371454885892)) (node (lf 64325524299797) (lf 1135030264486920288) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003407855819) (lf 981886979388424236) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577781975) (lf 15570108511) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280084) (lf 1134996725959720976) (lf 134153975529546) (lf 85837127663781805736280084)) (node (lf 138001260044443) (lf 9298140877041540218896) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 1135006070466052148) (lf 1892581) (lf 1892581)) (node (lf 139104664527069) (lf 8560117987306438590472) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208417415) (lf 3490077) (lf 91269397528596) (lf 11208417415)) (node (lf 56628540203047) (lf 138549404860460) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646729) (lf 100059182366760) (lf 1646729) (lf 1646729)) (node (lf 15772246187) (lf 9298167929425630068808) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3539273) (lf 129753378816036) (lf 9731956871)) (node (lf 16174669969) (lf 119859854393408) (lf 16174669969) (lf 16174669969)) (node (lf 102158438020456222074355730) (lf 119852807913512) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679219) (lf 1099000915631702052) (lf 7852679219) (lf 7852679219))) (node (node (lf 1499287) (lf 3178869) (lf 111062620389426) (lf 1499287)) (node (lf 1098979476296319124) (lf 810727101253877776) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133398294557) (lf 1008916274136809516) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905775456441) (lf 5460866824533992112136) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 990879889489035404) (lf 107212853379100) (lf 8707854105766852788298) (lf 990879889489035404)) (node (lf 35738221977645) (lf 810733698323677212) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315726437) (lf 9150485880549023481910) (lf 7315726437) (lf 7315726437)) (node (lf 2105595) (lf 8707854069482969071624) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9731907719) (lf 3424553) (lf 108861583835156) (lf 9731907719)) (node (lf 57728185999399) (lf 1135002774548742190) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315628107) (lf 819754091852234792) (lf 7315628107) (lf 7315628107)) (node (lf 139104396091621) (lf 1117024657037197396) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 79724190736521) (lf 3277139) (lf 97867675353126) (lf 79724190736521)) (node (lf 92487031319406406267060242) (lf 1008916274136809539) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 65426781003847) (lf 1117024657037197352) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867061) (lf 1004418177570586674) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12416360585) (lf 3416479) (lf 115461069619256) (lf 12416360585)) (node (lf 7010591510958326464662) (lf 1116971880478507024) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890977949) (lf 1135043453861691436) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389615707) (lf 8559955857719852957704) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269903) (lf 107214463729704) (lf 1269903) (lf 1269903)) (node (lf 516143) (lf 810733700471226396) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 9150485882748046737466) (lf 7047274535) (lf 7047274535)) (node (lf 8658067577) (lf 6272640659568023879692) (lf 8658067577) (lf 8658067577)))))))
set_option maxRecDepth 524288 in
private def p36821 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x258a99ec05b26624a0a99dc6110c121dda99cc67d0cfe176a99bc1ab245d4cd60318613088d4cce11a878f0f120c5a998c0e901ca00b2997c01b0b8a093a996c5cd00464a0a995c4030e72057c1c153298b1e20442d25327879e4c7a992c78d0b021f12273c41d09cd4c8e88b84f120bd4c861f2931f8ad64c4298ec4f123814c6e27891c2a63306ac06e820aa62f20242c9930f098e244c48a898712fe249c48585a503c6140a98ac5eb0c814c4e404856b1eda21861098933037e232c430531184324be2987c19b0f0e131c297530d810e4c2e110818ca6131e3c1e145a98b1e16a2983c59b0b2e149a982c6090c814c0e34e869b0bb53df6201815f06fd1d2e2c788090b4a1d2c7bbc92b12db25bc4b64f6d8b1e084c2b585a49ebf3ddc7b681b903763d7a7b6cf7d036a3db2980c6090c793dde7bb8f69036e3f1297fc2d105514bf62f9824ea5f70b6436282e289cf1bdc2734d459a8a30a460d83cd17e9139e09884e6a5f3163c40885a524e2103297bcaef079e2b1a96ec41b0cbe176a6a2d2dd1aae0f3c6a243c588020f1297ac1f303fa0632979c64b011a16f414e893f111f22f444752f183f608240c652efa5be4bb610d81fd03b14bae09384e8a5d34b8497252e7862e00b415081a9078d4b9602b8272a5c716642cd84e2a5c3184430687fa85f708b417d52df8436063296ec3d907ca37d296dc41d024e139a96cc78f0789498e40a9262a5af107427352d58bfa013c969c62f25a301e44a3c9471077249441d52cf82be0e12966c2310c1209ba965c0d7059d0f1e20083c6a59310043c783c6a58f06840ed52c58cbe029415652c38b06130a960c7ff0dfe1eaa129c22f0bea0d3c12952bf8d521a942ed52bd8456023414f52bba07240f423f9034a57312048e552b78456024c14f52b5a46a04f242ac92510a94ace36a86c50ff5092e022824aa56301141294857917a215a957c5c90b961e6a956c5c10b861e6a418c61310614aae3f787eb04d60b72954c69107fe035c16652a790021dfc33685610f5a4a9635b897d12fe254a951c8050815169e2c7880d0b4d0946117835904a1495e2f2803524ad4a862f3864b04560234925829d253f221c434529d913621423b8c0d110261fea3afc75f0ee21fea94dc2dd013e03b423c529981260a7244dc97711354a5e338866d1af14a56117835304a3011c12852938bb61c443405291826213aa1b6c3fd06d949a61fc926884e308c403182d904e14a3e1b88830a51b026c23b528b8346067c23b41658b360594016819d04154a2645f8893930e224a943c58f0b4e06f4942c92910b725fc42d40d18f161e242ed40cd819a00540685283846209c2940c09b08f120c61188830a4ff17b43b5863ca4fb07ac07c527b8f1a16043e35279832614c293bc6910d7149d604d847aa4e7204c3fd87890cb6176a938c8c7125f24c4497526f8bde49b6022824ea4d70ff41c892698432103a933c78703360eca932c4010f2e498e34d87faa4c3166420087990ff5497e37b81310625077e37385db0e6a1c920eec1dd03e6077a92ec5e30489496e30080510861496603b897990d620de4bc8836a4af089c19e82bf048d49560278078a4a7044406552518f1e1fea927c287048549363d084f30e1d492e11380390582091a924c03d021a032a4a6c9671299491e19e92458f461c3a921c74302d60e0a920c113011148fe00e8015011148f60bc816d041548ee278811b027d48e62f48341048d48de09f923590de214e4a78852a4671d5c3b187faa46322a44c38968a45f1e342a5522d8bde0932915c099018d48a63ae876f0ff5489e20d865f014a11e22dcc5b90c59489604c82d10555486e0918121041521d690d88748f97167435584a28f931f243ef87caa40308d41a89200a447436c23f90d6a443057c1d0818ca43f21ec46ac92511a9238623f91c8919b25dc47048219042233290ec8cd243725dc4a048eb92b223aa443c977110d486615c90ca9287058410548ff8c96192489d482b905623fa412c8251285228641588a0919f20944675217845e0d4c12552158bde093a43bc97910ed484e2f785f3239d484636b863ea41f08bc125520d824a0542127c22f049d482e4bb8874913f227c444c967111148261178252a40f03f4425c92d0d172564425416582ca05a401646878d161704343520582ce058c0164def82ba056c0164ddd8f1a068c2a548338cf202e4245483180c609ca206c3f908191ca6348880d0b22035c10b85a7124e24b441988311226212c4ab853101f2120c35b47238e52170c3914ca39bba0e641c58397194537766f78ddd071a330a6f7c38f0736325a69fcdef07be0f2c69f8d410aa634f26f7d2051bde0f4c6a885531aa537be6f885531bdd48166a6920387a637b2900c1250dda0c4a8ffc1f503fa076a8fed181090245f28fdc19f034611ea8fcd17d090646128fbc5e10e921c228f9c1a1033e47ca8fac1f703fe076a8f8d18b067a430a121c227048547be85d91ef23ea434c18e915aa17747c4199831b065e42ea8fac321066e42d28f7d1f123dd47ce092802d0bae0c528f8d1f1064e0cf485951f1a1920c8c8aa51efa17a45441959178a3db1f9c3f291eb80b6017c10551e9808605427f2d1e923d600c401a8fe4a3d747a47b980391ebd47a6019803700763d828f3c2190815) (ReplayFast.packedGroup 6 0x1e642a753b788424ed639893b382b214129d8c1910ae2084c494885b016e07029d7c15f07054eb62e18312a757010c06453a9881a4e2c07c53a7a6da1ada9cbc66d100215e40c9877f08ce1eb49cb853090b3244c42c53a5835a15329abd35701f14e8e0cd8530a6ab015c9414d91a6aa4d2a4bfc81b0b2e12dc25884ab171636c46da8071042a036407d88450d16224c47788c5080e10341c882770fa236444bf8493092a100c6c1846708421a846e38dc30f1a1d0c3fd53a1900a10329cfc5f304994e760d1854ca7371a3c24953998c2611129cbc8dd13014e5606c868f01f60a1c35c539383d64e4615983b48d7706b43cc854c8d6b1aec3e886b4a71f08449c6c80f08194e2e42688c69b7b159c6de538984324e1e408840d270b231c49785a8a70720442065381808248229bfc15f07514df62f68640a6f7255c35c5379832207029bbc09b019d4dd60e0928526954dce3c6854ca6e31a3c210849490bb083c2be8dc7016e064c0e0885d0d164dbc6d8807101f94dbe252935101f14db6464895ca6d715d46de5369a6ba16a29b3c17504154d969878088a6c7064c3bf84c70a5d4d8605b80fca6bf12dc2568dcf1b6a189c34786b8a6bb24bc4ad535b8d320b3a972c60925c94d660e080fd26af1a2c42e53558f5a4d4e4b08928a6a303646da534f925e4d2a99ec88f10cd4c6602385ef24114c5e0d18dc6a40f085c05c920726954c3e029805504154bfe4168864a4fb49f40e052f3a40e4d22974c1f1127d4b9e07c86b725ab213c4ae49678efe259a967c0d901f54b2e020920ea573200c2b8934aa54704c437b8314a543004c00f8150a5371eac2f287aca53308d49735273883649ca949c22b25e54a1e2f892928e53155439452798e5a4c5a935c403259d498e22592d4a4bb08c4974524d84264a1a923c41b253548e6118933c8b4b20242d252258bca49328f9c5e9248d479e11a91f2931f166498c498d8b224c3a4c5c483257126263c59262930f08c497f497f87fe4b2a4bec3f9254525de16092a092df193494c49678b2249e24acc03b247124c6113925c924b2044935491b8466489217cc22d05f108fe113823e881f0fe420742cd87fe0b3214dc22b05350a7e115829e853b08ac14e446f882a11ba215c413085510c6209843086df0ff41b7426584520992131c22904c509861148260859f0ffc167436b87fa0daa122c227048909061138240848f089c12342ff845a0bfa17ec22d05f9232e1fc91e688170fe4205440987f21022203c3f9080d136e20b84da885b104c216442f882610ba219c4130865135e20b84d689bf105c26f44d9882e1362298c5910a61124e2ca849290c7232c43148c99196232244cc8cb113122164658884909f232c42741f1926207c242fc93110bd23de49888f691bb24c448d484d9262213245ec93111b9004645e801090e722f4439483d917a20f2452c8bd114920b6492882c924324944904843924a210a480c9251201255e4ac895691eb256447a48db92b2236a440c9591101241e4b78906914f25bc453490d92de243246cc96f11b125864bf897c922b25fc48a490592fe2412474c97f11d122ce4bf88b2912325fc448493b930e24ea417c987105d244e4c389129213261c48448ef930e23ba458c987116122a64c388a8929f253c4b048b9929e22e2457c94f115d238e4b388e2926b25dc49a481f92ee207a47dc97711f51f764c687dc930b26243ee493f931e1f7249ec98b0fb924ee4c287dc8b7b24ec2de4939927216f249bc9370b7924d649a85bc90cf24fc2de4865927a16f20f8c86503e1218e43381f0905f218c0f84011905e0042416c82d002120a64148010904f209c00848239046004240fc81f00214d3624b847c876f0fec1db43b387f60eca1dac3fb076914be2c8852e8a07164c28145058b26141224ac5950929137620b84dca697163c2d245a18b1e16822d1c58f0b454d061199340a66f166499b532984324ca2984c401261148be2cc922ea5cb08c497252dd84664b7296cc40125b14bae20e92eaa51f184c94752b1845e4ac2125c22f04954d2610b85a6a4d3204493452b78c9a4ada955c0e925554a2e20d928aa51b106c94652918dee4a4293ac41b24e9492e2f3924aa4cf0fec933522d845e48b2940c41b2501496e209925a9bbb16046ee5217808e485a16ec40505b90936117824c8947167425142a784660a9a155c23305550aa611982a88a8f16642a3447d883611f223bc41b08ed11d620d84748703100c1c0438588060e121c3c403070d138e20e84e2879310041e443c388020f0a1e0c401078109ce118827284df08c41374275846209d2156c23305590c3e11a830e862708d418944eb883a13aa272c41d09c909b6118826c888b106422245138b36144a1bfc40306fd0e0e2018382862f08d418b4311846a0c4218ac23506290abe11982ae888f106422344438832110a21fc419087d110620c844088f3106c23c447b883611ea274c41d09d1153e2cc854e8a9716642a545498b3215222a6c5990a9947ee20d91faa66b106499a5347874a4caa9a2c5f324d94b8e20e92e2a58b08cc96242518bea094292fc23524bd490e2019242a687046417d929d027d09c6309827090ff25bc43f491192622442455c96f11554c8e0d081d4a23f4c8c88f534185a60274155533f90aa)) (q (ReplayFast.packedGroup 6 0x2641534431889617f40278430a8e700ec09e9235048951c6303844489b71b9408f84daa8df0bec4518855027951b6200840306220c3c2e1946b802e4822a30d461075151a608982e0a8cf1b5c17154658dd64baaa31c84b287151863f387f503061ddaa2fc04128bb17d4904545b88061014a2cc05704d9515e1f1897ca8ab0fec3c0893aa8a7514c6cf83d11b29514e1eb83e31bd54ea610a93a8a8a3107456b8adb15be2b648edc4c708ce156c8ed53e58dea4f92a27c7810f5951362d584baa89700ec11f5449816e083c0e05447903e214409e53eb81b64faa487c0d9121e242447a8927092a1f44a1c544580f2510e4bc8244a88306b43cc854aa7c7200c9f140dd81ba037c016543f833e0674041807f00594e2e9c5840ea87b06443c083b2a877085c4ae5439842e16a2a1bc73102b20dba94bd205005a0c0c1c14e938d1e1ada6bace93252e35d2749d2970cf23a4aa1ac62319f150cea198d730ab22fdaa19c5570ae22fbaa18d2c50466153c05081a7055a174c016542f82d6144aa16c72d0e9d50ae0ce81d4a8534aec4c591b8825704bc095820a989f15b42b78555189d509e25184b8a84b076c963819f05594a660969298a847118432154218ada15bc2b38c48a83f10040d0820aa83b06841e353cd82b24f329b7c34d26dd506e18c93f323dd22ce45988c0a8331954155538384324e0aa0bc787274550560d092d8a8270e2c5c953518dda1c9293ec583043e4b1a476c20f100202dc476464592764d42321c6430b7e191242fc20f109a217c93e5411816e083c95cd2b9281f212c07c540d807a031aa05c213257150263bf87aca803058c1bf53f991ea24b29fac37f0e7a0c529f9c125061d4f8e9a593530f5536464018d90a7c3107420d8548a7a706840ec53cd8e620db29e5c0b525cd23ce9e688f2a6bf218c47c534f809a17fc97f52f9905a223296ac7ef0f8d374630784449b9f216c0e04dcb834615fc0ed4dc78b8217443924dc38bea09326dad20f049a00546d8c5c10555369e2f687249b37212c9ef4d838436076a693c915125132462068c058382217c463495d81b203e2476c66d27d120ce0b08512844b20cc11284b71b960b7c6d382191a4e20cc11284b71b963244602895d07ce37441e68d9b03424b241488815102212bc6da8d830d32036c47680c305560b3433e88971b864d3a4aec833044a12dc9c48dca91db20cc10e8225096e372c40888ed26964be4493889311de2572648c56f07ca4be25c5c5ef0c812576419821d044a12bc6da80db27da4e94a008dc7052216040d18dd107a24f846cd42259066373c5c584b31b62369c407822525aa23bc4a8935f1921089641981111b9e369c4078b8b095a36d434782251a4e19c435b895d11924e341f283e7079a4fd460252d583ca373c4198b8b27964fca5c5cdcb171608646d34dbd8d6e256c49785a09717373c6e5880d10664f8c602821d022223b49a5892d12ae349c33886b70d6a1a3c6da84a9281525fe0ce819f005923b62a8855512fd217633886b690672e2c42e8dbd25aa1b6436884ab1b6a502406c88331a4e02e407c884511de369c9fc8dd10f8e4f4c3c787d11b360f349e8483381b2349c05c883301f2213c47652d597164b54a04c2151b4d4b566e78dbd1716502406c8db5094a36c46938c91017219c496a540b9b62189c64854099b7a373c5c58c91281212946d8862700e203ec42488d908a550266de94078a4212f2a02c6eb25b54b5631380710d6a4b5407e5403898e4702a00d2c703b6366c0c781a31b8e4fb49e093ff922a23c29a8c9510d6d36f642e8b8b1b96085c6de86d90da2349c05c8dc31b4e3244408934b240e24b4038868b1b6203e42539350a4f706849644dc38ada15546e8927b1b8d36f66e584bf09860b9407686ab1a4e373c6de8671171602e44068217269224ac494892d121a23a43458957091603e435b846503da1f64251841f086a14146e1472983361e1c39453fd8fc21fa43e353fb84364b1a9fcc80507ce4f42419c5510afe160c6e38dd108ce20ca9fbc78f0f8d4fd66cd8dd10b064b1a9f9c5191b854fc64778492a7df1cec3fd53ed88ce4fae34c8492a7cb1bc43fd53a58d320b329b7c04724114dae412886aa62f47ec2514f698f2e0f1a4bfd31703b521765c58c05041e02dc9f2885d096212ac6d88db501b203e434588c51b4e324469380cd274201c41f28dd112fe3da49658ff2a6c31e342be87c690bb30149b58dcf27d637449f28b8b180a02dc1078c911a4e0334338885d1b364d846d884a526de36d4422868f01b223bc9d25361841e189c03886b525aa4d8242ec3d910ba40b29f5cdcf0cda1e745c58c05016e349c066868707e240c29f4c0d70d224b9a9f3c191079e07029d0c3e927414f965c58c05041e372c9f1c56f1b4e4be41f28d26a763083c95c83dd27614f863cc83c6a7bf035c07c53dd8fe20b729edc80326954eee1f493baa7b3195415449438b36250a9ebc40d0f5a4f564b088c0a7a7124c23284671b8e1e349ce53d1842a02e49d448db91b624b29e7c149028600b29e6c90d0a094f2e25984ad1b624dc46da5369a6d21ada9d2c78f092611942338dc70afa4e929e4c1eb27514f1e42585a8a78b224c42253c3840a06329e0c78708ce14c29dfc38903194ef606d8494a77708442b892f8a773) (q (ReplayFast.packedGroup 6 0x5fc3b58ea29d2f14cc9754d819016102c6c3874e9a13009406542979dc209dc13c8f0703163a7214ac297052a0966114825904b64bfa51bc21119210fde08880cc87e7047c37284dc836706cc78b43698be21c9a0d9c1b31d610be604582ae8537046409c41b39dae0a640d982991df20c8c770840108061014a3a8d811dd506ce761803b1df20c8c74b836107e60fdc7a185e7057e3a64434887110de21b4443889b10aa25341b488b902323b841d6864b03660be414d825723e50fde08c803b1dc208a42008403080a541477582b1075a549451b8d2b1a123cac12e809325f24ada1f9cec3080207e4100879d07e63d0ca8287bf1dd63cdc0ec82b1075a06e45f143f380760c8c74b85e7057e3a64434886f10da221c44d88b9129a06cc1b4d4751dd506ce08c8ee107ee0eb4325829b053e0bf41f983f505f219ec16582c901221b84371880f03660da4974552780160bf2a92c5f10ca61a228f9c319080247cc09c552388ba190274ccee1080a0914123827b1d320b82a90c8712a3f215409c551d87a2345aa8dc76d0e49361e46489749b030eb46c08d8704ae3202a8cc2fd114a219aa8bc89b116d3026604825717955456405874f12ea232420755139016103aa88cd0904ae3182a48c3e91a8d3a9e2e085d10e3d0a6614c8ea71dad51b61ee8deca897207c4284f538d961a12753d46d1d4e0c64a2594ed1ea6524477082291d623cc47618f1728ea105c36e92451dd6257c32589350bfe49bc79e550f8802100c376834f062154361a3946ca9fb482c13154ed8802100c1a693f2a89753f47584f5385323a9c2f08f3d1dae49bc7584ea785320bb476b9481069e3d2214cd49105da3b8411b82990bba53b42f485e71d623cc4a408f491e860c641a583510dda54147838f171d863bac13b803b1ea60ac4a25887110aa04f42778ea71e6d529e00e80caa90f172c2e18640a56b005c01280c8a3e70fa46524f53822e3d4a753c7bf0ed21c7a74cd4751dc209e4202810b05c63a8c74c86cb056a3a9a14cc29923e652441768ee11e7a3ac47988ec30076529ca43950f256a091413c950ca56b13c408d92b4aa1f03c417694a700763b84a408f4906963c1c13b824510e220eca68950d82163a72a68c04d00e5529e18c83412901521ea538f43290e3c5aa53c4050d960b9aa43c03b29223cc42008403057e091c438886f10aa253c9228f490dda0c5c00b8025294e046c09c524589e21b749224299a3e63b842008403240253849f985d106320d2479e8eb11e0e3c5ca6882771dd60ac4120887110da20ec4a694871d3a00d414c8f1705623d2420282e70d5e1b2ca868f4285333b8402680f100e5097e12f8299126954363d1950b8c9619eaa84c5c30ba21a22a68c401080a5342a83c10d0111539608880c8a3e70bb4200840323e60c649f9948106823b0a8f9d4911e62105c7588ee10bfe09ec17682290802100c20291f3061e4fcc1889481022e009476186db0ba200ec27882af12623bac43488fb126a1374325864d0a523d0ca558f2aa3e73ac4770827b23e60904a3a94e4a3e73ac48f994871d39529e0d880c8a90f1014a4351f39d6247cca538f42aa0b1004202865529a147ce770827b0bfe019c435882510de253c75891f30c561abc0889504a3e7081c0fc91f31e920d441a5818ca3e7524479887490dba3c1c1a48f1723e63b0aa82c40505d147ce27891f2aa0722ac42455018582090aa7fc44b24a953f69a28f42a9f717f4316497992f2512a966c6eb25ad3c961d68eea9dc33b849668f249ea7046c200840329220c5c3768f52a98f074c06454c1811a023c77594c71e553c9677094c11e4953e646a8864a9ef193499e92b6a9e717d41ac9208a983100c20294c129e553d62e48688a9e7100c202826d29e3004c12754ef8802100c20294ad855252b415354ed9e7a178c76b4f259e4a3b82a75c6d105c553a62e48680a9cf17e413754e59dd60ac478b54e38be21c7c2e88680a9c3100420194df824a0c5aa6ec6af0c59536e1c88de2a9b317c43df871ea9ab013ca6a54d78e920892a22c03b05065112a6ac28728891c862e88720a8c3100ca3054d3a6d618aa792c401080610147928ef929a6007c18b85cb04dd534e201840504d9520620084031e92520477c4f259e4a3cf2a68c099055d52de2d584c29e4b3c94a2d8e9c9e4b3c941438ed69e4b52bc7928ed70896013c01a94b712620c8c78b54cf8896533602794b6a997013ca64c83500f1531e2008405298b197c05282aea98752dc12154c18b7e09baa5fd36b0c5952f63258934a977172423c54b99056234aa5bc97900f152d64bc8242a967233c41154b1905a21c2a57c403080a184c0318274a59b100c20292cca95b172400e8274a957194c93a54a9803a0322a53c4050da2044417354a58bda4842a51c6d7097152860a58586a93f125c913442b8bfa10aaa4ec53324e9526e02c8444a9330f3c1f48e02a92f14cc2c254958b561632a49c3dd1a7152462008403291f04c437b8316a91b194c340548b929a19eaa44c5f5049d521e08582e0a8eb10042029474a90b0aa415394838b82005412753d9880210149ec546f8dbe0464a3783950e1b04f499f870ca9031bb4188547f8be64ac2a3ec3cf1b3951ee1d6864b257947a60e991e8a8f31efc391547797f62fe41e88c06a8eb) (ReplayFast.packedGroup 6 0x17d4a8d53ad866a0912948c5f527593c467888ecf06763bd2788c329064a3b52778c03d00ae042c9794ee586760cd4782462b9dca18ac317c33b1e3518ae772803b0bc64e043158ea108965352315cee50076178c0c58f0b050a091431587471de118ae43588250bc656bc2cb859d0c5e18ac22486af2b493bc62cb859b08be149a772cef11db64a442cd85991dca3cd427292e3002e007c2e585c31e224822948c2090b361fcc2cc8ee51e6a107494884e525c60e0c00f95569de313c476d8f4d0bea53cc778951b86aa0932a83c5f506aa546aa79c5f51ead52fe46a8870a97b1f0c2c453ad86aa48229c0c59b0b3a56b29b7c37107514bce22f80889ebb52fc1224f59aa42091a7abc041049d3d561aa945e9ea300f4a834f1f86e20c4c00f95309e230e841394f0f850e0912786c1831d8d3c060e985869de304cc9784ee78bea0d3c9c04ecba41620d2764c09905553af675e831d065e3bd275ecf0506463bca75cc83d11ad3ade7778ead9d1e3ad2754c5f10e493a3e2cb859d0da23a3a093cd732b4638cc6b98127268a3b2a093c6632b1e049a747c111097d38ce0938d731bd3074cac04d739dde3ad267bc21725e514ae11585df2979049e3f687e52b0a1f1c6b99585024e011ca79852b1eba57047ac452b8a561e843d28f208a573d5c3d18f1e824f35cc02395851dde3d043f287f329e6485c3bb81271d6e3d5c7ac8f110e9235fc295926d0b82246c77882b91e3d14ae78882090fe60e147738de906ce3c04092834d275a4dba093c7e50fe6011ca7992170eee3d042cb8ea919ee049c719852b1eaa3a542a98e828a5714ac7a08e8f2b2e3d42747c74909da3a0a719cf0f2b2e14ac7864cf7a42e011ca7985991d1e38cc0938f5519ee3c542768e7699ef16641ce8cf69d53165c0fd82030b323ae475681db0e923a54747855918b135ce76495851d9656fc76687a10fda1f943e08eef1d5201147648ecb1dde3aa40fd820303b23b046b982b91d7a570e088922a9ae7165c2cc8d7317ed56fe7778ea92b470114a4455859dde56349a28ea8a9d7011c1274eefa9d655ac7638f411e8e53acae181270bbe56142cb85990b3a3bbcad78f350456023415d864b082e56fc41f894b030216142c38ea10f3a06c4018867b2b460302384c7a10e11570e2428f3aab831e9c79155bf8c96221c49a95330dca1b741d58efd2b323d326b9cd790ab235caadec11f05f956c60d88586ab43186c49a54eba9d63d1c2418f2eab3f17fc026828104c5493e2f1924eab1703c422484baa9d7562ca75958d2b3d53aead0958b29d6563476d4f559eaa1d2478755a78caa0ab2ac6c04725f953ae09385970b325634a758f4cab370cf4ad354eb9e82178c11394eb1e5e3cd4ad78efd082a047c372832b2b3621a444d893505fa0bec323864d07563bbc4c38ee506ce56c2adcc113097553aea758edb0be64dbaa75cf4129d6060cadc55bb843220442079271265156e67a082090fca1fcc1c292010eee3c2c14295b798be31cc1c98c62a9d753acadb82851e160d243f6820306e20f1c9f955b79e5e1664636859d08ce319aa75c2d129d5562eac595a0a6bf4d7c24955b5802a0ab2ad9c0d9042e4f1e9e380faab63060c78555af8b3616742ff85fd2b5b3b9499a8f28ab570b4413655a9824a0c52ad3c32b1de9569608984c0ab4703c435784beab43568479d4863901a218c2d155a189023cbaacfcedb057a3c6aacec18b1e15218e9ae86b681e703cc431559b8bc600e412355998dda04941a88314ab2f16642ce928c927b25b449e559590c624cc2d1559380a21804217523b8dba4cfc91d55919eee1d4aac7c7ed0fca165c2cc87c30b0953d62df94f4ab1b1efc2c2558b815256262cb81fb04061664ab85587858e03c417044eb8ba213aaac2c5990b3a029432f847cab071bb418a55818b2e16642c3557f8b2e16642c2557d8fa24d2aabdc5f5256155be2cd85992add55e609e933fa67e1c3a9d2c0db274955de40693492aeb4d7435c537ba6f623129eac21910221dfc2ab83e328ae1eae9ea87aaa96b52d403e41278b36166409355738dd64b8aab8c1d50b0d049e09384e4aadf1074948556d80824bf2ab5c5990b3a4f263298474992315e405b820f10020fa49e48c90aad31e640d683c6a7af20143bf93d6a733018c9cc45a58b1e15a437e85a51eee1d3a928c81524a14a7694e82fcaacf04ac96b556580a2098aab1c7750c8155861598fae9eeb0bf444f95329ee73dd4195832d1ee53dd67ba83411f11557e3038442a46f0af491b49019202228aa5cd4b909ad55763c68546aab71954342555985a25062aabc5cb04e555563688684a46f0cec0da9237048d554e3298478aaa30b44aa7c2ab2a9b1724941554b8cbe11eaaa4c4c30f3a1abc33d55478b5612e2aa2c62b0d5e130a8a7c977229d550e0c48177041555062c281a30b1954fe2c2858d2a7b068c2a7553b84360752a9cc1b1292954de2fe844b009e10baa9ac33f248a06d44b18855247554ce32582bb257954c61b88272aa5f1e3c3e1552d8bfa112c317552b822a082aa94c877104554961b88312aa0b16ac2c2542f8fd21f849a8c71d0f854ba63a1942ea3e717042df849708863cde00e84788b6f00ec1d68119053e222c44388a110d20bf42db82469d470d449a84e999dc2100c13d82790752)))) (q (q (ReplayFast.packedGroup 6 0x5b168bc906d065a4542b61c3cb07c20f8c60e54b58bce52d2b60c3991bbd5afe37e91ccad7b16ac8e446ad8b821ab2b5dc72f1bc95ae632b8478ad6f025c04a820aad6b004c00a80ee80bb017422156498e5a1084b248504ad67196415556b18142082ab50cdef2d4200b2b57c2ed24cd5ab618092d903fa0e0ab55c01d08855aa60a98386ad4f085cb0f524d8ade02fc92656a58cb20aa2915c0452455581e2b7924c86130c24b0356a387963182b0cc60b2c314fe621085a927f24ef2b50c145031959f61d0967c92fb08441f4897d1b0e5a32b49c59527821e1cb495517aa2e0fd2b4fcea307055a76b4e8bdf079e3452b4ec3e107962f8ab4dc1a905555a663278682ad2f068418083c4ad2b08c411a83809eef3ddc3a85693922a2612b48c6030c795a3e3278684ab3b1a9cace568d8ffe1bf43a7568b803600a4067568987de2f92b43c3550f85293620e8419149a4ba45195631ac6225a2b42c235083a1bdc2ed568394b629742ed4a5594a629542ed56818396033ab3fc3932c1959f618293ae8f9f0e8c3bb452f8f0e066c29747558c4618a463847518eaa1f3c3a8567b834613a2b3cc1a303ad59de077820aaceb084c5a856738e061bfc673550184265402942d2850b4554062d18929017e216ca805671813a0aaab37d2d70a9d59b67318e510e0636cab35d3c127ff4ffc9f6449581b6056424a47078e0e089224ac4210e621252b34c3e917e1599e3148452accb15cc246539d8b024e72b31c8090b51598605b8be6acbf009400f80eeac4b0c04921416b82d60e1aab2c56b0b454f9e0ac850290c321849a55285a50a4f9a75cc04f08623ae403b41c5838a589243dc87b2ac923ce4018569269512564798494acbb15c41f49270acb715d481c565986024b62b2bc1fd070d595617695d8a6f3084c1ec93788a9b15342a381a725ad594e1ef960eaca3156c717564f901a1682b26c3e12c1d592e5f083e91a6d59260f68494ac8f112c86a5443a88601cab22c56d1add52d601a94b4ac8704b41055641a3f24082b1fc601086558f60d681a509d158ee01a924f0896013c92c563982d60e12a7ed4fd10d158de8268f7108964102a45d48b10d955963009564ac6b22a41b74ecb9d96567ab09c21107d225f27c1c7752c253dce3ba8642838b08dc7b98f8306523eda0e1c1c303c207129a8c7eb0fc64d42b19cb8f071e2e12650ccc107263282b18c8a9286d58be02f8272ac5b0154289562b90125642b14c1ad0791488e91190deac4f018c941561b80be586a43ac5ff2b3e21d431656259ee63e5ab11c40b2c43361c3a9561f8e5e1692b0ec0610a1e1112b09c76d0bed52a600994a8a4b7584c69a838b1aad21ee43d88d524b5586e1bb8272ac1f0864b075619893a018c22156178a3210fa46dc8db0b5158560198f8eac270e3c1cc8d2cac23112c8d95271a65249c4465560f90224e144655591ab2216a2b06c72f0ea5582e1a481d4ac133ddc2d4560783420f1249ec93d0ea5535e19994d6ac0b58141f183cb1a8d581669c83d71ab1580e6318c7507a23182b00d0d709063fd2affc099019557f6a25813e9087210c06055fb843a0752680cc710cf23402afcc499250157de66283db194957d602c8442abe71b7c08c82fcabe333141f88bccabdf0eb46304eb782323adaaf6cc75178a573e1f48c62aacf0074155523b89e248eaa9ad5732acd16de19285b6a9ef1054a7b546f867251ba949c2bb2525533e2a994ce8e13179438454d184fa5342922c33f248916963ff85a4a8b71794a9a5445866a511292ed45b24b9491e2029246ab8b180cae75597825a5712a8dc2172b2d54062ac951a9e1f178c78753ad80725402928c03b27593a66200925086af0d5c74c547b857251ea9f6c0db27d94f060cd93c0a6c7157c9b155e78576579aa30c35328c157ae1f2938ea49f00d4927543d87ba50f29d0c2112741372e10f8dca92df08ac4b74959844e2562465c811119557a602092149c6704cc7194ddd8b323772af3c08d2bcb192c14e55e38a6611eaaf0d21b02a1577e2f6876908c64c12aeec6030c0a1feaaedc6ed06961c92aecc72f06d9575e9a593f9092957562e685c50c75574e0308440aba3195c23e55cf8c9e17ac2ed55cd8c16110aae5c05d041557262ff82629e273b8413d82771e25518612892950bde5182ae3d2e123d609caae2c203040257069f28314ab7f1674071820aab7308c420c861301a156b68cb847f232556961e583cf1805567635185daab2f035ca079348ab1f19bc40086b6ab0b03643478494ab03028c29d847aaaef026415655578d1e55daa8dc19327cd533e4c68d270b454f9e10981c0a6af084405a80d926ae4f9a91bc80928593ade36f82fa8983165c2ce811109813a3e2cb859d2b7118ae30b94cf1e8e3adcaab8edb0bc655cc79a862b023600ec7478eb5246e3c6a747d4cf1d1e3d1aa67d3812a36555c76d85e3299e18ac01d9581048621c442a803b2ae63cd408d85970b323c6c19d813f036206e42c38f3aa99f3b1c0c08ea1006a533c9279581857e3c6aaabc617024e18aca8d957327023cd408d94f31d42112c01995571e16495441c8853027a0cc478d5557824e4a440228eb5026607ec1018f1b03aa06d45e8551baaae17d4a798ea10512546c7855557aaae3b6c143959d1d41555e1428edaa9ab) (ReplayFast.packedGroup 6 0x12cc8848fa321f64d467dd91830502440a7e0cc59200e1ab43f884b322125cc47e08ca108ba3e12650cca124d619c4adb4fc1a2123f047c293512d213f063f587e31f4615443e34c598d5a3f04117932f18b20b8a7d3d6f91fc209fc7d356f9851209f489350fb8bde5a427e0d0fb1f81442622e96f8a1f70b541714fc1a00e1ab4b9882e321f63e544fa89f118b13e567e090c72e523e527e0cfc12e5209dc7d34fc19f8209e488450fba00e0444356973101e25584b9197290632117422490faae530a0c13e90a0ae47431c81382b3225d5a1e160972ca00f1ab4b4390069f473e8c3388cc12b7633e287dd0df2eaa5ca415990faad0f1fac3f19686a00f115422e84b308925c8c1c486ad2e2e154480382e2ae6b0aec16190a6a00f0b5416381110632401cb9897351f1e43dc4bb974aae6b424cb9a90dd0502426ab9ac279050e25dc804572f85764312803c111063203c47d186770ce25c44b9890072e6a0b0c7fa572388aa117425986ad2e2e0e2422482e305aa1ab4b9197311f355c8e356855102220c6407897311f46558486f97552e455c46b88972eae5b09e4b96571185760b047c34f9b9f36449c87682791fc13e6e7cd8f9504f63e9a7cdc2871f355bd6b7a9710aebb32fc5eb83e518dd4e3665a8c6507ca2f3a9aed35d27195d6e71b83951bb55d6665f8c9f072633eababc2192ead32869358ca0aeaf084c5e646ad8d5a1fac3f1968f0e3a1f1417197478d56551a73fc6290c4e39fa9b6cd4d2b7635aa9aed36d26b9350e6a18d54a66f42a415b8ff4a53335345f583cf1a7945b615e82b11ffd1fde99b95528d5b12a4b4786ad01c217cc38e85c70b8a170c22a87f90fee1fc408a973125320d8c0b8814d0416037c1c296a1035245b41ae529983064a627d1cc632b7631ba7c8cfa31f2209ec7ee5299ad1e17cc088804909521154b9881150d5a038438e85c50b861fe43f587f7074205dc10580df25320d82b93cffb04f24022883d1071ec20adc7c3525980a24bfa883d0f705665d2a87bcf6304f63dba862cffb05023fb284fd0e705024272803d2592e4e401c02782b321ed3efe88f82792e8d3e966f7930a9f37428414090ec9f170e741ca8d2c86e30d8c1b883609f0b427c7cd8f931f0a09fc7c54f9b9f360a1413b8fa49f373e6c7df509fa18a0a2413e8283213d4316883909705024312883c28704f2441a511ca2314060e4c50557558bc6179c8e7571985625c62b9ec60d25053e6e13d8f9aae475c9c89397232e795d4e8c384f122fd43ce88482b521e55d4608c811b1f655d3e7bc8fd709e23f3ab93c2792e4d5d3686e909b05023e3aba5cfad04f63e62ba4d7491f8e3e3413d8f9cae935d24867828121315d2613c8287221d5d1e88f828121de4c6c82d5745a1b2416427890e0ae871c643205741835a4b62b9fc6030bd618fa657ccaf079e2f62b9ec28724b15cee4198526ae731fac3f187c326a21c54981570d879e5c32650cca119fd5cde65f8bd7079e32b2b9accf926223302b99ccb52c1e3332b98c2d905c5424eb988281050e424ab98d0af04f243e2b97cf65056a3d82b96c2b51ffd5cae159914caac33dc4ab08f94a1f742c4b9390faae533ff48059727809a496216dc2db2d65496601a925904895c9686f91430562466a803c04f009a401ab91c04f009a4482098c6f702615c8601d8f78ae235c44612571f872656eab8ec3cf15815c6e38e85f6ae1f5c3c60f8d4907b237aab8cc0930b6d5c5e3f587e30f8d5c561499010a6f7203c9bd938eae27249c44993a4ae2337c41ec8d52ae1f5c3c1f283cf1a755c3e5f383cd18255c360c88a36ae1706340b08526ae072034b815031a06244dc15990d0add3202cb74840eae131fe43fb970782561392b11c72d2c45350e6a18bf3079a3062b82c019004e033ab81c67126d15c0631186b8adff203c20756bb8e5a5aeab7ec72f06d54d7640786b68d6b593c9ae86b4a70b4e1493456fb901a4da2b7ad6f5182e0f345f846b3901e1acab7cc7e30fe25bde38c87769a870f941e78d42adeb0f941e78d40ad374c24b4d92d8a2db45b418b4e0f91d224a262cc7eb0fc61f0c9a88715257d306e62c83d107d2306a62ccc59079e383ab04c8092c1248dab79c3130bae37ba053c1fd040a029c6f756f18cae126423a56ef83d20ecab75c2172dd54aee37e856927c5262e95d9429131612148de56eda6a64b02b75c0b70ade4dd2b74cd870ea15b9e5d283ef17095b9695192e884cb014413256e38cda513ab70c4350a255b7e38a8360adbb0f541eb8c2aad9b202cb6656938ab65a4a5a7c3d107d22d3aa2bc6ff0ffe08541cc9457285b361ca1656dba0da454419490bcac6708642d44131826213a2a09c57d0f812e0e5c1963317452e0ea09839907262e0aa09d41304495b6602e8512adaf052c96f56d582960d8ab1fc0512c7d575e40195d6971b085cb154b4b971a0f8c1f48b4a971b2d6c1f08b8cada710e403256d1811a192c97f55bd8dbe56f2b67c14703a94a160c89284ad9b1ffc71c564387aa37aab05c1a12c160f128b6c7f90fee04a4b21508fa11e439c194916c91b7236c228440b9016102ab65c3d118255b263f587e32a0e1f0ab63c6ed0625588e405962281bf037c03246598cb20aba71ec5590ad639226f9c60b087d1ab62df86ac984f38f461383dd1be5)) (q (ReplayFast.packedGroup 6 0x100c6044c79a88e54347834c77880a31dca348e9c98ef3b84200840518f231dc14094671e7931e6770840505c61b5c79e828118f2316ca87c3cd1e2d53b6770827d04fe3a74af48f3c9e4b3c9478b54479dc21004201948f0532543ca768f3129823d247618417023613c401b8339288e3a74ab68f4330263c5aa23c229009a511ac09c4010806523ca8794ed1e623d24a2d8ec29e57100496294751e56120c758563582be100c3fd963524d560460af84030e8658e43fd9635870e0e841de9596892b1a6424a5591901218a41ca82572c1a56444b481e32c69603e04d9248a4b308a492c580d8bd61b2c341580b89e21b7426e58098bc60a1c927936b2a5953f6a7e8242b00f589c07697c2a7c715c410993e2b00b068c10f857f03b1242e48a890a8d53101435487faa6eb084c9ba58038c0e10fa0d3c1ab034d60062f8868092fb0e4c4be57fd835a4ee427397fcafff06b4bfec79907895fee2f6871eaff348cc32057e7883617c4bf341a7834e00b2bcad7950bb55fde44b87faafeb081428957f383fe153abf8c78d0a9d4ee60d693b88f231e443ca85daafdf19b47a257ed8a0e14ccaf185d109c55fae168962690f70b1c43d57e98ca2194c2a357e78ca6176abf2c6c10ff519362ca85910126193423757e38b921a12bf0d2571e315f7e04d97dd8086032abedc1b101995f660e993aa89af16442c986dd09ad10ae2ca859308554946142925089b316442c9811b09b10656027842c8123221c048829f032a207a17dc6e505f55f5e0188076afa721a4be957d591ae208443997d39282493c33894faafa31e8c2f2867a8c57036c315496f845625babe7c04100ae0222be6c4030e721feaaa5c0a52a955f0e03197c2af9718dc31a85daaf931cdc3bb4d09802e3422be3c019004e032a8f5d1eb04e95f06be08341065641a2be2d1392282112c7d5566181725982b23cf8f2c8e4372be1c61308854a7e94f8246af83416419690b6af7f17242e08640a8934f941884859a7822164a24566dacda1c1c6d586ff1c9d5ef6bde8b23168a1c0c54b57bd8e0e2c8437f8a908e0f1bf438357bb8de61bbc3fd57b98e761fec3798512af6f13b486c5231a4625a32bdac60904e55ece37486e70ff550b610a880b285a103abd8c3e708194f2e10793caaf5f08541e6840ca6b7036c9ad538590224e12bd6c7350e66176abd5c8130e324c9299cc81926721ccc3888776af470854bd157a9874e190abd3c3a524d55e962a895baaf474e2c07d57a1808e483abcfc80d28715e7640987c0af3702a40ea579988b25dcabcbc7d90d715e56013847a80fb48f4a1f85d523f501ee03e800100f55e4e38186fd1b655e466a4839d1ac55dc6bb88cc8af1f10fc6f9978d8c1e1feabc5d5dd0c755e262df9208ac93514cb2457878292050c20293310416067c9e757858b9209ca647c623191d5e0e11882dcaf034b1416e53dda7ba0e1abbfc3d707c637b2bbec21508195c060a581dcac93387c1e58e0092b7201cb80462b8d324fac31582ce92ab1a3c40386230d7225544ad890d2c915dee9c580f8aef3057c0c65521807654841225777842a5ba2b24c8f72c91480e2e5863a9a7b480cbbb8d1d079634f2bbbc3df079a365a901cd4d24063682520c3df07da387a51fca3f148200b2a74c5bf29d15bce11a815b02be5bcabbac1ff03b1547668a951d1a515dce02c8088aee333943118ce2ac435884207576f8cb611d2b77c8c3117e22ac45896ef06d94e9e405938584324e1244bc6370c6a0342315c8f7112d05063158f408277203c9d38408800b0504002813aa96352c411f46b188ce1a3c400866d0ac21dfc358895b11ba23dc29881eb09255db608d811922c12f2e1e88bcaaed75504afd858caed32f3466283dd1949315e1e88c56984715ac2a98c22ae8708840a5943f03a9534601994d0a48b1794922545b806e516a93cc55324f15b3640496cca77b1a649de4f0f806a3c3a9d6c5e7275959f639e967c86131e4c184539d8f1a4e72b1cc7432c71589e3099626abf3195cafc535f8b2a4d7aa8cc22d2a315cfe3ba9522a8a3106ca2846038fd61f8c301973f2e861f0ab16c0592c595d9e355869f05c55d0e38e9742a213191c1564ddfa212377c1ca839d1bad377e6ef83911c39573624e95ccae7f1af4b9f57658582429284ec27f050a4272882d105231209ec86150319fde40c2bb1cd3104ae343ab9acb291666131c58f4fef9fde5cd2b95d0ed2e5641327f7c2c305720afc7f75735ae6a3fcc15a900eae6b0b04b9a5761a19e40bc1599134aebf015cb9e575b8ac615bc73a5731814615040d746ad82261ab2b97c4f1206d45b615e82b122da09ec80b5337a66e0ac415e9010ae5b18946a246ad8d8e1ab27d6cfad1f35326e1c98c9aae535d6c1c8839d1bcd427e0d685869b7b20346de4f919f22427c143827922495be6306826e92df193499e896ead0f0f3cb075109996a33441c98c98a1f70c049844caf995e330280cc6030bde18fa803cd5f262235227e0d31119993eb6b8896872e5e424a650cd492b76357a62cccb52b763332356c6ad18b20b8c3558ca09f470af480c4ca1aa8e5c5a62cc7f1200e31647e097311f46442487d8ca12df23f4c13f8f9e9f333eb413f8f989ec73dbc13f8f62adf30a24b48c27d22353e8e80397310d5a3f04b8b855118b2) (q (ReplayFast.packedGroup 6 0x3ec4225804f2a6e208c46b888d107a2564beb826d05120ddc8a944d580fa120c8af875722ba095426a888d110e21a44118fb100ae044cbe78089216e00fc92590690676455a729d5810415208e46a85fd0826177c24291630906457c018804f2a6e10c4247862b244e11dc894853304560234949916109a620b226ac2550906457c24291630a722564941826f26aa012c00f8fb101821354894865f2b0216ba26ac48322be1d5c8ae807d2a6e235c43988cf0062112c2fe84130462177c242916304560aec046864b249e208c49b90b70db63a5c90884e922c24ba426984d51ca5484636d841b0a6611c48b085db0dba17d48b44e9788ee14cc8b092e909a63902060c48322be123c31592270181256616382d10183579c894407d890a458c241915f22ca01f483480c121fe182436b863f0b8217bcbc190b705822564434888711f63a5c23d95e30a525db4c0591609d2f120c8af801d014a4a0c894883f858e579a29cc65b0a7211ea3abc4972f850306241915f0182126c41f8107097903068b2848522c6120c8af875709320304894954b0a721b5c11f8efd2452190a2d7c3c5298903068b286d7090a458c8b2807d20d200dc2d7915d0eae0234241915f0932095414882dd1d2e0aec0604e9780a2104c114881f106a3a5c7d885ab1ee6130c8a980f129a13a5e08982e881831264bb685330182044ca5b40c1aeda045c11f8efd0182130c2d68841af7613a2060cfb1006e03c425695b10182210441b94d11ee6454a3abc48522c616ac3ab483f8dae45923abd4a322c916be8b2823f1dfa12148b1848322be125caaf801d00c211dc29d820b0b5e528a03ed165242201f231dc09f093611da03ec07d090a16ac8b1407da1fe08fc77e848522c6120c8af807d0a7218ec914932a8c771b0c24c84b880fb12148b1848322be01f43ab87e10da612e424b883f22c23a5c2e585c30c7520fe262973a8eaf01f4241915f090a458c2c296f1047e3bf493987570ff65dbc24b973a8eaf198c3f4860526fa1f0a03ec48522c61614331881300fa1fa43ab87c280fb120c8af848522c63bf411f96f10b0a204c9399161082e552c894864b011a0aec2c381b10452106c3fd865b0f6a5dbc23d9169092e126c01385e50dba4574ab38601098624d4078807d107e3ec401880c0a4e75eec74b5211a2ca08fc77e848522c6120c8af82310c1248448b085331d2e5bc42e197bb0dde1b4c2d6863b24e61612908d16525ca48429d6c5392edd48f629d81c90b0d4846241915f090a458c77e823f247a3ec4304932b24221d1c11f8efd090a458c241915f0cc617742f797830c6e42dc2d58f830ede1d74aa3915309320a0c19b87fb275a14e44378585129e1e74385532b8dae190a972d1650c1208c4241915f083608fc77e86db0dba5e9c8b485db0cae196cbfc523d8c124b9491e85c12b0148f602b803f26aa0224070923ca5cb05fc972932b0c81605e00980152976110ac0ac48f2a6d604e37597f78a6613a2bd3d1652f0717b48b456e58e725e9ab71c56b2b755b761809346a7d3083c05b93e8a71f0f3c9c756b183220f740e0563badca490aab3c8130d865fdaaa6c5c10ba21c9aa94c2872c755446a3b96c32dba3042a87c11709d154362e884e8a2a30bbc8a853ef8b364fbaa76d3e5062d1a062e18680923302fc51b48f588ce1e1c0cd93c128c224640f288f50925538646194c191560daa386c6dd02361c3248dc2d7250503f6168954d123503de07b81e501f952c640388c3118a25b44ab97970ea552060fe83c4920b4d2c27d8905125151a640281930aca28daa33c55508ce51869a58d270a61511e22a84a2a7e72004b714f498b7e172c3934f4384de09b42e495669e7b068c9ce858103b23cc6bef81da9e57078c07c4f25854e0274b584f17873a49a2783c691101a55d4bcf4ef98a6a138a775d75320dd3b5e09892e885f7047c17d4ec38fe25d7c1c24eb18ca611ea74ec5d50b8e1a22695c7e90a25341e1618ff0846f08dcbe091690652422a63cc5c90b8218f263bc5cd0b8a18f2604c5d30b8a1a02516c14b2bf50d5e1199782863b1ce41c1429986060dfa14bc97f03a9098e7f7914321be0acc81e425f8b56262a12ed52904c508fe6048ed7080631e463b823f04be530401c82991d86097477c9481068234ac689425d9dc2100c194829704ba344a14ccc091dae097c01c94c118ee08fc63c8ee10802100c9f98ef9052e0974689832b063a3d24783835718bd097611482f505de095c12e8a2d29610a5e20184051a0a0bbc683425f98f23ac414c94751e4a3be211fc23f1df23c5c74e8c78847f0c6463c8c091dae3b84114840108061014a4782991e6200e420b82971d860d24a7083511e0e3c5c36d85d11e9209dc15485e9047e3bac434886f129e3cac79e825f1a153cf61e883930e153cae2018d2d079e052c5f0429788060c646958c5f18120a5c76b4d2b98123b5c14b84030802523c798841718123b5c77082990072530408d8229080a08fc434881f04ba316a63ccc791dc210042028c772a2131e620184011a5631de78b8c091dae0afc1588f4327b23baa604cc791df23b846048f0706ce100420194ed192a325ca878c5e98131014170811118f23be4a308ec31e2e31dc0fc82011d6207540da8c091d3b0eb477593d91e563d0a604cee10802) (ReplayFast.packedGroup 6 0x1074974802b043653440ee91cd03b25ef40d0831724da0d82a68c5d70b8a1c7c0a597bd2399532e20e9402a993147c59352d1a5a227d2a62d3e12973159c2ad8b30a8531b44a1454a38fd25cea58ccb1929454f860d193e0a947106ca3fc6d104bd51f62b9855b166d4fee20c93c5a3923f4422591aea6eb106c9b3c6d113153ae6972935f0da23ae29afc41b13153ae62e285d308363ae2972c0290036494a969d43b278a4e926c1c5210111232e4658aa115212c66014801b096e032a3e5c0ed0f952a8610d814b03b10c76180831c93072a849748b189197360c9698b2311960fb452448cb8bae0c642e292d30e4e232c58e85232f7a4672465c5d706321714969872716464f8458d841b0aae469c46595ad2349232e40185570efe0c64331947f0f5a43344c183371192232c56c52d38632175c2e285d325a61c943e492e50f1e1f1440a8684a5cb0c642e285d725a61c943e4802b062a086c0ec81db28fe060c8f752d386324f8458d85d700564b4c5508313282a2ae43c382ef0a3e2b642918b1907160f2c58e87312dde232a969c3190bae00ac0119347062a1e3ca0e93fb01fa5b92968c9ff07be282a94ac6f309c54a4e3368862a497086ca0f50dfac02437a90fc3e92a214846a8896c328f947de10d96788a7f1fec29f8840a2bb1ef43db87faa2a7125caa951298b16262a87fc49f2d693bde307874329353ae6342898a9d2f1cbcac84e81832215bc1ec80bf26e939e61e8944e91b718a446d4e538b0e262a620c5550ade159c6204e278ada159c6734091af820242706c64f0ca21fea6c4d6b72ced315eab4858a988b0f945ad4c27988a389c73c965d1d01306638d85f696c3309c5b08c1907d238325b0c3cf18ad1c862e0872092b31bac27448d3aeaa437c2ef90dc91131c4438b85da904f101407280a3041519a637597e68b5f2d8c1c98b608b5b0eb4a93829e8a031efcc0044dd8c1205aa269c6552aed13461ca8d88846f085cb31416b82be58ba060c74302d5024611b90e080fb14cc098407786aa0d3c921400f80fa3ae4048823f1dfa12148b1848322be003c8b085330c7600c609585332e0e5fdc28585d11ca5003e018921122ca01f4224848522c6120c8af84c5082e003c8b484d122ba013c03b90ff0b5a42dc12890692eda134c894822b011a209c008888911ae0302269c65f014a0b44ac085390b5d01de908916509a2457424291630906457c03b91290cbe029491395810a72123c2d782c71d2d01de9089165050208a403e84d122ba00c4224808d00ee532c02784171042207c269843089a3115403e4077809a0a042ff8417006214aca64400f80fa256436e921122ca12148b1848322be16ac03b800f09e241a491e80f3225202949138539091e16bc16382d11d2e43fa079c04f0bfa105c01885df04560234325893710ca233c41684cb086101de02785fd082e00c42ef848322be14a4aa5912904560234325893710ca233c41684d10861003e9089165009e17f436e84170062177c03e84491dee3bec241915f243e14040079537091e489c894822b011a192c295929310ca20d431582c927d620b414088f9023a03cc03b400f8dba105c26285df11ae234c46a8873129e20ac26e800f2eda219483486690cce493c8fb90b7242e454a90fd4b90861484622e807ca3db17bc94a4eb988be3ec2048c0911f62117c03e409181220454175409180fa02444acc45522b9055e968862c8123120c8af807d094e489c894864b011a0aec11586d722ca177c3578031041a112477b84130bfa013c4ac828110ea18b416482cb1282208440f8091086254dc0ab935e92b31b5c8b285df00fa17f4357844912b2250431682890312454a4acc887104203060609536904759845bc45ad8bbe0a1cbea97d32a6e221c06044d5892e574a03ec48322be01f441184d5013e028c11f8efd0b5a47b2411c5ff0bfa43fc3ab915c8b5b00c424291630b56120c8af84d5013e028c00e807d0bbe08fc77e85ad0a4e1d1caa191530512498c8ae8497088116b6242916300fa177c241915f09aa0294894822b0c9600c42d58025003a13f4411915d082610c475c88d7119e0a04447893721fe1b6c4ac97f70b59208e24291630b56120c8af84d5013e028c11f8efd092e143ca9584ba89ab01f42ef823f1dfa12148b1848322be14e426a90ff0bfe208c7d88031009a0a042d5921109fa487c8ae8eb9889610c475c882101e22504a6e84c2a43f14e424b850d2d72551c36c87faa42316ac11f8efd2422112c8ae84972f1e1b64aa352118a4e1d1c9694823890a458c089944d0226120c8af848522c601f426a90ff242244a4325808d057617fc11485390bbe08fc77e848f0932125c8ae841300a2487c8b08823249610cc27e85ab09861abc36c87fb24e645a436e8939129a5f448ab52738eb2149a925c48322be12148b184d521fe01f490891290c960aec2ef88d1129a16acaa49540a43f104c29995e30ba24bac8348037243e235ca878010a43f10cc27e84e29047120c8af849b047e3bf441152118a7208fc77e865f244e527cac0848f093645742d782c71d2e47b64118fb09d2f54dc90f959e9047061c9b345ada5d209b226ac48322be1d5c8ae8255090a458c29c807d047e3bf426a85c925c2560423c85ad0db2123c24d84c301e20454089820b23da))))) (q (q (q (ReplayFast.packedGroup 6 0x254ebfa84a291db156c56c449389220ba431c8af3135623b49ba849312a62b5ca6881ff03ee08144c0896715b1260620d841d2fe1259e31c8af315ce154410b85a31256241c4b3892911d2106420e8adf0b0e07544c081330fd213dc28984c715b5260631c8af3102a1f0c3318a3d017212324b3c5510836107437c87b509f6153c099957092a7124c57389ab042e1244536841b083a28f405c93df25a6211414988ef15664fb49db4493a6ea18e457984ab09262b5a476c0290036032a400d55327d919ae10b80f88c73564475c86390f3a19ac29485848f9f085c3d6d40f269519ae31c8ae70ada1f3c20d841d15be4ee45598ad90cd636441ed8a3c8cd718e4573856d10061f3c10685a1125223a44b096650f5a02a420e841b27722acc33589d503460f5c546814b03a918e62d5866b13aa1e7431c8aeb181219b440046398c7212ac56b48018cd627549a48adf0ac2472a3e7c41b083a1e04a9346b18ae2084c40193631a4e4d2a335c79d0cd61b44604466b8cd61f3c40086b1095e2baa400cae70426200c2bc849114da106c20e8ad72696249c49488ef10b625849f693eb15be4ee455996b1090655223e7c66b15ce084c401857903621e74014801b083610744d580c913164d2c2c589292772216c3e78ab28d6319ac5738213100615e40d8879d0836107433685a712522584aa48ab32772162c8e5466b892229b420d841d0cd60f7455993b90d622b5c2558aeb11da12b44d546b195be15e42488a6d08ce4ffc4b3466b8cd62bac0d880290036106c25b80c904bd19ae2488a6d11da26ac33584ad15ad19ae2488a6d11da26ac34888010af2106c20e859501b64e5c56f93b915664fcc4c0897b11ee5154ab38aef09662b4c9b8851715b51246a8786b10cd62b5c4ea8af309222bac347880112a6264c55985790cda4a949f949938cd61ac4579849115d6107420d93b915be27544a9950f272e2b5a4a9c6b10cd62bcc4ea83f11479124616f84908cd71ac44ea950f15ae254c05d8adf099f119c2b184258b56108e20d91b8817715f447340af9326104420c841b083a4d7c2be8ad915be119c8d591bd236e40d421284230cca19ac26684cf017602bc97f49538d622754a878ad709222b9c1098a3d0ade254c25a8aeb0d1e19c44314953aa1e124416f84b88d63124416f8491147a3f6c5798aeb2a1e2b5c2e285d30d06087420d841d14164cbc4a993b903422b7c63b866f0b9a106c23386b11e9e439414282d120560444b914953947a2bcc57588010d1e2acc1ed958f254e254c56f896127c21544a274fdb8922106c9ce8adf147a543c56b82df15d6282c99791231fb60b44338846721ca452408882b32085448e2e285d30d093f6e20d939d15be044c33884672246439413c8fda98ef4cbc5058aeb147a17142e98af30d0619bc0898f9b1f2a1dd463b4a9b95360752b00c68b125a4d2aaebc2d70415431686282872e4d565655492e9164d513e337944e9367268497489b2aafb20242d055578ad6154c4cb93e113694ece9d98b3d101a2d029d9c80710122cea815c40505ae586c1054cf79f363e443d397489537068418b49cd939a4ba44f048e788361074aae47d98d1e5bea248c4910d4233da248c4911d7118e620d934915be119c2b091b8892312442d58ae6892726ac014801b0836160c2be89d501922b7c05b846720691246a878ad70bae171420c849320562bccabe84910c722bbc56c871f0dfa46d23e7c0b72d6118e6a87859f19ee1f3c31c84ba8f9f33dc249950f15ae55f424887d92aae15444d5821720562bcc401934b12522584495890d083a106c4738adf27722acc2cf84bb0f9e2a6c9d9851b15b51f3e39c87ceaafb555c2a889ab2a1e2b5c10b902b15e6200c9a5892912c2249c20e841b11ce2b7c9dc8ab319ee03642ca95d728aa1cacab38aef2afa2b6c210873115a62a6c31c87cf90321f3cac8c67914791f3e3c087ad0f520f5c37c87cf151955f6ab3851f15dd559e20c841d0e5e1cb454d92e915b540ae20e841b11ce2b7c9dc8ab307f61664aab85511356085ca878ad719ee03642ca8405102a37743c689d50ff606448158aef10123a0451e502baf9a1cdc54d8adb02b25652249d5570aa226ac10b950f15ae036481587d10926554e47789270b4540ae4d5950f15ae555c2a882172056554c9a5502baace26aa473d5570aa226ac10b950f15ae0364233902b0cc6239c2459567817228f2473c8e711d623bc496957d092540aea878ad708ce26ac014801b083628f4065932f0172437c82182bf2055555e67b93758052006c0659374aaa724b4345943aa8a30b0ca1d4cf799ee282a9a4c57f27c133de9a48cf728a22bac5798c090cda3f52a28c9ab00e22b4c2909450aa930f74a275451aa1e12fa67bd50f0836107467b8adf0f1a151c2be84be99ef2bac4d5950f15ae33dc0388ad30a422b9c2928ad915de154c312955699ef14a4575950f15ae036467b8ae708ce4e6c47c884f01f6083c4ea85830a3251429a4c02300364bca67bccf715be085c07d868b125a4d242a98ad899ef106c20e939d0f1a27542a385510afa2b9c05b8cf6aa5719b435b550f8d56543aa93cab30efe4ede9dc8ade921f108448793b6aa1f106420d80ed0945537620e91c109e24212a68c41908361a7c25154c5a98a175c2e2871f0832) (ReplayFast.packedGroup 6 0xb344ad8583130926ce25285151615261620e85190a42260ca018af89307079420e93712382131c58584ab2e6a575431191c892b72454166841d0a32278426385ab23811f760f28419083a1f7248ac915059a256c2d589830a422ccc0f2841b2baa2bec31188e191c246ea4c1cb3303ca1484aea8afb0c46473a4add123122b2c64166c2cd16362cc45288567015e0f3498842cd859a2454057491d842e08dc05c8d9a922b15540f293291266232448a8f17142124560f292792b764c441c983cd14990b361668b1d0ab6245448e84af162259ac91b491d83ca202c58e855b137224742538b0115e607944058419083a149c9748aa907265e8c0388a1a923b26e42eb85c50ba6173458893c1123a2324bd78a54922b2c742488a7900520eac2e982af0ab6175c2e285cd003659ac58884af1372295406580b92e29217626393e68fbb1cb43978982859b21740f282cd163e2cec599927916521ca628e84c2859b23d44de950f27660fec0f282cd0b221e1c3949211163a31dc3ee89850ab6255c48a895b131a2c0428e8b268e531e1c2c8950f27660fec0f285550b4224bc394893f0d2229cc26192790a3a29d2394c72d0e5e40ac39489b2859b0fec0f284190836107458d8b3114ee29744da85670b1e168406b8f070d22085ca8d8927125a218c449893b0d16120c166878301f646ac07991b691eb123c25f485d91da26f44f5885d0d1e1a6453d485da76623d458d8b311666159cb27892d12ae21745284a5d88321074396872f164927ae24888ed137a4ecc4f588f516622ccc10c970314a123d652e855511e929761fd81e524225a4c58e49eb8fae1a3c59d8b330432066ca3349bda7660fec0f28b0916222c4c586858f24f2154c3c390e50b421cbc497893f0d2229c4b8f849091db106420e84a91b221fc4b9d41e583ca2d1456341e594fa2c1420d841d277207942c2936283cb107420d93b9166a2c1459e8a7d16822c842b3964f124e23bc47689eb137a26ac58a846727360794b818a5c935716746c880e30d5a26aa5a2cb05167a29f45a08b210ace593c493891311da4ecc4f589bd26ea163c20c841b083a4a145a2939d166a4f043c38b15127612a4395973aa50b2c1459e8a7d16822c842b3964f125a255c47693b32a5529f64de84b5160a10644f5841d14fa2cd420d94a32a7929f65828b3d137a12bc58a8b210ace02bc994892711de4fb496949eb937a2c145908a7d0b0e2cd44f584af26e22c524f5c9eb160a2cf41098b210ace175c2e285d30b9a2d042d38933119202bcaf5968294fb106c20e93b9158e29f45828b3d13d6084c590856725ee4a1253ec9eb0bae17142e985cd017e5a0a4dec9bd276e2c1459e8b210ace085c2d1892d0d1602e49ef8a7d2a1e50ec58a53b78bae17142e985cd2d054e5e20d841d0a9e55042a3521da43a54b29bac3f907fe124453e4b2b90060f9c994935328112c1658284b7160a12ac58a8b2116564d2459a91db8b564dc2595cb21137a00a400d89eb019202dc2d5965a960b2c8458284a5162a16ac28a8b2b23b62cd44739362a3b7106c20e91daa6c72d045908b45181215cc33691ca960b2c842eb85c5160a57549ba871f168a4d8c59a934913d615dc2d591cd29ba06049fd537581764d8c59a53718836156c23391b8a6c72c8420e855b0a3216aca018b2aa5a70b7c53e52b78c520e545c649538832106c20e87e90fd6254a929c3e52a01364620c841b1b21272624889c89a4f494c4c544938832107439684928eff106c20e893b28aa1dfc69352a786020d6a952c69927f149f61ce965ca46f0b7c53c521f873a02ba908c419083a1cb4397959495e7036406b8af2a29317142e9841b0d125a2c12f44db9206136a872c419083a2a7c9748b0a9367106420e89b2a087202420c841d0e9e48dc249c72f092540ae20c841d14ca4ba453a49cd88321074396872f13992c9659292e915493f6eb8e89e695a71b945694f4f8832106c25c84c31b23038c2514d2796624ee45604c778d1e1a44579cb112a1e29e2577ca931582086c0a5932295d712bc05b89b895cf201420448b3916650f256fc0b5146d2b6e16f808895b3080c3fd4ad78da20baa1c0c739070122761b382fb113a21dc1324ad3823e227e1d682fd113e4ada559c1a107812a3608d952089bf164c2c884de94db487c9084a3d8052006ca6349d586020e041bf87e9290123b6348868f162a543c53e48338b1a262a400c80d2f3e1a3caba42658c02099231cc7e90f85156605c80f689272abc9748b2c815f18e44ea849114da00a42e9801b083610741558a3d015e2b7c9dc8ab3019e0a4c05f9010815f1244536849315ae02bc573863913aa084c2ac8800892702bc573863913aa084c249849114da12bc57586912e0518e631c8af3092623b456b859d01c6106420d84a30d5a26ac559939d15be02bc5738555095e2bac40685a1124e244c3f8841d15b226344198ada93570874014801b282a5bcca0f48ed8c722bcc24888ed12ce2aca476c49114da106c31c8af3273a23b456f49938aaa59aa4b3c0290ba623c6155927a815f124c4b389930c722bcc05d8adf0926124453684b7095a2bac56b846727da23c447489ab13aa158c0578a0b8cc6121a4d5c9930c722bcc05d8adf092229b493e8ab311db23b4b3549938222124a4b3c4b315a5)) (q (ReplayFast.packedGroup 6 0x2c42079c4930176079420c841b083a03cc56293b9166616442ad869127662cec35a973525d22aac1fe872f0b42249c157852d12761a3428e8f4e855f079424980f30d224ecc59d841d083602ec56293b90d6a5cd4599855b0b4224a4474841925d22aac15785d7005646e4244858501521e3ca0a8313015e0e4c8be81892c151ad6079841d0d6a2ca434882af0926106c05d8ac527722ccc2ad91c1236e16142338b1313561ca235ac0f30d222cec9d982af0926107420d80bb158a4ee4599855b03ca1ad42d0892b120e13d235ac72d083a106c9dc8b330dfa1c0c5a18a950f1e5a5c555885d1212249c99480ae8d23107420d80bb01e62b149dc85190d222c4c2498b330ab6129458185ab13051a46079841d083602ec56293b91666476c24942af81e6107420d80bb158a4ee45998419055e2cec3488b1308ce1464b9a8b2923aa10842908b028d2303cc1578b3b083a106c05d8ac5277227a4014801b0d2203244dd80b70a325cd481b4691891e124c079841d083602ec56293b91666156c42c42af81e6107420d80bb158a4ee459989e90926156c0f280290036167c4048f6d0b0e249c47782af14f64fb458988ed019226ec05b9038855f107420d93b9166612449298a5881e702ec20d841d137a154448b92e5127e097c07985872772254c3388a3881e724fc20d92e504be245c4de8551092602ec01485d3083210749ce86910d6a543c35b82af15822af44768a6925862694a8d8f0708be120c8db913b1f9a46ac26680f28d6f245c35a950f13560ba235ac6910ce224fc20d92e504be245c4de855103ca201c05d85d70b8a00a42e985cd097e044c52a8a390b4249ec49982ab1192124493480af03ca0e241cc839d144627fc0af96d68d23106c48b939d127e4b9412f89bd0aa2079434886b71b7a1ad43478625141d1ade20d8b111662119c8de46918836097c0f288070176543c3488dbd0d6e2b0453c895124f626ac4498291255226e2348d50f0836097c0f28c770d221ad431289f6927f245c4de855101761714331955b0b56254c2c3927b158236f4348868f127d254e20c841b083a4ee44c08ac103fe36f4346868f09462ada49fcab72a1e29a248bc49303ca175c2e2871f1812245c37e866d23a524660888a3c922f26f405d841b083a2b2c9dc9504922b2a8418946fb922a15cc37d89ee91971fa43e247ffa39240ec24091ba892729240f280af1016124c591841d083602ec55c93b91636064c4ef81a1119615442c18b1d14221f761ce95ba8327064c2b183e512311c0636887c28c8b12444b34493859a02ec55c879d083a106c9dc85851d710b362d58eb88177124c05d8701092602ec16689170fba07943ff89df26922c6c2b087810c8a4e8c489897b28120f6c524464593be4d2458d85910f020fec2338b092a1e12ac5398b1f0d22191248bc49303ca1ffc05d8b1d0ada1c0458e80af1cf24d4c99447018cf2292234bd1d3237e120c81f44cf8b56473205dc49303ca1bf42eb85c501761c7c8ce83d1015d124e05d8419083a1a5c9748b2d059a27bc0f28b230df6124c59b9279167e16ac267449381762c8c16689ef0df6106420e869725d22cb42c9895b03ca124c1fd934912a62cfc58b88090b42249c499893b11921a6454084911e2e289a37dc55127c251f234bc2cd017627bc5918697167e4d24a3e80bb059a27bc34b8b3f26922cdc0f283fb1646256c55786fb162e124c9e08917121a261237dc5910926543c2558a811686265c403893e8d2f02ec16689ef03ca2c8c2cf8697166e49e4596858529891a5e0f288090b3e163c05d8aaf059a27bc4ad8493164626541fd84110832106c20e953d27c2254c3f48551162e16844958927126625b449d88c90d321a3c3498697150212441c9967f20865cec38086fb089224dc4128f170c59254e05d82cd13de4f840f29349167e20242c7855108361074a9e895b09260feca8789531502168449385271276129c3488b42932f1a643488b1709562d0a49fc93f1222261642e85191659256e20d841d0ef21e1ca9e8b36899f2c8c59b85190a42260c58342cd899e0b3248ac5790aea2c8a267c1b101764522212d5ad23350b3605d81b10b1a17142e986892d164d7a05dc1e5059a02ec4c0818f11ce154421285d70b8a174c2e680af10160f3c51b9311017e2952212c425059a239c2a8841d1bba02ec0f289e7138620244e685a1125624b44b68957099e27a425a89d90c52487c3a944cf939a18943a99277073a2722212c2cd11ce154420e8ddd0176079421289e7132e202410b934b126623240578f171385109605783cf00520b3400d841d1bba032447385510176079421289b924e20e744cd4425816e40a2166c915059a256c2b184cf084a21644c2950f094a00a400d81b10192158c0f2841b0b56097c33189ad136626c453989af163d26ce28c8982935b2c0c53789ad135f201c9f449858052006c0d880c90ac6107458484bd135e02dc2d589b3098e411242cc1e5096612b4aea8af51626188cb5e4425922a256c2b184250599133e4ad8915059a00a400d81b1096e0324255841d015e0f3c42c8519099e26bc58580b7098e40da212c467084921662b1819b161221644d8495b92b6154475c495b859a256c4c249bd8b8a00a42e9801b08361a14693498593be160c75c495b922a) (q (ReplayFast.packedGroup 6 0x1ea4014841915522a8c54f8a6510221aca3d4c0bb015e148c2e2801b083a0e9c3b68775030648247df87a88833008c2e6827305be10642578067038200a4015827904ae29d45388421265e430245dc06701761494011831d0b9a09cc2e28419160618fc42c8279265e591a2e9c5672b7500ae0e091028053008c2e6827305be070401580290ba6006c5068a9d14de095c9978a3f05563e1484b86cb21e5216688d844b22251dfe46284068df707047dd46b384324a9218ec0bb2dca1dfc37d80bb2dca4cb4292802300362b6c18e80bb2dca4cb42918525074a057c985950f09750c7605d96e50a460e949a3815f0efe0704015801b10b2054418e8351230e1acc58e89df2d0e2ae2359c6b3038213b48b895bb1fb5216605d83a5030205f4b72932d268e057c20181c10046006cb6b91e71e16575a3d4c1c1163a2924b298a908eff124499646fb81760e9420c841d25d21bec0e0841d2e6a45fa37dc0bb268e175c015841b083a4ee456283150a462cec9c483d1079e2d0cbd589e88d67070420e917e8d231cc442e44ff878e0c5a0e0c1c109fe02bc34884490176008c00d84190a3e0b3450d8b2707222aa4b72932d2a1e0b7c5888089137210840388fca83834cbc057838901761acc37d81c113ea29241cb8391145e28cc38c873906c65ab40a58a39264e271a0e0c6b3265e02bc1c480bb07ca0f7c1e681c107224b444e187192da90706359932f0efe1acc3c7841d08364ee42cf84ff265e0e2405d87a9150a272cb7281c124f51ea640c87190f8a52841b1477f81762a2454c89d10e325b940a583708d6702bc10c838901761acc3bf8a27072e0e449c38a97155e0f340af831d15951dfe057821907ce4e1a359c0af071202ec4fa8a4914c60e5c1c88569145e28cc988815f063a0f4451c44ff815e1a4422483890176175c2e285d30b9a18fc16684ff13ea29541cb83910df628bc519873902be0c742968a3907a2298a27fc2cd0b8a174c27f877f0d061acc59f477f859a17142e68691089218fc2e9877f0d0a1ace17586fb0b8a173434884490c7e4cbc359477f815e0e2405d8a1b072e0e445498aa90e7214b2359c1130d221064b2382bd057e0444b1b44ff8b8a02bc2e9879d07ce1a0c37d82cd015e20142e285cd0d22112431f83f90176106420e8a1b1676147c3138c770cde2c9c8f086b31eb647644a884ff0efd1bee9c480ae8d6f23dc9f64691859a1a44011801b0c8a02245068b01015e02ec57b8389072e0e445478a9d268e057c18096d7156a4c9c4ec46b58f7e1a22348c6450d22283454e8391015d1a4605d8523015e02ec39c83890b8a17343228a0d16024d1cb72839704324cb45478301156a0b7c31f852d270e0f4458346458a4a02ea296c8132ded13e606c93c689275c44ab044238fd61f12157c4c709f10796381839928590706168932c81e715a4add40bb892614b4157852d0382124c05d81e50bae171420d841d01e61c7c211858527722b2c37e91be81e70704079849303ca175c01585c5083610743228725084646dc8df84f10e0642048f4903523261a4451746458176124c07981c10c8a108c35a88150a5a07942eb85c50ba6173452a8a392afa1e3c49487c311d2282a35ac41b083a46dc8df84f12102246481a91930d23106c16186d1237919160e0841b23721be418c879d0a5a070424980bb03ca106c20e87bf236e46f48c986450d2240d435a957d1256241c27d811b036a00dc1fa951f11751ad618c80bb0836107456093b915de161a348c52d038207942eb85c50ba61734054848911d624b4abe8a548c8b106c16192e5206914b658c80f283830b3424981c1055f1544a5c88e70df5070605d841b083a0abc9dc8ac10a5a107420d93b9017637744e882131302063c3c681e51012168449488e910b6107420d93b913a2008c00d8a3928625a2c05f9011091a0ae40e0452d83ca02ec20e841b055e4ee456088090b4224b4345892912c203cc2498419272e2b2c3f487790dfa1ea4b9d8483094e12d455b943b13490abe24981e50bae17141578645166214b438f85852d7e2cda322c0f3055e543c24980bb0052174c3228ac10d221ad447885868d6b1064257802900361074a658b2725d21ad44f380c915d6596a348c49303ca175c2e2871f0b0a5afc59f464581e60abca6881ff01a6129c20c84af01760794014801b083a20242d0892d0d1614b42c2973b0a4e1fa4974864501520324348866b13491a462eb802b122a0f12322c41b285114b607994d103fe543c01485d30a5a0aac964452d81e612bca8780bb03ca2694534891d14710abe07980bb03ca175c2e282af10121684495896d0a5a2adc58686910b0e1614322878f0d6e1be43929697153e1ca639783930e9d1ade40a878f0e011a460f284930bae1714348871f2d7e2c5a348c0bb156e03cc2eb85c50f1e205434887250f891a460578a4524a627740d08aa08a5b079440485a1125625b407980bb08ce297455e852d154a1a4435b89e30e521e3c40a87c50df21d3c1c980ae8e53079452e8493166e25f405746b781762af42e285d314a21ad459b86890cf2472a35ac1a10bae00ac48a94148d232a9405d8abd03ca161c2c2971f0c8914b6233869103ca20242d0892d0d1626d42968a508d23106420e92e901e612d4293452d817250ea157cb3108ce) (ReplayFast.packedGroup 6 0x4ec371c2c705c50b3652f823504660f040d089c5059a0fa451d42cd82761b8c16687ab84ae27c2371c61b14610b36118822f213208d487e823321ea0f040d083c30ef20b341d58a3b13e2293c4e283910aca0844a34841127ae00e419585e9253e54ca35cc13b045e08c411990312222434489b810b05263f2413c8a048c3708d4118823307860f043f4965689f32acc4f64357845e08c411990f504f2429a0e2c1a3154104ee45d81c515c61eac09d82df2f8e0d5c27c822f04663fba1abc8bb038a08c43d5813b05be26dc10a8a190dae1b4427c835710ca2c3c11780270baa08cc7cd8067259e1a2c23c97c7118a437cb958285080d04ee27c835711761eac43281c5161e08d41188b390d1e286430d813b07121a361c88f7d154d186e0e288bb0ce22ce227cc8bb038a294a1abc1c511761eac4768abf15c60f3452941c58f560714070835709f223b430d8a3b156224541e986ad1515186e30d83cd07ce0f7c56486ad150d186e51a83d10796297c3568a2a89f313e43d581c501c20d5c346811102260b7c30d8a571476203410c938326224d7446289570d72185c24289088c374e2427c87ab038a044c16f8ae90b8e1754342867111cd13e63d581c501c20d5c34682df143a27c450488ed043228141e6867126b907160e28983038a266410b93871411071630d81c50c2e1b5c9c487ab10ca269c56a880115d1071627c861b046a08bc118896f1f0a0e241d3960f1516269c0c1876d0a4a07140388ace8c371eac27c82350462186c4089633126623249348389072e25441c086e28c371eac47684f90b1e21944d38ad51562085c06c83fb12b62ba4406979f0d1e249c496936911de1a2c4ab94510c35256e3d588ed156208d411780270da21b5c51d891507a62a2c38c835d06c21f240bf97d912cd13e63d58865045e08c4119898112f6260c4c289a715aa2bb410b8809046e24b43458a3b09f2256ca1d498592f6260c3d58219102216a449988c924d20e741cb89510449260e3d588ed141228141e689f092f7260411a823112f62824510960f07120e4c7be8a009303171c2e7952292f71eac432822f046225bc7c283892c1e269c56a8aed046e24b4345943b017228ea4b7c02100324bca4b3c22f046208cc484910712b70adc8494951846a08bc1c4835b02962542371c9fb07222a0a370c22f04625d2230dc0fb046a08bc11882330d1e5614749939b272a1ae420986170bbe186c1409093212a25bc37086e31275254e06c97a290c70864431495191da24fe48e8a3b13a60f64558491d923a27141e78a34923b0f341f289ce923303643cb4917842a5bfa48aca3b15e20f6c55848ed846a08cc1e083c303fe1fac1ab48bb8f56219445d88ed2f8e1754013890b88f251fa484c22f046223de86290f71ec123c601080191b0523b645d8865280d23ae1e8977c91771754432802708f20b7c08888ba91cf08bc2e382310b9e3e6c7ca87750c7922ee2ea85c70d0a097a432c0ed0d560d5a42ec90b13190b9e36882e6905f08c4417900304f640ba417c23104660acc87a827b22691eae3d587b18b8e1754aaa47ab85c21eac11782331452044481847ab945229ac1e683e714ce1eac53f47af8f1a1f12166c1ad05991eae11a823326111ea635282dc8f2f202cbd1477f8f621f343d746fb90125832359c01b02165d0a34ac507273119161e283c10cba3b222ebc2d105c517363ac87650ff5171672f8c350aca395a2a4d3990a0b3bdc93544918d423b0a20ec7350c29106e0fb9774883336b4add8d9e882320143d5840887930a0488f43af80361e4c3cb97ca86db180492c431d842608441078ba0859b08d411987990791070607180ed05c104762a785490f1a163205dc0bb07c60f8462440bb9b7e0fa45ff40af99c22f4465c965d19cd00a67e1844b2331006e359802900361abc0e080bb0b8a173429285230c7e286c5808a930c4e0e9c8c1402b82260baa014c0bb0a461acc58e8319038202ec2eb85c508361074015813713ce147c593802903165d4c393939d1662131c8bf402b838200a40c5818120dd00a63228b0100361abc0e085c50b9a286c31f86270972543c996918311763f4a011c44b22f5006e32282cd005600a4011831d0b9a09cc05d801b015e0db4044811d0df50db625782df096e0db42488aa886db0ebc12b836c875f124453c436d892229e40e080bb16224d6c44a88ab286e5322166c0af0176148c2488b3a82b31a2c3bf411d8eda3f5c05d87750b8a006c20e8fcf1fa63e7c13d8f8f24da482497e83531ed63f0c7ea945b1ef100ae16686b3143500a618e80bb0a3e14942918029143e28345018a131422286c01584af05be283c24a89f680570564398859307fa28344c881c10822106c20e899b121e01b40358217141e543ca6889f701a607fc2b385a31256249c494890d115620bc4b085050a0621741b6836f023a18042648a172772153c4c08a070ef2289c1d7819710065154416929b0d2a2192014c0bb0a4a008c18e85cd04e600a420c87a9005622ee05d85c5003610741d3876d0eea060c9048fbe8f532bdc03889b0805702ec291852500562c04359c0af092307049c2402b838201c401589b91362095c4cf84912b761544aab4419953a01c44d0402980ce02ec29185250a3e008c18e85cd04e622ec25782df015e)))) (q (q (ReplayFast.packedGroup 6 0x9ba16dcbd31976018c02d801d0f3a095463582db07ca0b4463e82ab0b92197c13784a32cb2335c34c80db130a0b2467541bf8422063c0d692f519d204cc66e855f037e216c49488c1265233ac2918cef0726102a4c2c1a907420c04b1293af19e243eca0c85ab27f9260e10d81fd03aa04f606180c50dc50006000800902792606a7c842e92ff080cc08497b8f1a1f0a444c89912e918ce3f887e30eed18c62b692928b6b18cc2da863090bb00cc03c460b8c165e3217cd20b2b92207c16382f88d232174348401b803622223c8c01b0f21069e00d81a6852f006c14b496f803625fa44bc01b112d259e00d933892b7006cbd6495180365e1a49fc01b2f9524ee00d8fa4923b006cb9c40a78036029a48ac01b2d4123c600d959c91db006cae248eb803650fa06ec01b01b9231600d929690cb006c9e7486180364afa417c01b2471200600d93028ee3006c3b847b180364a1a0b2c01b02c9077e00d81de81a3006c06847ab80364812371c01b1bdd00b600d802c8bb7006c2ed46e1890644521c0c23504620e8c1c046b982321b7ca8c468da1265d2c7c3461b9dc23b7413f8ed08bb3080456c45d5900a23aa2e7c3e715cd171e39792b68b6f2044b1944f98de63be214cc5e324a1058e0b182988763006c163813b26610b36109886085971baca9a4293856216da0f8c22b29ed031e2ba975a804f0674b674021901659fa00cc23300320a4c400822f0da2245200cc9f11002009c2578293004208bc11880190dae129c0449748804f0b3406385d5004e11e49ce8801059604ec5218a4f1326294c10f8583096e1b44be381f0859713e411a8233059a4c241658ac30526171c2ea8a350d0a19c435c42cb846a08cc16693090526031c01385d5096e12bc55f847915624e7455d855526210a4e27c8111003608d411982cd26120b2c51a83b1075a17542e382930d5e1a1406384f9043a17642e781f10b025e54808914307ff120c89d43b18baa171c14986af0d0a08d44768357a2ce0b9e007901c85970a4c35784f9045e171c2ea86850ce204444b782b1056e3ff2149c4f902220a4c1658a1d09f2031c11a8233059a4c2401385d5096e12bc23c939d140a04ec1e68ae315aa264c56e42cb852613e4063823504660b34984813b004e175451a8a57096e12bc5298a4308f24e744c98a148527031c27c821d059a17543d881f10596160c14942cb846608bc99b8a568527006c11785d90b9e171c2ea82cd018e13e410e87b103e21604bca90df022608c411986d722da3e1451d8a53148e0e242e941f183b647ec4c540c783e2031c4e28293045e171c2ea82332e0a3d4c8184293818e07c4149822f0462044cba489c0852707c4063822f046227041ab974883e308d411982cd261224fa063c1f1018e12dc40040c7859608d411982cd261204ec0138019133a268c06382928597009c00c80f105960b9c06383b113e20a4c09d43b182760b1c17283570dae1b821abc8f103e10b9e16580f1046a08cc166930902760b1c11780270032031c51a80b520623fcc172823504660b3498486cb105e2812167c81726c10a4e149896685970b2c1e783d914750b2e11a8233059a4c2448e8ab085934e0c94482ce83e30d5c0f8823504660b34984891d147507c61ab8a53138a084c11a8233059a4c2451a819105ce186c11a8233059a4c2451a822f216a0ec409d823121320b24165868d146228ec2c7813b07fe08d411888112706231c45f81f1118a24ea346c7ab0275186e1ab8a53138a084c30d82312215186e09d861b046a08c40608a4b147627c413b827b10ca588c52d461b8f5628c227cc4f902750d5e173823504660b34984813b045e009c11880190526273c55f83570c360acc15a868d018e268c818900301ae0b2c3688ac3101a4f2a346c23504660b349848801140a1ae43659705105d186e1ab813b0526009c00c94e5046a08bc11982cd2612273c05f8ff286af08d411982cd261204ec14989cf07ca2ac2173c2e7046a08cc166930902760b1c51d8a5305c20b8c48e88110d1a22fc449895085cf08d411982cd2612186c558891d05ce08cc09d8235059a4c241638a0506ae0b8a30dc61b07b208ccb82895a86af08cc11790a7046243d41ab827b1f5244d408586cb2061186e4bd89e502761b8c11a8233059a4c2409d89d3123a4e0c45f8893274a186a4bdc0270032031c173896713a525be11782331f4642c24b3c23307b2256e05f900e85cf006401380c7046a08cc166930902760b1c117891d05ce40c227cc2c705c10b3616684f9045e08cc74e8915a06223b608897c68c3712bc4ed44f989f20b3411a823307ce0fc448a8ab313a513e6166823504662bc430d83cd07ca13e4564461b91da26fc166813b045e17541198a2512b6095c556861b15920a4c853835704f63ea489a810b301a40c24adca2511da26fc166822f0baa08c4119909921ea0acc15a90032222042cc0697489213231c20348edab0e04ea45dc3cb07164542166c8bb059a04ec1638a3b14be27c451a8a53100a0f449c188bf1126200417088ed26b62422476c893027623b44a8d3a5121312bc52148ed846a08c409d82571462294c2c782cb28aa1cac473c15f070d231639596a88d1b08d4118840927060e243468a18917704ec1638801096e0b82432c13b0462095cb728a309003) (q (ReplayFast.packedGroup 6 0xa0c01a82c91e9a26e42f4824510e221bc41d894f0e161d247a089d324aa3ca20a0c1410266130434c8d72828307ec10493bf00e5049e0938eda80e73c2c786807302661fb2039cea1028201ca260c9b71bd23cea039cf41137a3c2c09382c90b2e16740c189e51db60a1c7878871107601e4ac58072828311740a042038b8618f20a0c6d70981049e0938141263238ca093c127041207ec0c689b71e76165c2cc94a082834bc4093c9d913921f943f987e50ed6049c7a089d9059207ec10183550282075475a8f1b139e3a823f2c9c90fc9273e14081b5178d27264ec93450fdb26dcac48f3a8fcb011494887ed0fca1f0c4db957f1e751dae937876b245a0d544ec89b71e761fb43f2859703f6080c2cc81d5297a17bc3658c790d0920d622e86428fe707ec10181d5136e3cec3f687e50b2e1664a5e476b874e48b2317c5cb0e490b26164876b0c5e3c323b5cedb0ed60c646e18f4c8ed71dac093833f1e351dae18c922c8593279c18c82c91e2a3c1419e833f1da63afc98c812685f3009415642c993ce0b2477982090fe60be40a08255070a48044f189e705923bcc37683190fe6082417c814104aa0e14189801728b90be64e485ed13ce0b244f48ef28593279c17c8327064a0c8c3b582c9139e3afa3b5cecd1dbe27ac71942c9906a1dac1644835936e3cec2cb8599024e3b1c7778f011d550be6176822d13ce0c643f6820313ba04641968f051e220f1479195731eaa3c7474d86e5006627847a081411eaa3a6c02682812b5e26dc79d95731e3a105c3b693072a0e51e422485d11e4201e441a852b05f23ba24f0d5730bea165c3f9876b2412004c4f0845d2e75277617689dc93d73c548f68ede93bb279c7828ec113d6277476a91ed024d27ae4f58ec1136e3cec2cb85991dde3c0475749eb93ce3c1418c876b0bda369c2e5952293cf0c644f3922d13d527b6009928293d7279c0938339066227ac0a08f2293d7279c093833106723c8c4f38127063e0cc418c825507123bd42fa87f304120e14376946b062527a63b48ea293cf27a44f5838904121fcc0a085ed0ed22724b4f89e693d70e244f183890fe6082412a838513ce27a64f48edf06663b520a8c03f02a127a619b832f1e45279e1c492011d7a3b3c18d8ed48acb15942b885571801279676380331d41278e4f18ee51d7e0cbc76049e39da63aec1988ed493c3166c2ce8607088d277e009827293bb566c79183231e05276e304863e93b347b471944eb89d611f24e9c59b0b3a116cc0149d18c46189c5ed49b3936630ea4e7c2511da527361ce94da93971b5c98049c9841207ec3b4930708c606324e3c6db0dba1b7c9718efe8d331da4164c45d260d036e06d8699059127165da8569177d270e08589c1807a529c04449bf8ba2170c34249b7937e26dc79749bf88fe12047568f46936f55ac4db49bd809a013c9c049bb8026529a4dcc6dd0dbe3cd4ab78efc936f16642ce928d1e8e121475a49b589d21bac3c487c48c373c4c30d49b3ad96307a398c73127cd26c636797e4935f1c6c38985da935b1b7c2f287a30c961c3c4af8887113616b24d5c431051248724d3d569062d26960d687992ad20f143e8925f2771268e2b685611b89159660185651b89268605a92b8933f17b4393499d80c2572a4cdc0b710bd26660d687992882139c1e24997816a4ea2477c96f03ad1f46052865f05551c0606c821501724f4423386ef81f21f449f888448b4f52ac23d865b0f8d0bbe10d81d8837f32ec2c18ceb043215440df8ced0b4e24cc46482ef18d64e0c1e68cab03420bac08895fa837f32ec2c18ceb043220442c08ce90aa206fc5b484af19ae4d2c49388ef27da0b7c63e41bf902a1bbc65d858319d608644088551269624cc4648c6b2f5e4e0c65583df0f1e32240df8cef0e321c024cac21b25ea0752377c6ef1975264618a91ee905f12ac25682ea85df264466e82ef1026148c675882f0aa64c94674482f99760bbc2918ceb04322044409814b1912050c0a4821b1322265479d934b12662324934838907163274201815f2dca4d1c99d882f0416507c2119596932b0bbc2918ceb029632240a181490436264465d81c92f4a204c1c4838b193a100c0af96e50e724cec3bb882f0a4a082c2ce87ed0f861b24aa342ef8296322465d8cef07320bbc377c5832f4a33aa177ccef0306052c6448cbb07323374381899123160bbc6ee855b19d10bbe0a58c8919760e6466e870313224b6c27386ef282a4ebc8aa8cab05de32724c8ccbb280a3774674899119d6160c66e85230296060c6778c890ab60e648c0499193221c6464488131976086c0a48143132a0e2c64e840302be5b949a382552b321e3c0d08997105e082c3b48140932f0954970860902812656a028ddd19d233742a995bb1975264665d94051bba33a4677814b19ba32242a983992b752616075802c8abf068c2c08aa088170f9498841bf87120e4c64e81bf13a90b6e10b92ba837f32ec3c781bf17a65a5c16d941c837f06fcb2c82db259106fe63583e5042206fc3c782551dc2080c20590fb261209cc64e82ed25c21ff4409840d19de230c1c9872f2981102e0d481bf2aa10b6ead581bf98d6015c12a82db21f6327498482ed24f62f4c9648cbb04220f940df8389074e33bc39794e108150b6e168801d0f1e0b6c15596970b92) (ReplayFast.packedGroup 6 0x1b6436386d7020e044c16f8111096a12bc4f383a90411279e08a86d90d8e1b5c083811305be044425b84b5095e2c741c489e704021004a778b0d16422c645168b1e93cf279c59185c9055606a44f44b2393ce09bc5908b23077e27a2591c389073e582c58f8b190a1a10fa590d7491f360afc16190c51ec12c7e65a8ccd179e15bcadd49e78552172432e89e7073d2c7625784b502220b7c08981070dae1b1c36c81150413489c58e8b0d080208242e4860b05560efc00e8b1792861102104c401087e08241df850d0bb1186e7c2861b162e52b41df8ae893cf0aa44f385d102c21d1258ecb1916352c5e7c2861b162d2c6e6ef96409633591c54582c1158d2c5e31e826e962b08843c9930a96270f341f38c1c96230f941f883d91bed2c3e032896e961b0aa415385c92d552c265848e1f07b637aa585c8150f852c261f383cd1c012c1e06e876a960b271c3b8836096070f7c1f583ed18552c0637a835c95f713c48d641f983f2081c0c64af781420ab2554c8410a2517ae2f58af8922b17ac3424807900e1d4a475c09b09451e4e0a689148b2f10041cf85970f2504263f48af681ff03fc084803d11d6030c5544af993ea1a0a57bc66115552bd63cc962895e727d43cd47218be21c843414af193924b5a577c1890306075a576d399284d2bae039844495d328241364ae7843a075a4dcc63d13712b8e2a5898a92fb1cbc4be4add83ee28649104adb95560e7a56cc3a3135e1dda56ac05b04e52b3e409898894bf483c126801314bd2b2e1d093ae959318f41394ac7a06640ec2258f6a958b0de41cf4ac3809e17f497f4ac19c46155471247938f26176a39fd3ef0e7e176a521ca431c6d2afe2ab8b2a957b174415642db842e0b6c3ea85a495770114aff49c5938a154c2ab8bb89573311c73d965d1d052ade00d863293571d244d54aa38b922a8a55ad54b13152ace4e48ab182564b5a557c60b08852ab68438f79089641fa555c7410e7a176a554c6e304152a9e15685d1062d2a9632d839e954717443a24a9f8b8255da3b3c75b0ece0e7a54ec4f323952a663a2839e952f1d843b9839e952b3b242e0926c9527375c1c78e1c8a2307dc1028a190319018603085109523125c9454a8fa67e04fa545d1cf2c223f52544c6890f12176a543c819135e2a164ad8776950702fc05c8b52950302d460f4a7f82e205f410540298052464253ecb9507b62e9253dc74513dd29e653887e90a59297e2df827294b7297c52d4a77812e5a0253ac11d0b0d29ce41e807a94e31c64537c8130f8529ae139896f0f56082a534c7e90fbe1dda0c2ca67030a307a533c3e707ca30ea532c1d10396082a531c7e524c2161252eca5d07ce0f946244a5f87ce311252ece2b07e2308252dcb5107e22e9252cd5f107ca0f9c5ee46b58be21ad252bc21b128529568bc834120d9294e3dc89c694a3271c2ed418587e2387a0b9c18502e6273a527c18502e6082a526c175030e082a525c33921a529264e780ca948f026c0654a4592de082a080c10f0202082a23ec79108f9290e1c78dda947f496c6898d170726089251ecb7716e60e4c5bf4a3b8f22151a51cc647126d28de93596e50c0a190251ac54508f928a65148a3520820acc8a34a35856a0b04809447d8cb611f2519c5430bb128c61df82ac945f06eca8843af88020ebc1cf4a2b9a522f7c68b8d2324fa3172514cff721c60aec8554a27a15a3fe415d90e8944b15c42ab8c32941f06a40d2c1a5005914462888dd082f3010c0b68179139e283c06481c70ebd288e051847a94430f349c44a1f83ee4f0a50ec40302be082a50dd5690261236e404821700e2236a50cc145029a0ec250bc22101c2082a50ac4710f2a5fcc2514a1387425b5a508c2a12ad1283e00c89cf008621940644a0d87620b723e8c2d10fa1282e22a86949413017c02d820a90bb013c144844b10b9281e7be8a05ac72139a501c32d1d6d22be45781c704152806842908309da422a3f6c0a104151ba63748d610cda3592374c6710cf239822a5c47908ee196c2a546e78e3e27fc37386e90fd927fe901871e8483179c120499d994631fc1128393190501ce039899c8c1701cc30549b180e626c22e6c0730b9927ee0399448904f01cc41349f780e636224fac0731c1914fe039853e908301cc42049f180e6492a4f7c07322b927ae039922893d301ccaa149e780e63c924f2c07329d900c603980308d5301cc35449e380e658d24f0c0732e0d277603997b893b301ccae049d380e65e2a4a8c07312a1273e03996b6939301ccbdd49c780e65eca4dec0732f1d26e603991ea936f01cc9b2498980e65f32457c0732bc11fee03995c68fe701ccaee47ed80e64aca3f2c0731d311dc603993e48ed701cca0f412b80e604aa3afc073261d1a6603989888c7b01cc970462b80e649722cec0730ebd166e03987708b3301cc919459780e64992260c07324350e7e03987fa841701cc10542c9998e31ec6668ca71326332a104c073133a110a0fdc6d72f51050612b862a80e701cc22f8e8f00e5049e2e585c30c7d01ce75081fb089205040398127050600d416485970b36149c3a38f4d0bd20914437894f115e0e7c1b281270bd201cc1c492f1059226dc79d82090b2e16642c285870f3a5b5c0a1870b0db60c4c4e341fb8b32165c4db8f3b0b0a1e740a08073024e))) (q (ReplayFast.packedGroup 6 0x3ee2741d1711cf339e47e3827d221d39e6144827f1f39360e6c190bd213209fc8674d839b060a1413b910e9cc313c48ca4e3d90161022515ca2b044937161c48b3b85be02f425784b50da212dc08981110dae37142c5c0292c4e5d24595858b1675036e6a48d0d1a5e357c06d8d5a9c674a249ad4e0d817a0b7c7068c5a9c4712dc6374e0d84aa4d6c2578c669a6b3e2c6ab83911a69283e2008a0e9bf7522c1234def9a924e246af4ded92ce1cd42964de98d361a744d786329baf51042738af48c7b3b8431e4dd19a464e1468b4dc59a92583c6af4dbd8182589c9744db5a70a34b46a48d5718c63a5c6854db1820e1daa516cd1118de34cc6b48a2d1ae1366e2b396449b2337b41ec8c209b133f0c140910a9b0f334c6668571179d360e880827b22e9283e5078a4c9ae743347e28287234534f67fc82b72159349e15e82b120292fee5818bfb07ce301a678c3d917f533be1de812d062d2fe61e683e517f133b680f90bd056644aa367c67f0cfa1b3c365895b150a1ecc4d84ce9a26640b415990cc99af17c438f4ccb8f3259ba0d5c1ab03521e6a3d5c4030f5600b4105812d070d331e27492e89957006403f808303020a5a54dca9b06c1328e2b88c2e99333ef48c48287218531f6a69893098f70c045654c798ade159c5e84c77997e33ec6568bd7188f202cb864c45938e1c7a05ec6d101792ae655c8e289857440c85f827b2305307613f82852135036e12b80da98131a84baf4c018802082a268cca309a12f4e00c801b0f852f26bb68138978f00d4a214a2597b62f241c98bcc8b8b17145128e3d18752efe89590bd056a45da5dcc22f26162c54bd04bb5830a068458449ed849a483c2df89ec96d316fc2e5871e962744bc158917696232c445898c1107b630aa5a2c04f009a44321b6c41306d92d0e32e839e967f49a46c386fa96330af48134291857e0b0480f40bd822202f208accb52712333205ec2910dae02f408a873910321b1c4c48263055209342fa83a50eed0b2665a938519990aa61d18a69069e4d1a148c0bd022a206416f86c71312197415483bb268d04560888115052209342df920f002609cc16f8db50b86005c18984af096a00542e08479008e17d416486d7022602f425b851f25ae262cbb58b3d261234f458d974f223e2cfc1409212945b119c0a04115817a0e9c08a426f96762caa08ac2910dae044c05e8819096e12d425782df020e1b1c08a8b1904de0944a4487192ed600544c58479047e196c2e6426f94d25f243bb8b310fea1ccc39a826f145a063497a835f025213fa516c22f02e229fc516806501461e4a593cdfb1c2628847254b1b996a33345108ca69633489c53c8a2d2ed6262a516cb2713150b2614886d7022602f440c84b5095e0b7c08386c7022a0b24594851f16610b261648a2c93bb321465a838b1931186e050802c852312dc25a84af13ba0a4416f81130dae124c30d8fad04de09b42e4801d08f2437c1438b179fde5caa586c28905065cac7fd82bb215d186e65a8ccd161a4e2415882b705723ff2148c9dd017a206425b84b5095e0a4416f81130dae1b1c08a8b0d0c361d8458b839f29de2c8258bc65d16420aac00e826c961b32d46668cc718f65c4c2db49dd84c602f440c84b5095e0b7c08981070dae1b1c08a8b1905932c342008209077e26f42e68a972f9108260398b16817b12dc25a84af02220b7c08981070dae1b1c36c8115041202f44ee824d241e36d42df85c10bea004c00a804708864a0c23c8b29143a5de44f187e906ea0f0c1648b3c93bb045408381132442485c20184c1133a287205ec2090db21b5c0898111096e12d425789dd16360ea41a38355017a2c7457a858b165225ec59b86791612466a2c5d1f3302e093a05ec4af096a12dc08882df02261b5c36386d9022a08244ee8b1b242e0ea41a38355017a262c59e82c92ad24c24991858a85935c3c58495fb034650ac3e18201059221043f4973b2f862d0659f8b41209a3dc4140900a96830adc8a14b3f85860ae45998f6505023ffa59ed19b167740a459cc48323252cde7008e5f1442387a05ec4af096a12dc08881130dae1b6410489dd1636485c1d4835506322ca4598850713161a5cbb5879d0f861e342c381b1017a2cd659a9143056e40f259ac2c30cef0ae480840bda32a40a48cd80bd0cee120c91d907696670b0c15c9016966310fc22085bf29e12cae8888fc9050246a258dc11302222cac126920f0b7e17040098015088611e45948b1a9657044c0888b2b165b408459682c3056e44ba596d177057644aa595cddf16522cac98581612ba52cae0238b27049e47cc4c54b29958e5f1415d8a8a964f09440a58b258b0e25ec2c64b23849a483c2e08b1f802a11e258ec475290611da4eec209022a1b64083811305be044425b84b5095e489ca4284011b6a27741aa8353264627a41df81ad0f8644a2516cac715160b0c01449dda90a1004b85804714fe093c0508db08413045436c86c7020e12d42578209080628744ee97c312fe28b44f149dd896a12dc08386c70db204541048a1d0a4e150e0af84030e864ba44ee839f025e150a516c7e913792676201967d0a4e1d0cb1c839f2f86150a104c2091339150e0fe85130a8613a24cec11104c513464ce8225073a13424f3d72313ce0aecbb249e79fe20ad48064209822a) (q (ReplayFast.packedGroup 6 0x1bd4677463d8cfe19f400c85da84bb095431e422984520972386c4f10e19218e347886295bf0f9456f4875850221d2462d6951189247600c891c996f15cc6294c9ba84223cc6214c95a48609a4b424b0786760cf48394af381de082a4e6c84d1105243e4e68dd9072a38a2480cb63192e32ec4878cb687e72bcc58383e307d2300a17dc3f312020bea62dd6cd100638fa60bc01910ca54ea243c4871c1e4d2a605c4ef238d2f2e00e9282960f368c1f78c2495e7314c71c83e11b992aa671583ef18412a4e37b963d254529c6549838b2d8129b66728c9b197128b6096820a81bb006406e4a2b979e334c1f48cb4941f20643bb499398520e5460548f9932623e24d2cca5192a0e4c658499d933a26946d183d51be12696ad283e11b31267661295a5182d264ebb483e9079e32ca47ccbdd17962f32479c5750af239f244cc7c912f6161a35bc6b71f8922561e78e009127225c5854889a39a4c74500473f97fa367c1f48db28d9f29b4bb446b7a3464334c04919e825704ac42046b39a92358c1cc8d18896f358c6a483931a5d12d61f18c74895f1cfc1cf44959a5234dc68b4421ac0a5472185c8150f1e2c2c3e3834b213e4b6216fcd672d123562157c8150f8d053e0a78d528553011c1a6920e820b357c9c28d4881e70e6c68f8d5681b7028c23b40bd94124a0a043cd9b1ad5020e0d18af280ff02f416f80db00fe318c0798221010e31d440a8083178a0f3c1f08c6118ba1e3c180965906160e847be81ad0b9219f4b128e0d26aa31b458587c718d6225491086f90aa2241c09982af18d1020e00c8083020a31740d096a281e702f403f8e2300fe02f406d8c63010e31d462f801901e62f141e783e118c23174200878f084231cc1c9881124d2231c49782a888430e9c3678a7081e701fc05e80db18c6317c16f8c5b095e319c0798c5d07960e2c6309269134a231c35b8c6c81e700640a586b313064b7c1c49384810f088400c83e307d20f4462e8bc518c2052c20081a11306341203fc4b7010e02f407984211aa6355c03f8d17073622245f284b51a9218a424a8d4c91130b7c05e8d0b095e04146a581a3034235444c98d38810f02f416f80db01e610846a98d57101201fc68b839b1a1634b412b8889112a021a444c72f115625b41b583270e9d125640487031eee3db2082c221020e2872043d35b1d2501fe05e80f300fe356435688150842355c6a982df1a1612d46a48e971a5a100c0af83a10a4e1d0c9219639073e0c0cb13878d1551020e0af86b3142501fe05e80f30842036c16f8d531a160064043807f0106057c1d08a1317ca149c1ee96251a71020e69a8db480ff0064082807f01061acc507949317c9021e6ab88090442021c28e8d4f1a9a1bf424a840302be0e84bbc8a13029a05145f280dd07ba1ac41058d39035a354224acd570e5a34d4696874f04ae58c2210c0bd01e612d46a482df1a16147c6a78e93092a108469693bd2dca23e412a889926b5162e4e38da686170c04b4d40f38616036c05e80f31a3e345418580f31a3e088406d80bd145a4e140af8d23079636c46a040f3896a03cc18580db017a1ab42c588891abe5bd45f88d770fca08441ce880b0c521cacb1048898b1612d418580db017a149c9c283891a6a0e74b128d448b1712d41858221017a006416f84af02961acc9108d35160e4e146888d771a6635a43148257004222249ad40f38616036c05e80f3029e359c51580bd1d06036c655839d0432103c45f8893118e24bcadd82df11e612bc1d0858a81e70c2c06d80bd133a03cc68fc397073a08924cec30b0442036c05e801905be1acc0a58983244234d49c28d111af226741e88d4103423416080932299572fd41f48d7e96770f3ca48430b8dae036c05e801905be0c2c59d84b519563a6c40882190a3e351c1cb8d191a0a347c25792a51a35351e05e80db167600641858cab1a2b4e1474d4cab874e37b259dc819044200646558eab145a0e949a387392ef21ddc0a181110d8e2cecac14a2d895e036c16f80bd145a4e141cb83911a2528b669183cb1a8226945164b079abe34346978d5b24d2095c719430b81b602f400c830b029e359c28f8b07072234546948d3787d22f7a68acd1517ee34dc1e793470602351a68ac3e907a22f8cb6e8be0960f086474c430b844232ac75580f307120e5c1c88d291a260f449a3977902be34541858149160d3aae1d3814b13065b5a079c0f30ba735e42e98d6e81e70f8c69180f31a3932ae110810b19553a863c78b0a9d3b1f1c3e4878f0df25ba46a24d0fa70a35da59dca63258d23ce06d82df017a343c257858b2c4a2cea2c5c8f30b153a6e69183e117e137b66f68a789d33204493495bb118e24bc6874e93895e352a0a7d6691af1051e0a3814f00593a0e40588051afd2bce10085d903422bca6e2cd6507d22f9a6b3c3e307c22fda687c5512866266459dd29911e73db44798bf6933b100c77082571a65162e6878d672ec64d6a154cf6d18d1036e06d80bd096e31bc05e80db2712318a06dc6d70442044c06d8dc5017a00647478b3b1a6a5de4023920f069a05149d780dd0fc21fc450e84af096a12dc4ce40db8dae20646e282df017a12d40898e8f096e12bc36881110d8e162c74180db13da0aa44c44e8f9d1e3a4c86782831f8d3a4e14282891f193a3e8ba90bd050e) (ReplayFast.packedGroup 6 0x34c66988d6d07263532538c14b132928665388a188fdb02743f64a1994320892288c51105b928666c583931b3d186e50c8145029a019430d82dca08358e4293503782e240c64e793aa824b04944ec502b84be2c2479bca8b158e12149e24b09887e11042e48f3695072c246a48d3b07a235920c2c1851d05208e54188228a7f142429f4b0fa3ea2c3a813ceeb04fb5d3c13e911e9f33163457142bb9f4e2c4c15d8f98a04b11d44c5501795165f1415a9646a0272adc3f2500f8936082a806c23f11761a64148957715513e367c284b522e12ade00c869b0d3a2ada25acf8d18ba12d4631500994d22c2a800cfc51625216613e885895032a045cd45d38ba635627dfcf211f7e2cb268fcabb1a3e57fa7ffca5d17d53ff6a2581389ff35f1415c8a8a9fef0b0c73c4ff3903200641d789d882d3195c93a40eb82d203aa580cb011eb923ae04a88ea81d703acb69473f96965b9c5a842e385c61cfa5a1d475168655da7f8cb77270a2df2011d18300463eea7cccf99051209f487c4fdb813e082a7e5c771138e0d7a7e4ca530f66182c31e4f8d9f1a33141ef8c929f8f4e247d64fc5817202fc5ab938916a13efeb2084a7244d3ef68c18fbb10ea440a7dcc1dd04a21f227d6cbe5016e2dda7d4d0291f4b44c415d919a9f473bac9b64f9da83a55a4bb74b99a052466c242919694fb29f41f38ba5079a2e627b3cf6723093e563f486149f1b0fb41f38c829f172aec0228a0c9f0f318c9c48c6e977f2aa47904b19997256ec6704aa995522c645df4f7783fe01927b8d1831f763db614390be9ecf460423f917c9ecb273c0644f63a30a46042429020939327242714f5d86ba537c1b14d1f80860d8a668cd1f196a32141cc8cd09eb7522c1214f53803e3c0a7a7cd352b6d35ee3138d7a9e9b31c43368c749e8f1efc3434f438cde394205ec25d0179183ebe1860e9e832aac134926a9177318c62f8c5d117631823d6c07f04c631bc6398b5d18ce2f14bab880901b215bc05b87ac9e774e3408a413d803204f279acddf13cd16be2d78b6c9e5f181c5754d1f9a3e38741cd8d9e9e473c8c7b340f39a3e03cc68b4f299a620e446a64f25854a0b72791d025050e3fc2790cc6f270a318a355c6ab0f9603b4bc04f1d98de2d745e28c752762318278dca3304153c5e3f985da8c1f58e421f95d30c1e0e1278ad55b2d1e0b725a3c0bf01722d1a788c6ab1e213c4e03f80cc9e2303b416e4f0d975602d461a4f0b81722c4e5898f63051209f48044f0785a20b82586cb0d13cd285650a835a9e0b0b447a14f03803a06bc5044b1985720afc8524b13a04a3d9c140900095532c4c863429185222aa458c90c69e0304a418b4eff877206ba77cc2eb1df20b8277ed569283a161a77cc10705b9341e921883085232aa41488d069de70b54b594b0d961a124a71fcc8d2712320a6fac0e12ce1340640c82ea94ab295485e4c2982520c525b0c6d705d52aa680f90bd058245da3d5c6711a0106961e183c5054206921f7c8f916c21eac3128c291bea0f7471f40bb81762aa46d042e39de6387c1f78c1e85c30b8403f82e29def58246a743298652455a766c73910c23b3270dce1d0c4a386a772d43519f52f667728bd928da38aa77accd3196a0f446534ef387c60f8461d4eef9c3e38642ab8e169dd3392cadd8e1287af37c41eb8e389cb3514cb248db29837154c2b48e588f5723e45b0862518350e1e1c387aa9dcb52645ec4edf8bc609ec2ff8f5c95732ae46138625015d031e0638c429dbb069c06d4e2d9bb638bc71686911be13b6e27388889d9b3b342cd4387804a0e1c1054ad3a16e43648548ad321ad3b5652e8d6f1a9a0fa45f54d059a0a433a769cbf9207206e47f54c29983630a25fcc1bb036a421230dc61b041507f60fe8bf89817194cac04a2d834e153a500ccb9270a3382084c7f1021104a60948a2c9113222450084f318153b463fa87e70eed3a5e86f83351d9d358e19f8b3c99833a5c6604d6198ca358c3128d609d9f3fac844848321011a0e2f889f50f661a0a766c26908390e1e1c381a92b053b1e32b84749d87320c9c28c8c9d8336b49c28d9e9d7f2a4c9744ebd8a6e161a519ca3302553006b6386ed062304b40948c01062136be1128c8f190a18946d74c8f8c52323a75dc65708f53ae640987769acf359c8434aa58036162232bc65715493ade6dc95bb1b413ad632b865b152d3abe29984e49d5b26245644eab87e20f946d44e9ba3fa4082370c6e120093a6632e8a309d2f18a46bf8e3a998335fc6604e9390262a1248ac63f12293a0e6e28d489c67125ca5d95f49c47204c3e24adb88062b6a707c3012e813836bff954a9c03069c2c34dedad7211e423b87950ecd36d635689ee9b6319742e64d998e72231262ac74126a918fe2e485c10c7d31262b585691875308601c803b1fd5080e2e58202982b0fa46f54bd9982a31241e88c2093a3274462a862917b135fe31386231985359e8e884f32391351e2f887b913ea1a1269bd2af04b934562df97e28d0317443404d059a0a0cec191906a9a0b4564194907a97f307d40ea43af90320eba4cbc3e5132d26b619389ac852f006414b495184362542479c56f11e52c0e5fc969c85bf2c0c16f4bf987be2fe2394c80b0e51285637689a6930700644c146a38d46285250bc405142d284e0af8a1299df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6fc10d96d702964c8c558815b2c3a409c18b8f290c362c9a0dfc6d720d60b84169823f1f0a06fc13e94eb14fe170457b427d82a61b5c28f807f1f0a41ac0df874115762c4c0b1827d1f4d186e5568859006e3f5c386946f1f6509f673c835f05864a64273827c837f1b5c03f8f8502a600646f4881920d62aec17087410eee148c292851f047e0a84151895b04921b8c50c817d037e0e3c30d4a1980fe1b5c0a9906b1f0a1d0455d8b1314d2058c7d3851f2dca264e97a89929423314c6248e5f0aee30d24c9c3c51cf2139c16190271e511d0636b8153003237a429185250a3e08fc7c285f50e320d64ad185cd143e2654839865d150e10741c7c8331661058e3688162840f1e442a7416382a61b5c291852502c601fc5c082c91696008a0dfca791b8640220b1c16300fe2aec835824a82c73c4c5128f1302a61b5c291852500fe20647c28a1f25be12ec164869f20e6008c0308b4314c64bba0a9c6d102a6058c1c78815037e081c0a4814309a21d042018f7d24d606843f889d8840f1b5c0b1838f02a606fc10381430436264c96393fd0f923ee4ac1926b1f0a40324c9c163071e1b5c0a981bf040e160cbd08f8505223c82103c143102a074c3e393fd0f921e3c935957b2d8e3e14268900c837f058c4ca816304365de40a984d10dae058c1c781f904364bd450f894325de160c29384491325054e1c7881502c601fcb6b8a1302964bbc4ca820702b6054c3df87b706be347ca0e86c113c9054e0b1814b071e4bbcb6b81610b06149c103855f132a02a403f815b02a6284c40a86d7094e247450881bf1f160b820dfc5830aa23e141b181bf0b5e5d6453687b5042e0e7c2d1872b125624b4486868b0a0650ec2638cd89423058c0a5838f25de5b5c0b085830a4e1b5c4ca8449040a264e03f86af20e60b8455d82c711a63ef21c7c6d1071d1d0684986b387620b821c7ca1102c6264c0a586b308921b5cbd084d11f0a58e493584b50a4e1d04014882f087d0ce61c7833907320e2c6f147ad9ff200a2359c6d102c601fc4c9814b0e4628443d6966d14321acc6c680b9207d28660a4814b043601fc0e380cb012a287450c47ad82c6264c0a487ad00322ad410d91ff03b647d44b7845500c92ad64c98163144b052403f81c7212e032a508c163132605243d6807f1ec6291c7b349938f5a4bbc0b1490f95e2222246dc8db1fd50e3e19c8dd9071e38a246dd72f207d1eb63d6816305c208fc4ca8143029207241d88a7e8f5b058c10d81d30396287c0fc92df2ef2250c0ad88db0f5a134246dc16303a64b7c0ad81f90436287c0e589432ef21b5c03f82e10d8e1eb47c58f8c8f5b16ac03f82e10db21b1c8398f8b1f96347c1ad831716d21d1453145119326289215dc90f14d9058e36888db05762054789816327fa1f1c935878d09a22ad483541638dae0aec46d816308923c4c2d5851115162b1c01482c320851446224807f289a1a7c11f85ab0aa2107c83387e90f1e49ac3d68b4f0a22284246dc6d702c6008c789902100fe11247b1944d092e47e2288d6f511b635120b1cc0f02c60aec00c85110cfe19f45558dde8a233c4c607816305762d34b1c926b0fd22c2c2889272969b058c6ef8c0e9423351451e907707260f945a641638da2058a503cfc51f8e32aa3d6cf4f20022d3a0b1c6d7057620542538c0f1e26058c3e3878d0f1640920b1c815094e12c42c3878d12f6058c2688dc31efa49ac39e8a071f0a1c9417085c11422560c00b801f28621eb2508ca1108f24ee20b1c8150962161c4bd855100fe1474253871520d6489c6b681631e9e2d3c4c980bf16252d3e7a78b4f18ee5d5c2d1892910b63c2a0b1cf7d02c60d4497a8d8e9e1726949bc8a249adb06b4bff83071995314e786900682af01342ff8156981f2e0478986d11ec616ac7df8f3a97031b5c9a842bb8da20aea4c9c993073a0e44607414f98a6053a5a7cf4f0b5e02d45124b4b8976125cb204a5b8bbe5a447e942bb9e260aec52d86d70a3212ac22485ab2055296e15d909f1e261b5c03f8a5b170232ac7d693890b6e0b7c5a58b4f126602dc7be88c917ee2f7c2ea830117c532ae5be80b717e12e062248ac7097620ce24b883294b7427c78986d700fe2e0452c8f0b14b52e068148e79168d0aee789909f0576144625882e119a2097c3508511105e489a15dc2bb213e3c4c36b82e11e9e3df4935873d17021a84253858d1316489c16e8511248e07fc50f8f692b510aee84f8f130dae0aec5c0cff71e750aee253858d05c21a8484f8f130dae262c91382dd0576491c50f87ad0b8253aa5a7ccab0726592a5a5cd6d16ee2e045a789d51695314e6298e3907e23092629c3e707ca314a4d0c21713413c3654093111e193fde7d38b131fee5e4284fcf13292a3d8a84dc07f0975425e04a9093847e29fa83bcb9507b22d42839c2e10d8e0b72835c2e10d8e1442833c81516160e7c28692729b1f12c428e858d0b0e20544bd878d259a153a2a5c20b15e2027c2a54b0f961e076a521ca43044a368c1c98d8e9b1b2eb45c3839917350ce61128da107263632190d06b06720c84833506ba0fa0c7c8ad504598c631cc1cc8c5ca08741047a74fc19aa635dc1c98d329bcf088cbbc4d8b81a21f0a521ca4307160e646f34d6d94b628f2555caab24d532ee9da8cba945732d45158d871f81) (ReplayFast.packedGroup 6 0x349c69e8ce89c5b108cb4c4e2b9c1606ec0dc8fe89bef25bc0ed4c1187d62c0c1e98c108ae334a45ef85711a450fb61ef83d307da37da705d06d22e606dc80f4e039a5a4e146994def9a12033493d83168c37186c1cf4de39c524e1473d4dd985465d14143974e9b77347468b8d232dc62f7a6dbc4550f9533c65818d9319e2345a3d7c8170afa1eba0c9cbff1a3a36ec6d08db7101e064a480c9011fb63ac26c6c6851e2a004cbc24d279a4e33a2583c081052d295674893851c750cde8668337234d292e52a8d8d160e292c82b4b0786660cc482e4a5594aa2c1c864833f20a91fd63f087f499333f440a98c989b9b3bac5004d95842e59d26c7d1f122e5363619a832f066e41f252dca5b1fa10c8619096c4872b0e741ca8b8e9a3f04a4187432386465d2266cc99b118d30be7168e2484db20c43e5826c938b27146174ccb802e54942e59530903b16c440e45e98bd243842f090dc98ef142c2848f1a98a739343128e4e989f12b4b0b49d38f661ee44e94c4d8c4a0a8a620c1b7037641ea617cbb7178615745de4c1990121d3a60bcc171c92158c6174c178ab615d46194c158aea159c61a4a1f943e3942579d541182e163250dcd951b3e0f3c5fe40c79882286c0634a9ba35e54a47e84a2f81c6551a4decda12c1e36e21bbca0906ee2bca4d9c6f311112666a2384be912b07fc0fb81d4864f26cc44a8c1507560f744d94323937a0c8c1938999212a0a0485c426dac4e09b4b7c805b09450fce7c89749145e0fccab48c4e945f3e44ba48a2f11ed009e0138a9a930b039c4c24c0f8796304a601ca070945108e3f18422979b04a44f248cb8fc2232a473c8e707512ade55b8db88fef1fdc9e44b818f7e538a4ded749064626f25a7d581201d2d3629184c296971634aa08b27830654ea0e7c1cf0392082a208c3d108212c4e7048e37079e3142138c83104e22b6a575c5ff29f92ade5128eb68657432c8ab832b23392ad637a941c950f159cb2843bd84160ef46144a6d9da6465a2f4c5e90bc6474219eca6d21b50c8e191833d1f6e0a1c8b74a798aea15cc5ee4a6daf6e4382276d1c309da474244ac8951c3d296e7e784ed1fad28966df85571b6d288ebbf8e2b0796380a1ebc3d707c60f2c70540c79882031a50fc5571c911bceab4813107860f04379963c86930e841a483609437156c2ba8c4c86930d2442c88889347268c2b38dcc943350844798c02942311747b94a07825e5cc24decf9721de0a0485149999f2e0c9c7c44993816e03da3fac7e90fe21fd425749018ca6288a188c3110625219678888310f95216650d948e8f5b3d841448ffa8f372f0405b8c508f27099c3c940f381e641123c9c15f12a24b7a0dfc2551dc207440e58a09037d1dae32d92808e1b219496f4359a19a0cd483c4249839a29220dfc1d1039627da0b1cfd5090a3daa0a9c2830512439a030c01902a6206436b8359156e01844b3867f0cfa1074542823f1f9101860a986d706b2402403081bf02a65b9436b8359156e206411f89fb05c2148c292851f02c600643ac87171b86173434c859b1f0a1e343da9295083a277445d824925de05c44a8801d055a4aaa124c2491606320c1f58bcc849301fc1248497019a262a1c7cc811906324c64683d127110d6636886c702a61b5c40c835900c206fcb728ed113f6148c38643598dae054c40c835900c206fc0b1821b0a4a147cb72954d047e370c4e385cd1f0a1c9c3cd89dd096a16fc0d18aeb00510d6636b81531032149428f8061037e058cb7283590fd61fe434f86a12d4a26f43b5838e86b3054c0df80610dae206429196e506b23b444fd870c8ed71eb421080288e1b1c34126920f2f42170400a8a1f055a41ca386cf850d9f47bc45d8c811906288464643598dae054c0df80610a4601fc6e18f850d9e0d621c7c9dd05c639e2151d1d12636421a030c6d102a61b5c0308ab720121d643f240618dae054c40c85230a4a06fc0b196e500fe0a8c25d89dd096a1a7c014849f06b2086c0d0876b21264bb40308a6286b303342c68b988547147cb728f851f4e092c6e197a1162629a44c942498e1a46546758cf3098e33820dfc6d102a61b5c29181bf00fe0d64768824902fa05c40a5903120120a8c1c78f1c8e833a0c6f7438f82a6148c03f8b11069b281c81442a382a61b5c1ac82a30492402403f817d02e2052c7689031069a29a400c85230a4a147c1e283c303fe02843c9838f00c9092612481530dae20641ac87770e6a3b4403f80191bd2148c292851f037e5b94804835f13ca007c0ad844525be4ad478e8b11205200a45088b268e1b4e2448043079fae46d422591d08493287c97a81530dae20641ac87770e6a1ccc53482a300fe0064291851f20120d7c1e3830715762654386858d0cbe4b74052899904921b8c016934d00c91c36665912886b30a8c36b8153003237a41ac81f90b9a1c3483594890cba56d2386c6d702a601fc00c8de905460d6497a834f0e3217d43ac88190a46149428f85970782107455d8995071d0a8e36b8153003237a440c96e5183208fc83582e105a61c343bb8a850e660a8c7ae470d8b9a197430d835b14fe0284518461b8cba0eec17c89e484fb3b6c1af41bf8da2054c36b85230a4a147c11f8f8500fe0c640b188192dca1d1c7d38a5b0e821ddc399873505c241ac1698abb1626)) (q (ReplayFast.packedGroup 6 0x2a4c61488892ad239dc05795d11a8106960bb82e1142e28440c1807f034e06941d285252e8e1db43b0823f07122a5c677853d012216247618dbb13de2c820d2c1a705c20b1c09d8177142e0884083823f03060ea419187230f761ed425a83f305aa02841c3897f138e149c39284550b82012406f81a5055912d616c8ac487e708849ee81291dfa560a191c3a9034e15440bb82e1142e08845088107047e060c1c4807f0646175c1c380910182239c1128ec31b7626f46d2873d0c4a2ac4151438781420ee455e8c2886470ea408382e1047e0e24191936f05b20de40488dbb04c627bca4a4323858e04ec03f87a905ba3c449ee95810fd62a4caa38455009228b42c341a782ee0b8450b8221020e01fc191876d0e460ea40d385d7096a239c39e8ea927f9069e191876d07521c8c17082c7027605dc50b8221020e08fc0c1807f034e12a422a8049070e099c1bc8edd1a8e262a1c3c2c702760b7406f87f1070d069e191876d07521c8c17082c7027605dc50b8a1103060e2403f804907e64dbc1339309034e1e546a782628f2b1d546dd8d051a7e423a1f9cf1109710c8e0bb82e1142e08fc19183f305aa028474c8a9687e70c8c29283a50ee61d8428f817705c2285c1108a11020e08fc0c1838900920fcc16c8a97146633bc4448091137a36ea1f9cdf3058e04ec50b822105ba037c21181a705be2784ba4802911123322191c17705c2285c1108a11020e060c1c4807f07520fcc16a85d7096a02444738ec30fc2232c1918f1d1d0512d60508e3d15261e521f9c18300fe08841c48a1102ee0b8450b83a900920b1c09d8107047e36bc28e83f326de099c04881a71d8636ec4de89e11bb10fce16e84230d0e0fcc25a4daf87520b841c48527201e4dbc0488daf1b76359c4de500f81820b74549842311120b7cba480aea01b1d5c4c54aaf8a4e2abc804c7f50a25064e3d787c501224a544448192a00f125c59e500180fe00a48cc8a552e653fee03f82e10f96551a5fdcac72c8e5f144bb8a8a8bc317848e885e5239d17862ef85e123a5251eb218c1e8fcf1f9c96a449585620afc8a142df85be12521efc3df17ce0f846a443eb928e01ea194c32921950f7e1ef83eb183d12565fd84949ff31d547f48ff78dd23edc8264fe99f6e2b1a7c5d641147e35ee6088b3c8eab1d547c54d6184ee446a3aacd610eaa35ea7edc37b17993f2e0118a3f1f93591cbe282b3158d3e9e29d80da9a733e9c90943d59a720f545f24f7784ce037a195c32b1e5112d67bb84b50f56466a6f9d39905ba3c446f94fc78dd2466a7dfc7cb09713ef69c28cc09f7340ec7dbd1cf090a47227d9d1cf1f4f40ec7cec48323753e5e242919a89d704bc27547218e423e564df8d509823304467844eb814615042754f8982122b2a71ec403143a04a471e4f699ed244127aecb170926112c514420193e20764100819d18520e8418b4eff9f1243ba6e4c5e30bc2177c8784a7394e6235a6d2cda52b76372271ec0a11dfd386e70d90488f2b510496282ad0f2a151a70dd1e30906477252aca55270a386a67cccfb197e33e471e86238c4652c2620d7491ae63c147ae960f1c365d848178c4117c93d7652a9761205e31045f84e1b9982386a52acf951eba29527cac6290c4a396a772d3851dc93e3604883c519e12c861318f0516413dde7bb8c5c9f1731cc3aa8c649f13413c8a791e49d973b2c03d4f7798c62f14b268c6e9ed3439c13b91249ec346848d48483205d3d763138e5c870f100c1c349578c4a24ac496896d12ae5e5c3a64aa3833e47ec5518eba945b153c7bb8a2c9e53320c9888c8c9e4b3b3c19f86969ac73b3c6b186969e3b49841ba97fe9e370cb41ab4b9f900616a22abcb9f1742155c5d24cb3879a0f9c6594f0b856a44c233bc67720793bae7cd868d05725d226c5c7c31f2a362a6a0cb4104dd2c7e2df85c9163e093a1eecbf11af20f746a04edba286023481e4d899b123b4e8cc91d122ca45044d691ce9da33f547e684831ed53aae06681d114912fee7558bfa9aa334543a28d469a9f100c1bc8d468d23353c6968d510d2234e2758c6fd2859366e6cd85731af1158673e85611ce90926066804304913a4640082e49d1b12c43434b899a2e56ec6914b85970a56ec5c44d6f818e33a2603cd4d17d635ac93e8d6e92fb318c62f8bc518ea25f46394b9d812a03ba2b2cb9d270a2eda1e4d74f07920a8a191cf9111ee5d2419185650376301a741cf9111ee5d2419181bb28ed39de6a6960f1ad5020e3a2808295eb2bd41ba92609cdb104c8d54b5b8b1e164c2ca8e6c8adb2d5c2b68b5a8d531a84b9e401b8036256c3544d8f842a4e2c07a4487842e121a30ac39f0c2a1e42276c1831696077219bc4ed23910cce6c7833706660cbc8754a25a9c660043b2875913e9268e4d18a249c9b15542b68e7695b3159c2ad85731d190e061c08ad89c67506c5254d99a44e3e7222cc4591c650e8e1d18d98935b0ae44d643ed87da5812508c6d7142138ee40297b09b8b03947924a35814628d26dcc551131529ae1188a6a9303104c4c04ad98e722b62457c043115d1b9e2f686e68b4f026c2d346b9865a1ae264acc952c712f4e4098bd295835ca4bac4a6794ce3712543ca87158134f651f8dba97ff05ac0c649bd97fe36841f289bc944b28946dc4d279dd60a8c13f911e99d3) (q (ReplayFast.packedGroup 6 0x297c73c836b13b91ebe3f58a692f6a3be23d2cf9529c518be2df862e8f3f151475d41a9aad24b2498481a90b0e3a8c2e0847b13151a46581899d18461a423cacb170926498c514454d8f1a153239ec221261a5de497a835f02b64b2418b433391960e0c6149569018e0ccc6748d1b1a46345c4318d248de716246cd91968d1b1f2496485510b0e3e2c299868d147e3e8a346cb2d18221a3419c4537a47a161c0d28537277117cebbc8a4b1a7916266b593891a990fce1f98c348a8f302ca13436b86d600a221ec01d087a454c0d780d10a8d15c675f9242896f0884105898f014644a21f5cb17092628a47ae8dc907d654b225ac4b702090fce9c48c1e879345c46988fc12712355c9898be484df2c5c2498a291eba29cc21841a5ac822cf486f832f19e1064e16f8d230ae24c4468b40af847e041c4f48193014202bc2d585b100fe0694ad386872ab60efc2f887c4834b08fc057810713d2064c1a4825e832708fc08389e9015e16ac2d8807f0306148c28c8221034a26fc3438d1503260e843568d511df21ebc3e282730f1e3d4a0c9c687137e4e7c75484230f8a064c3c79596834b08fc05785210a32148c03f8f73020e16c42d582e11be60b1c4f4838904de0c641e4835504c62fec3aa81a51a922f9c0c282111d390f261708df300fe1f241e487551f710f265948bb51f8d09be256826f059e036c12f426f80fe3dcc25682df034a098c907824d002a170423c825e834b1d548cc40af847e05dc0c1822100fe06941d082e1020e285c057812904de0f242f8955a879301fc1b083238be6556a137c221047e06941d0810702ee0b8450b80af02520d2416a8f05058e04ec50883a703060e2403f83f304de0d541e483231e421d5447b8f9d1f350c8e11f8b2106463cea1e4c4550092037c700432380fe0c8c52c975d0f761ed49c29757073e3304661872b2c550c8e03f83231ec109be2a8826f1e424db475e83c884df03c413784b50892161c29b82a32e9e0f24765911e896b09bc03f84b51e76161cbff8537167a5bd465782a3270a35fa25aca55233240ec16191ce84df154458c85872ffe09bcb7a93851b2104a6050812907722a9a1f9c17705c2285c057898b06934b140d6954a815f069408382e1074201fc1a480af25fa17cc6c640af834a0d241a38355015e15440bb82e1142e28441d38183071201fc1f9936d1e4212d42548fa72ed6161c984853705462cf4b968d42896b02bc2a88221034a0e241f9936d06920d545088107074e08fc0c1807f0a4e1d5415180310a0e3fea1f9c0af02ee0b8450b83f309523e9c59a8b3c87e706941a4834706aa02bc2a8817705c2285c50883a1074e060c1c483f3096a1624ab4853716221a367d288da896b01fc35693091df220c4594970f20010fce7748b19165220c45a08d88869302bc11081a5020e0e841d3823f030601fc1a48b8106c2161c4df8129134d0d26057855102ee06941708a171422041c1d083a7063208fc0c1838900fe098c9b68f2106920d2c1f7851d2ed61ab4b6f87bb0f6a3be412e8a9887df098c7908551058e149c6508bfb1062141c3d4868d11ee3e6cba4958112ee2b4a1a4c36110b23762057c1a5074201fc057834906aa4bf42f980131c5a3be468a827286d75f1415b8ac686930b84163813b020e0e841d3823f0306088403f83ef06920d2ca7187b90f6617c435696df26123be41cf8d5115921fd463b801f2fd23c0a1a4c107074208fc0c18389044201fc1b08129069226fc1b5936c87df0b84163813b020e0e841d3823f0306088403f8ce907de0d2ca7187b90f6617c435696df1df2354412e80c718ee5f9c51d43ef99d2041c1d0823f0306088403f8361025226fc1b5c9a7018d02be0d28a1107420e9c0c1838900fe0dac1aa87c9096a02bc39e88891ace1bcc1f783f28e7b301c6f144b58f9201fc1f98b11136629721f9c7c92332466c55c8d750ace465a1b5c177034a0b8450b8a11020e0e841d38319047e060c1c4807f04c60dac37c834b07e620c416c84b509523c8439e8b69103a311413985c1003a069a39ec2632612262c51a87c70ffa1cf4b7a8d43253235142b389570b411cf66b98f97205112d613182e1058e01fc3aa84b5015e31045fd8184896b098c9fe93092e76281c7b08e1b25325bd49c2856b17c90fce16e86ad0ba633dc057436b84c6380c17082c7063208fc1b087c905da33bc40e85d3015e33dc12a82d904ba1dc41cf87450e5614741b58755188222b477f814f0f3e24bc3d285a0815f25f405743239f7a33e20d3c479131506960bb8183071201fc1708a11142e0694907824d1b864e7c00980170b7e17042e181a70a3e0e94292844525ae297c19195811ff50c8e3e4888905be309c73b80af00523d0c59541a7834a09342e0920f002a4e7c6e1817705c2285c1108107047e01fc0d383230bae0e1c15688e7035a0efc3f094bc8647069412685c102ee0b8450b8221034e56041d485c3273e370c083823f03060e24191936f2ed64c246bd8d631b750c8e16e93dd2d92315c61441a78752069412685c3241e005c00a939f1b8605dc1708a1704422844083823f03060e2403f87c905be20741f981a705aa25fc578832287e701fc3e4881d075205dc50b8a11020e060c1c4822105b20de4519832391122ae48cc41a78f920b7c16e8f1127ba) (ReplayFast.packedGroup 6 0x538c5c085f10df208840a684a90a3a0b2c4df86851a8e14dc78a87251aa25fa41bd835b018e04cc64c81a6829b00643d987b90be25c2c2938171098229fc751930924861ebc13785271062141c21e8f110f522aba00dc5f1047e1d943ac868315f227d400c801b05c1029e0a986f9047e041c0578221034a12a4292851d0596029c1288dc329125de40c692f5002a05340d48f99078e34d40b58b1f2c81053612892f51b860d3c1e08221031a05342e9816b163e06ae08e8e52829b0884bbc8b2d134a3ea41ec8510814f08fc0a98107034a147429284a90df202bc03f80a7026629fc13181a7029a163464c8e8f018e50840d683dc829b01fc37c8133034e3e1400c82e107863d3c0798267029a0d44b8d8edd1f11029e37c82212ef20634024815b04c6006405381a91f0a05ac2e4862f142a11d20d4cc6f178a31cc63582131e9e58220d2c153047e041c05781a504a229fc13181a9035509f664c80879b36021a0d5c07f0df204cc0d38251015e06ac6ae8c15193248f47fd41ab8046591c14282831fa506a6128818f026606a441997c309fd06a6128826302661be403f81a90a3e4e647c281a68353094413181330df201fc29381a71f0a20c492181a92b31069e6348c6f178a31c4109856b101a24120d2c1530df208fc057822100fe03c4bbc818d25ea5c2c0d581a5045e370ca4485f5069e1c4c38c802f07820b8443082c70b9a1de40d38741155a2a2c56397c500520234af381b5108622320d3cb2916222cdc8cd83f327c619bc72d41a580fe054c05782212ef20634b858107047e06ac3a381611fca234c024827d003224ec05385f3093211cc2e680c70b0e069464c81a6834b1c643c781a484fb2c343ca41ab82c220c4ae9849d1df1069e63a8c6918de2f1463586b118d90696bbc8c01031a05840d288bb0d223a3a0a9c23f020e02bc13e817114fe054c254845d0a4a14740d595410552011c12785c100fe1a1c25b81a6855308fc083827d14fe054c057817109521174292851d0356550403f868704c60aa4747814f28423262154cc7518ce31bc5e28c710d1e084c31841ab847e041c110807f066e0aa4ac689bf25b60b8416c83c903560d742b889bf0cc61fdc2a680c7232e3264bae8c6718e25d5c3ec41ab9a2a26fcac6866302664a840d580f304e63a3c6e8833321761edc77e8c28879301fc4df92db2b1a08841e4835d0a6e15c63db87bd1b6a3bf47ed45378fee15346b743c99a2a26fcac68663254209cc19985510f6e27bc77e837b182247bc7478f288553063c09983c9008e093c15497a10f9250bc91e8587159659044bd8ac10a223d3c3fe924c879308c411f822104c61f24170923d0b0e14dc4c79641162a099c7a743c39ec648f4b20433780fe0f1cbd08f851df21fc43f5842324d63bf471982cd89a23b0a0d5cc6918de2f146388c7318ba31e4109880d0e0624120a9c23f020e09f453f807f0d1a054c32181270c7e147c9cc82cd05c24bec4f581ab0be61f2c182c54508f50b3603f86430a3e4e6411f810714fe0884260817105c24bec4f5878d0f1e06bc4138fbe834b4a642c4415380fe054c343827d02a61a3411f810714fe02bc03f81a50a3e204c31993990eee151c46541a584fa054cac6868d047e041c53f8171015e088403f85270972069417087cb120206b42a087af25d209be0118fc91e9d069629386950eae586428689ef2aba031c67487552391054e346823f020e09f453f818f026602bc03f81a52a82054c023824f0552170c137851f14d24b6c1e18b99030a2c446a188f917b2189c19b426f8a4e341c182415380fe03c413787470a3e4e641f5836b0dd20b346b28d5d1ee215cc0a98fde86d72a2c56396471fd2121454d426f80fe03c429384fd201a3fe4586826e860b01fc2939243060a1d541e443059652377c59641a58d1a08fc083827d14fe02bc2f981a5008e093c15497a10f9250bc170923d275e21920d2c231034a204c534836a834b17dc293873d248606942b892e90d5a589460141a584621d5cb0c86132b7219842ed8305061a069239ec07f10621cf41368263158e48f43e1c7551f6d1ebeb878e8f1e751cf625a8f5d1e691a362f98f1105c117ce03f84b88ba72cb45a08e78859b31946698ccd179e361c40183f105990f267a783c9230a463c3d185d289ff3e141318c7518d231bc5e285771006573c166438dac725b94293436b8c6617dc3e0923d0cc22a12190c397071a34b213ec0af044201fcbbc818d02b60584190852504fa05ac2e58d1525ae0dac2c6888909250dae11085cb00fe345439e92f52ef21a3213ec221031a0584bbc836b078e163403f868704fa124e2c682bb1ec50f1e03f86ad1df10dae110977900fe0dac2c6868709a23d8a1b5c221031a056c97a9779020e0b8416e84d10fc61fac1e387c3061e4e7c7c68ced0be50c8619080af044206340ae977900fe0dacbda849320323be2249c0af06c60c821b5c2212e1606340ad92f52ef229a41b5816b0b9613fc1af43eb93ce2c5c249828907d50dae03f82212e1618cc77c4321815e01fc190891504425c2c0c6807f0c660dac4098ef929d205aa1b5c2212e1629a4319818d02ba08fc0838ead05ba0b82190c2212e16041c03f818d02c205740ad92f52ef20b846f987af14de0f1c16f830f0642064c1318b2d245a)))) (q (q (ReplayFast.packedGroup 6 0x6c411082cd03563c1c1a480eb1ff60a5c283802f0546473c9b6816b05861a5c767923b208d06ae4328031059504f652a832b0591040e05281dd0b5601d403f95470a4e54ec0d0838904420ea4081813d1ff610e414b80491a72093209ec75514aa0cac58d4103834606748fd8a910ba2331a03ac52500e9037e09e810280eb029411081ab029601d409e80de80eb12a40d58107014a0524110807508aa05c410581cf00324a2c58780a502960064135c2e10f26134474d41ab80ea029411089830319040e06e88ae81bf040c45740758306044421e84b3014a147403a82e1058e04ec50983190092041c2548389044201fc078845502ee27a40d1928b12de278402580df0bae0b6413581dd09da154421f82632e364db406881ab0cc21c542ed443d80ea012408380a504420b841d482c702be287409d819f033a00b422a8f7680eb041c052851d095212cc1c484490362088403f80f1087a284c1a3835503ba54ec2a88b4b1f4e068c22a86ad13c201d421fc9bf1a2a29ea03ac3190d2e2cf47678ed100ea01340278afb26da2cd47839112887b14741c4939f1b8609344f485c325162ac40ee8551087901d67678ed1006601d441c8853179110f66b182251d863adc6268da487e71a5c78d8ece87bb1f543a643c9858e04ec20e8dc5135d0f1e1bf8c55275d0f0e57b82dc877f182c22243879436251c1f08c0e8327064c664436bace61bf4649435d8eca1d644fa87b1144a1a9c3d985cc867b1264182c0a3060a176219cc7730ec2128c54b80a30f3d0cde4c5853d0b0d0cce220843f00265e22195ccc114aa3b92191c9d1179e30e43128c36859b01fc321900720010b2e1518ed2835717a46ec81ab2e890aa6bb88e7f18a5029608980a48543318c6348c6f18d631846368219299d09be76b9242814b044405241a7834e17620fcc7bb0f6a17620d5cbc72e9d069e1df8b42834b296c5e3833c832733746728ce312aa33520adc23100c600b20a7c3a910620f1a057cbfd1a32367c6d693211b55029e6788d1d1a462f7c98f8d16814b01fc0a7845d014a148c32140a5829e1174053810700fe0294057875d0ede028611f82e10c7e29fc16a80a114620e7a057c07f0c8502960a7845d014e08cc08380af044201fcbbc818d25ea07e4b8581611e5e1da43ae876f02b612e4024893b014a5d9c251415ba03248b430d835e829f029c08380af044201fc0a78519095a148c2d885ab244e056c9ec83232ab61a1c4df85f10a9a064c2608a7f014206bc1df87c483271534271977911120d8c19c8e9a82b7029c0a784ad244e097a0a7c0a7020e02bc03f823f029e198c32a815b02e2563453f80a12ab20ab47c283bf035a0ee41bf955b0b0e17c48f7835d034a388c0c98c8b191a324c55f8c8282b702bc11080a72ef23c140a7807f0466041c17083232ab626fc0248f850be20d8c49d831105421b3a0a7c23f014e08cc057822100fe056c28f8525034e0b842eb814f05aa09442fa87651b8652242e6818d138e1c6400a865d0bb60ab420e879909aa44a20a7c0a702b6069c28f823f020e02bc534814f29d65e8453f8a6f0b82170c0508349055a35b4894414f82b602bc534851f14de16345cc82df029e0d7ca1084e714da22247ff41a782b608fc0538107034e06ac53f80a11de63a642e641ab847e056c28f81070442069c16580a7046602bc97a8049127602940d541a782b608fc0538107015e088403f8a69034e29fc2eb8f852dca04a41ae8a6f23de0b7c50c832a834f056c05780a704425de47828f8514d20d8c5258a6f05be2864794415b847e029c08380af0442069c0ad825104dd056e0d3823f014e041c057807f05c20b440ad817114fe02845dc80df08aa149c07584b883531d547a7918282b7029c17082d5034e08fc057822100fe5de40c692f52e16056c0b084a9244e06a440e84930b1a243a0d4c7c90b0e1e342a7966f09ce170c1af824c834f08fc0538233020e02bc110807f03521be417082d11f0a0aa4099817114fe02841668455034e037c58a838705220dfc26842cd814208cc03f84b90a4e0e340d380eb162a134414842a9844209be0c692f52e16058425482cb244e06aa0d4c23f014e08cc08380af04420b841688f85035205c453f80a104de115406f8b15070e0dfc0d2426f84420e3409481a4835308cc1109779009224ec15083631a3e06961ae91ef059905ae2ef85e523a1054e28f85250c662bb2053c07f014e14842918643014e16ac29184ad015e1464083822100fe05ac11f82cb02a60944a44977925ea00543d28ae282a714842d58523095a146403f81530be2538c4df8d150fee1c946a88c4f0a9a06a487d970f1d1e319460b8ce882a7054c0d2826f18ca35745f38575193109be5868cc9179e333c2ba80bf0ce2412a0b5c0a70b56148c29084ad015e1464083822100fe08fc0b58687137e34545588c4f0fee1534137958d273e4bf4bbc89df078d09be0d482a904de3192154cc17193109be5e78c17017e40e20d4cfc90eaa1ffa0b5c5230a4212b428c807f02d62cc43e481a50dd206148cd41a5958e2ca43e1416b80fe03c43e4815304c60dac3aa8ff682a72c244c540a780fe054c053845d029b1da432140a782a608fc08380af044201fc053801b29c61ee43d982e1029a56346e1977925ea1fec1e3414d80fe) (q (ReplayFast.packedGroup 6 0x552a22dc60708b6558a002d235000916de0518a4c8b4f17b43b484052ff5160ea3d83ad111622e41fa4571873e17346e381de8a9f2664261454d994a4e14656454790c2196229bc21b13c114d63f086388a2b086c0428b0689ff006c261449582d2130a202c7bb0f6a271c78b4377809a09e415042e586ee2ba2124c45f136d05a6291816883b31254212416985c20b94350807f080a145400c824902d216cc40b8583036213fc29a853706321c74c0281dd25da07643e393fd0b4e03444da8a4903fe069c017804505ba1b5c13488d3179a13b42129223092a091c4388855179114f62f38f5a8a6f0b9403f84b10a6e13fcabd86a1095609240b485b3102e160cc0281d927fa169c0d384ed084a488c24a833b097114de0b4858303b914d600c8017003e342447745158492205c2c193f6897303cc68d822516e2345c25c891885cb05a42c182e503b9108e31785f514a10b962c182492e2e108c0b49805102e169c2d981d903fe128c9fe81a7094a0b9428c8df285cb108c25682e489ff09242c187c88847148421144eda112421423f9080892b12549114423897a05a42c1811103b90926368858302d20774088940702d216cc2c181d903fe12940ee84ad0956092468a84231376128c28c8444849305a42d985830ca647ec0ec4169849205a432991fb0b66160c00d8f3082d309242d9858302d212b4945811103b505a612485b3102e160c79e87e70f8e4ff40b4878b23f6076a26ad46525d61e243e04249834a0922090c121020109262c187e7003605c4124825e88471fc43fc84231a8e5c5a260d28d01b6075a25ccb711a3201c462e44b7a20a42747b4449380360b921e1c1ff03420f0a239c5790ade35e20b6c16d12a1111e2e185bf1e3d110e40a85ed0f6619f435e8a531e2d10fe00d8b4c832730a418a8025032504ae29a812a87d7426c25c40e381c62fc41f5852317e90fae0718bf1087a2fcc2588be707d610fcb338bc4887f237c427801b169210fc5f480d907d62f9410a80fa887f038c5f8843d09562fca21ec6af0873006c17543eb81c62fc400d8b49178a01c42908be687ab188c48b40e397ca038c5f0801b1692085c1f58bf7173e24cc46489251789038e00d8b49042e0fac5fb8b9f126623242cf83d517ea1ce421c80e287d72f9421e8bc50b6e4e14493839d12260fac5fa443d978a2f845f2839127090fae1f58acf0f1e1e345f58be317de154c4c6851f17d910e65f2801b16922fdc16f85d518f62f8a1f7c6df02322a3a1f5c3eb0d8e006cbb384bc87d70fac2908bf087d70f542928bf487ab2fac2b38be50fba2f1214fc64b053d0dd681f87a320510cce45993a0865b17b44ff432b8c321c2a166c84b01ed0b2e1cf837513f50aae01c8242854300d4a61426b84661b8c110c2ad05560ec44f842038b56426caa341f78ed2117437341bd8dae20d20d5ca0510b106a619695f2834b006c56b4089802e007c044419380a603ba0a9c7cb094607fc0fb82051a5626e20a7c83104da14fc2894107841e02dc0de41039976325a07fc7ab1e9903c6768828721bd03ae2218515088d038e5f8938917c9037e6878d5681bb40cc8d58483236503162d5888881872c0c60883d519e102962858ab08143524c6ac40498b562c9200dc23f014a088405080c50036052c024401b8036029405080c3018a006407f893a8037006c06e807f1ee50286089810700fe006c06e8643014a1dd428f85230eba1dbc4ca8a7f033e068c17080a11be603aa06ec45d003501d61018da68037044c00d40498286037a00dc11100ea029402481490286037408380e3029601fc0c1817114fe27c40cf81a32b06056c1bf82511f0a03c428f852300360a841318af71de636c2078c07f0c5e1344627813d230503ae75d8fbe81bb038c0528049028605240a58075044201fc0c1817101ba09440838a7f13e2067c0d18019161e03c429180ea81e300640d182e10bae1e4c7e584d101e2146425a8ec119d234fc67640f18346149c2d88aa30e42097a075c7650eb23aec25c835d1315037606e81ce81c701240b88183014a052c03a822100fe03c428f85190972038cadf89f1033e068c00c870d087203acb1d826d1202552cbd08263035103c60528075009205c40a781830296088403f810714fe27c40cf81a300321c344f0804b02062a44078852714d2262c711868681e34e6403f80f10a4612b4199860f0bd23e1471981a50325040e0528049029208840a58107003205c453f8075029e060c58781030a4612b4945826a8207029403a804902e2053c11081490296041c00c8b0f2f4229fc0d189f1030601fc078852702061d1c534834912020fac71184210de5053e03f8a2f039d040e0a985268093012403a80a500fe26540ee953b05c206840d1819f0ee61d841d2852309da551c75d976710ca2a5c3c58af6809301d4052822100924bd4b8585ab15cd012603a8103014a284ca9d819f03ba16ac44a8221264601fc27686ad0092569c0a785468093029408182e100ea01fc0ee95470b56149c44a953b14260c641c4822103560d2c1aa83ef00923c1c0758296835701fc03a8389020602940ee85ab027a154444a953b04424c8c50981ab068e523c09482a304c64db20d5c0a502060b840ee85ab09da1e7403a807f2a8e0e2409e85270aa22254a9d8a130632) (ReplayFast.packedGroup 6 0x99413091b1058e43fc53280cc800b08fc470816b000a0c64090908703570cec8cc412183a604848f44005a37605ac0df800523a208fc47085e70c9206ac00c829d2282024c8cc86830362074c0e581d1210e1d7c01d8293048e459443488710dda221c42a829f02720eac08b8317005a025450e4683821a08fca068097012a293214ec10d2bfd06fe15a8683228106ae0d5816b0bce46ec7e98035048e21b44a68869119a23842d581110192022c33d41ab82d6179c8dd8fd3006a091c438885510d2221c00291d1047e238432481b103a6421c00c9199022257fc8a08093053a0a4c14f82c722ca0eac3768139022e046cac191c30696139c35281ab0a1626140df4005a37623840b586a7210e0d0435e8fd30d9e0fdc0d89199000a495a33dc6490b1a161c3ce85290cf611bc35788f48d9f0fdc0e89199057e044498d823f2bfe1a448a086f70d5a459235ec23f021a05d475546a791c218660e9823f0c31017e139811100bd05ae8dd847f02d64722307c1190dbe55e20b5d1bb0906437481d816b06fe421a0b5d1bb090640ecad191bb090640ec8cc86a70c1e460c1988abb22820ae4022823f23a205ac3d186ad22ca3aac10286bd1fa612ec22646bd819a07440d8823f006648ec8e186f70d211ac62c081308c1f011494891991576450415c91d10d5a183c8b246ad867e046436f889e8d4f120c088903a82471b1c26141218246048495a46a583a20294532469181963aac04a80a48d1f08fc4574547847e175a119c2330a8d10fe292843e8d1b159c72643bd8fde0ef20bcc23f02f1198640b866080b7016c48d4683803657fa33cc4151cd919ce3528dc48ce3086400d8d948cdf100c7664271846209c229fc53f15e10ef637a83bc8ccf006c5ae46618f1a504a32ec1eb2dd5196600c821b1bed190e5a380e3016e2d7231fce2b1c16408c0da90708c73077476a46318c6220244058e188c6339744088e1c8c43358486e461da8c619aa2f5c01b296d14c622a84fb892e080a27bc0450222291a24ac3f7092a1a1a27ac51f2731133e01e9798899b00f4bb944cb88be2702264c4610dae10fca1144c7807a291a25dc11108be5f3a246c6d102220baa243c04f296610c202fc2551dc252a402d805f14c9114e7d680b7079e2dd21bfc23f0bae052c125416782ce0dfa227d3fd2e2e166a196c7690659113683982ea888717c422189d288531fe43f187f10d7a17aa210c01b09790fb6abb8af703a90f6e1f683db1b5234a41e68d9c87b71e7421083db07ce364a200c1a1080226dc01e932282bb0b4c170406b80d63212073c5230036149400c80e7028606842008a7f0292261425d40e78a4614940d0840107d6039c0e089e881cf10040d085250a460fac0ae8a4d01ce4924a9d415d8a4a148c00d84c300c24b7c0ae85230a4a0fac00d84c30d3e086cbbc827310321cd453193d2884f283c175436ba38a474c278908883333074615416182c20b0415f900282c3444415e900a816732ccb0140ad8f46160a035c06b00db32340b48c93190e15cc29187230e0e133a035c01b16be085c31885a3125223a44958907121a236410d8c8700d6089405984c50a3e322426384c91916068c6ee8c9302c202b403686f9276a113c27d8c7f00ce04cc1d2977882c31c1433984fb2cca04ccbcd40b3990e006c5af82170c62168c495890709ee04cc27a86f900d6089448688d90b3e112428f8c890e6231fc0af83a50e724b7c03384530c2e283c26140ad80d6089400d8b5f042e18c42d1892b121a2364224851f191201b49da844d18fe185c1d28739141e10fa036cc8700d6089428f8c890996112400d8b5f042e18c42d1892911d224ac46c859f13fa27e4214842702c202b403680b3103e114c4a0954480db006c5af80ad190e131428f8c89098e322c2658c931006167c4fe89f900da00444338667090e11949dc838e82c3324c246867918b901ae2cf806b0c7211243a3932a80d7321c00d8b5f042e18c42d1892911d2249c4898c8f00d61be41b5881502c20664640852f264a322a0ccc78f18ba2c2c05c86630919058603587490df2185c6438631098a190c4448183230101ae3a38c8700362d7c10b86310b4624ac483859f0436112427a84c5047e01ac64581a31bba1c8c8e6852707d605844a1849b093e34aca9f406b80362d7c10b86310b4624ac4838c8709ea2024482811b043606c44fe89f9099a18fc09986210c3a1d1c10b85a3124e244c495896d0b3e1124033806b00da5c2c09c838910a2306449a881f0faa11ac0cc85308c87321c224801b16be18c410b85a31256167c31c8c8f101223643a4836b09e2160464584c71912190c227806702c208fc10d86590a1a19740e78183300e018232ec23f0d320fac5a7869f093e27bc5328ece8cb345ec0c1907e8c87112c31fd20718b918e63a3801b16be323410b86310b46249c489892b120e23642248639089a107c31f85272e764ba439584d12c5518fe64384c509ea0dac2c08c8b026214bca0a8c808c734724318c567190d189e405839d2c41189638c88131131188e3df86b52a1253d432794d90be217343288a888c370024a904619803605f40b88f648c1f0d1c125460b836a038a2f9c0571ea1175e0be85d68bd311543ab42a18bc60a1c225804f0541175e00d90368bab010492045d38a66))) (q (ReplayFast.packedGroup 6 0x104c02785fd053e5b44898429385260c640f882e7000e00440d28469044e06dc8cb81b1015200cc1aa83530c1e15042d585870a662ce2149c79d03e200440db9539232d089e0d2919a802306948cd8011052606c417386df03e2001c0d283550632136c3ba86e71136280c1b28033023208b4814822700fe20d226dc95f244a465c02487750da620d2113c045019252a4045809b2f6a19e45a2881e80230a4c0d885e505ce1b7c0d281f106aa00442799197044e40a426d80490b56163408888150985004614981b10bca0b9c36f801120521c1426dc64b233207c4003803305ce046411684f708aa464c33c919101262b0a008c31903e2062c1738007052606c429590290e0a192c8cc85e505ce1b7c0f880070066046411684f72326105404986f722161a549cc8011232a13f426d452b8bca1b7c11680290e0e46648c887050826013c2fe89810a56123c4af83eb244a16ac8cb47078c961c1681486f322610a4e149926f20510a4e2f282930c960b9c36f81f1000e00cc08c822d063208fc8149199008a13dc8c9841501261bdc885801112ca219c91285f9232e586c19546f7882a024c9a746f5892e4a02149c1f1000e00cc17381190632089c09f8851113606a41d59029053a44c2113c1f109e613c48cb823f205244c48ca926d15761bcc2e085c30e0d001e0c58fc30e0a07c4173818b06aa001c7eb83190f461b7c08c8fab044e0eb43568f750cf63f347b581b10525001e38281f103160d1c1aa83530dea3f5c2f286f7000e153c7e846f783621bcc7af46f583160d547eb870505ce062c0d281f106aa0d4c18c86df0bca1e8c37b895f0e1e5d3c11f85d31da21bd414e926d15760c242e087079bea1a9237bc70505ce062c0d281f1113606a41d5829d1ed6516c37b8fce8e0b062c0d28fd48def174c76846f58de63eac11386ad05263f3213ac3ad0cf5001e3d185e505ce062c0d281f1068e0c647e884f3135a3eac9378275000d1bce02295c28dd300dc0da83ee8dcf17bc30384570c810b9e1a381a522ce0d1c0c58fb10dce07c401985ab00360d1c1aa91690dd21e8c2f281f106320b9c8b0945b24764074348c1b107ed0b9e373834706aa069417380490b0e1b6429984c3097e36dc17442e7847e0b9c022926d03a2170c34846e9868e455a373c347034a459c8b1847f05ce13dc8af46cf8572542a35eceaf004a5fb2353c0330c1d19eea8b81a88023046411688a50022280c027836510624642332c3a70a4d180642b81388a9f13cc2a783190f420fbc242901c800f08b41f786df000e00cc3878fd51f9a3f4c4a789ad0c923eac2de85ff1e0e3e7a2d6c6df2685153e01b80331ed5150646d81b51cc24672294c2150e5e189a234c5e523351166038974e815b46cc89c80ad206510be1089512880706742a0950d23f50fd60da803702321b7c1d6929d027d0f764d686ad23790dce3299554865729dc0808eaa83e30d4c0d281f121110a7654f926c84cb044c91f845884c316ac29995b083e30d4c13081f11fd509861a98a11210e0d1c834829d04c207c41aa908b04ca1e8c2f2866303163de4195907f082617f41b9829f20c90dce116864b267a51ea195c531092e1154be181dd0f922fe482f828117b90a7eaa597ff25890a761aa835321160d1c0f886df001e3f9a130c1f106a6198c76741f1a4de13dc022835506a6422c13287a304c217941a38319000a41a411686df03e2026455d926d019e01fc2e081b12aee0eaca0a83f518ea29846be88b70cca56820f8c6df0f46179418c908120ca23fc1d6829d03e2252c4af832b2fa10a76443889b0dbe16b2149c04526ed09d632f8e0d2aed09961a9907484c30d4c83a826106aa0d4c845834706320b0c11f8f0720be3fac8348a9524de49b436f82c7210e17042e1957707565ffc1328f792b3e21e445082fd2b7a045c274908284cb2a54169810b24560684527426186a6098415c907482e705cc924426186a64192113cfc305723eaa0dfc2bf20b506ae02280ce82d705ac15f8f0a82d7486485441218ade038a08ec4030e861a62005c7cd07b9002604f898508f100168dd848320760444002802f02d6179c8dd88e10086421c0d581bf048e21b44a6886f129e21a444d88210012474401e8fd3002619248cc92452fa2470c35785ab296e12fc2248455091e46c43e5804f2b2610b4217911b09fa17e4273827522ca0d94501400982d606fc09091bb02d600140219087007a3f4c3248009050609e48c1911b23320d2c78391652e324502004d1bb0012470c0b588e1000a010c843802f0356179c1238649024221b44a68869119a044400a85ab0016163433d85870f3a1c7438a8093023a4ee429e914103fe08cc357854e801706c45464009a37605ac47080050086421c01e8fd3002e00bc0d585e7048e19240098121001221a44108227082a4b3427e85ab0a0e46c4027881f08d210b421984490bf218041f5911b0f964a0a004c869119a002c004811b0232470c8b28959069614a48c1846f288a123c2248202824304440b58121037f0afc8cc412182d600140178043210e06ac2f3824710e22154090916502325f6c09c4121800a238400b8043007a1bb4b638121019a0744bbc4121800a00bc0b585e711c2005c02190870356091c4348365241600f47e9823f2a4a0dcc88d8279009a) (q (ReplayFast.packedGroup 6 0xebc17540a1847e1ce4b3e85232dca4d1c1d2801b003210e440c852501420d7cbe7834f14264bd43bb933b0a3e18dc49f926f09ce1a6432b89f5040e44a21afd6e506be09a4170435f847e147c39c84390a4a5b949cc80a106e21da440c80192cfa1c6c40085230702195c02d84a307d50d5604386b6814308fc39c83a5087220649a38c7b2cfa0064acc814b0eee24fc2a386990cae27d459e8b1101410d4e39c83a500360bac36b8a0e868f55a41678dcb0143038c59d80a0865708fc4f5431b8caa1a22184c01b16c10b9e2f18aea853f1c5438e85da853b08fc10d8a44852f088c91042759a3a348c2b5855301c637746904261847e1154afc849704920fac3b582090a1a16c42ec4249892e2c22116c23f0036061c124422984360a5a113c6eb2a0d08760038447241107e61b0800706bd07d611f858a82e708fc0b941f18036208a0d9c3df1a32367c1f28bfc83570cbc18d833120a506a6314862682d723b4319413f800e092a087c005239d040600d85250985038628385310b56033c5348eb92a7d033e2d584550406127424f80e124e6149c9cc80cf0eda10fc03080ff847e2932070c5ab0a62141c22a8203093a14340678a75093e006c28f84c30436295c50e94af01c201840c18b27015206cc1aa83a881c3006c0c084cd2a75033e0fc9540815b16ac2938203087e1a7c2e640a58f6a1eec12e40938be220042e6408b8a0e4b32026c16b2e490046003922c801b4b2c003ca1105ce089c00881f1000e00cc18c80ad001a17943d1804d0d220fba026c04d03620fdc056404d809a07c411384f10632001c1738011001a08fc019808b015a0114049913d227e038453b80cd019e025493685c30202043c05240e1809a07c411384f1227a08fc056804501c2081419540e1815a08fc02286a50b86093a049c7a3057209d2026c1f1044e13c4003800d009a08fc056834706a61bcc55d829d24da01fc10e81a1282a0c2432285bf01fe4f4c070828114ca1a94b0d9116809b0c640f882e7000e00cc0088227001a0134045c7a30bca13cc0dc83ee809b0044113800d015a011417381f1047e472402681a91136257c92291c324da0cac2e181f5040a0292026c0ad00220b9c1d583ad053a4502006c1a506aa178405682e7044e1b7c11681f106a6473c13081a91146228409f8a9d06d60034026809b053e578c8d986470bfa104c2de404d83e2001c01982e7023208b40d291bd082a20b4026804f223a282c8d9400d86a60d540d2836b044e07c454e82e704c206a445188d5000e003404581ab0396024c8d985fd2a6e1ae4323846d293a46f2049c1a5068e0a7c28391bd09f2024c1e28228827f07c411382e7015a09840d4889b034a0d542f08011000e0c6409f426180220b9c0d283ab075a08a614e9142827f011436f8033023221444af813f0e1e06c41f886f322864ddc1ee40ad85ce089c36f801103e2001c0198119045a06941aa83190bc202b481e81b5239e09841fa813f2286214441082292366104c02785fd2a6e57f449a848f08da489c8de4261834a02b40f882e7000e00441138355207a04641a9836b07b246cc283826087b340f454e836b07b2473c0198119045a104c24384fd04c10f6676d808f0ba646f2130c36b153a16ac13091b3239e06d4019831909f2006c5a581391616214425f88213029098628384550cc908a60f88011036a089c003803305ce046411681a506320fd42d6813f22860d94429949f106246f488e8415011e013441440ad8022089c3d181a506aa178417381f106a60c64056903b036a0b0c374858309064c6c6b391410ba646ea056c011044e1e8c0d283550bc20b9c00381f106a60c6411480ad202219dc1ec89ad075a40d427988db0cf6098481c43d9a02219dc35640ad8f4600cc08c81b50586516c374858309e644f489f83ff0dbe08b4299829f015a0f6427e8eaf09c600942e8847a87b317f420984870862022c4678a3908f50a7e28386bc845306941aa85e107b20c640f8822700220b0c3d182e7036a19ec1d586df000e00cc08c822d068e0a7c7839485058e1b8402685ff050257244f98877045224dc045910887b3004411381a506aa178417386df03e2001c0198119045a0d4c18c845b09e6236c81c85d3206a1054324846910ce215c09c822703e20c641a982e7000e00440d283550bc2116c279903911b6174c81a84150c9211a435c83d90632089c0d283550bc2004417386df03e20d4c003845b09e640e446d85d3206a1924116841508d224e44a6843d2fa111a62fe85ff2066282c802445b8f461a9a149c4a705d5089e1aa8227034a474a113c29309ee0d1c149829f002207c400382e706aa089c81f853108b600cc08c822d228a46d41d6864b011a4af4209804f25f1116e15c82c320350a4e00d83550526089c02280cb019a025c550429380360a4c022823f02ee3aaa149c1a506aa1a5a113d1cd090a40fa008c01106aa4672008c4db233217bc22d81f105ce001c00881a508d2089c8c8829309b646642f786df006604641a38775053e44c4325808d06da272c8854293863207c41738007034a11a411384db233217bc14986df006604641169193082a192430088670bf25cfa26dc29303e2062c17380070022069411386df023208b41a38b3908d202a401984db232214c42a7919689b7) (ReplayFast.packedGroup 6 0x117c7a28f270bc23cfc74f842b1356235c784888f10e6125476c8007093a0a047718f0713da20fc776449d8b2626ac784842b11ae21cc24a8ed9242e3b140038f1905860cfc62e44958582493a1dec5950b1e01fc1de84a7096202e45d944599dda193479644059e7e112c74f43dd83023a7a104c9db1dc507be35f86cd0a7d079e054866307ee1a1c3ed859103ce07bc3e9858f02d24e7474592e71779031636880c4813f454c24b809f014608241f543bd8b2a163c25884a71ad10dc6230924085d3027c2db42438bfa16542c9827b00a2090ca5f8432847f1fa41de838281770b8c39f84590175059ebdf948700325fec2f68da70c0610120a9d2e902a504962e38d52818b044424a40839af249c46ac4009905e006c10d85190a4216c40b381250b5600242918169097a130417482e10d421b440418371138226ec0628177075227c4003858308b607e438f8b69255a08fa062c06104e62da406282bb1ecd0dc600485ab03b9020e00d801905d2057c1708521097a1a8404182dd04ce0a7410d8a1d033e27c436885ab02ce002426085b10a4605a424e8271255a11a412f804506e20f7224ec3791bce49244c5408385d2057c4f8821b143a006c29084bd0da21b5c17085ab02ce002426085190b620494291816905a22bdc75380c5010608ac50983dc8877288c6d08d9707a236fa1eec3db08490ba62d58009083504961cf854b094212f4350812482cf0024c024125ae12597c2724083810631a467383e71971020e66a8cdf16ce32e43808c6880cb006c4dd40098a421464291801b0032052c0c08183029200244b78065273201849cc81a1038e07240b485b1049212f424e843b024a059c4c58681010501960c18009029200644b781a30342071c0e481ff0a4206040b8814b0a4605a403285b105d234dc1ee42e982e200240d1801b0a4614640c081830b62052400c896f03fe01942d6928b0f2612ac17443dd8e46262c74d83dd262a0c1c3ff94d7005100262d5800887bb1c8cb368e592339002610d85190a4200240a4814321260ec400d8019130a060c0c08171097a16c4030869b07fe15041ee4009803600640a18149212600241d889850a42060c0c08171043612f403083ff07bb0f749b3463780763d62319c2152ef5189e18697be8c4700f40e583608c43006424f8059053906a610a81a8895f09c43c684ae8c2b0ffc223416182c23fb20fac6710e9501d603a881503e9110e00c8442841316cc104460f83220eca300c0e30422083c5bb44139e1e00d4a66422b845655b43004199833230aa115c18b0c020104306860f1ec65904089845f0baa08b4bcc8181030e012c02995810062170432f9209063245c4896902122f641bc8bf81b50456023420980370c29183e300860d0082117c1168175030e183c7ab461582363ff2307c5c10c1e09fc7dc8d390ad6080a307d11d200a1b842429581223118060c58601033306643104601831630aa2edc6010bb5183608584ca8c0309dc1429126812f025404b80fe8bb743b413f90a0847f1d1413840ad847e02b2049c23f0125176611f8f00889f08fc2274443847e110a2dbc23f0b6d175e11f87ec884708fc2114571847e15c2095c23f025514de11f8536880b08fc20242e5847e0b922e6c23f0c45169e11f85a6832708fc0c941f7847e07da165c23f05950efe11f83be829f08fc0a74153847e054a19cc23f06710d7611f835c825308fc09445c5847e347a2d6c23f1545167611f8a248b3708fc30a4599847e31da2c5c23f1ec9073e11f81ce8b0708fc5e6453f847e14fa2b5c23f169d153e11f8ff2824b08fc092454b847e27222a0c23f0a9514ae11f8a64817b08fc05e450d847e2bc227ec23f185113e611f8eba89b708fc75a44cd847e195a257c23f1d8d123e11f8dec890f08fc756446d847e12ba234c23f1889116e11f8b04841308fc1044447847e2b2221ec23f0ecd10a611f8a96884f08fc5294415847e295a1ffc23f14110fd611f8a6a80e708fc03943f1847e26c21f7c23f0b990f7e11f89fa87bb08fc4fb43d9847e21021ddc23f13d10ebe11f89e4806308fc018439f847e27821c0c23f13b10dae11f89ce86d308fc4e34361847e26da1afc23f12850d6611f87f286ab08fc3b84353847e1d7a199c23f0d310c3611f859c861308fc2cd4165847e059216cc23f0b3109c611f839e841708fc1054253847e2aca103d5b904e1081611f88150f1a1fca0b5d4872ff504b61a8920c815f0814b6c40a181420e9439c83091d721c5c9a386ed00321494b72851f273219bc17040a181424d1c1a986ed133e08fc1a99347015e0284ac1801704a604b400f80250dda0f6c28f82ed02be5b9400d80190a4a4e647a483692a9a0ab402d8a4d053a466c01492b51fde34ec0718d4906663592057c0af074a1ce400d84272dca1ce400d801925f6081a057d347061a028439385bf05b202bc050815f2dca4d1c00d82eb26aa206416b8989030e0ef2057c23f05b217b42fa85c10b7e05ac05080e705be148cb729347074a1ce400d80190e8e0bac40c85251312498428f83bb154a4e641aa80291552098c05785c50bae0d6216cd6e505b20b820b5d347061a5b941d2801906be18340b5864f0be2176a1afc3a501424d1c186835f06c2006c680898886c30da4534435f8e72006c00c8429040f))))) (q (q (q (ReplayFast.packedGroup 6 0x16ec74f804f0865099600785e70bc63d1479f86c91e8d090e0078f1900320afc2e68f44844f003c37685930b1e17d41a787250a3e37020efc00f06760cc476c95071e1106ee01c81b71d8a3c6408d83250dca047c48188a510e60bf41d583ad1dda134c7a2801b15763b6401d85e7057e091a0dbc4c5083e00e420b81b7023e23f446783dd001e16542c9804f013610c421984491e7e17e4a5241b78072010c00785910b26163c77d92012b3204b4974944100123a120bfc7692609027e00787690d92110c196408f8a1209c201cc08f1d6600e479c809f1e7e06dc79c86d7001e112400c82ab0bda194c140948d0ec61ec43d98358813f00e479c8eb3055600e479c808f08923acc0bf8e9f08963c9c04f81b789023cb20bfc0391e723acc007808f0da211242ce8f190376006408984bd09860d740b48322815b13bc26c4039801e00e47a285f10f7e05fc34085012d321944056417f80721b447a240ad8f7e0fbc66b4039811e1124759817f00fe13940ef8ed90072179c16081b71d3e48fc05684992d7102b603f8449247e14e41328f27001e089c79f82430db23b8c13880ad0e8618aa113c5ed0da60b6410fc3590c81077e759808f02fe139403f8449001e06dc74f8f552f9e3c2477186d71e7e09fcbe78ee3001e3d54784804128be3b9c044977306323becc098f27113a3cca0dbc00f003211240db8f3f0d861b4c1b485a70b9252920dbc44b0a623c9a0bfc01b011e1124a5b408f9d66003c0478ec5036e05fc10f831b094e10d400c8f2706823d1c7a2845f0a36117474f837f1e7e235c41e887310ba12547848ed90bea001c11381fd1b8e077cb704341836e3acc04781dd043d0c6e18d8eb3036e0d041de84be86833acc04781b7043e16442c7831b0b2a39bc0d195fa86373acc04781b7043e16542c884a5096205a47468f4503ae39c43368e72843f3b1410f84a50966165418d820916a9087e2ca858f043e0c6c61f421f8952163c18d8b57041302e4071417f836e3acc2c9858f02fe08246258b5b095202dc5dd42098b2a164c25984a5187a02dc5d8417f836e16542c8859302fe0824252857f1cd508262c885930b1e3a145ad8581094e3a2434397ef1d0d05fe047817f1e71075e2bf81a3043e075a0dbc08f1d8a3acc00785950b22164c2c7820906823ce40db8c2d186a30cc4eb84ad095612042428f2d1e8a11c42f8948d0f721e3422b43418b5608242c7808f1d8a3acc61a831b836a3c62104c08f0b22163c0048e57034654ea0bfc55103b9023e759817f032a023a0bfceb31e7205fc10482ab890a3d12104c6d1011e3ce42408f2d092e10820bfceb308aa023e793800f063617b410488d710e605fc7a2808f0d923cb4329948d0a021ecc3dc801906b219a4bf387f70932109a104c5950b26026c2168e9f009600fc1b8417f801e17b41a08e9f08c205fc78482511db2179c16082ab04ee1b5c1044341801e1b5c1288ed90582179c155828304f23c24771860924fd0c6e0078f3f0856235c439831b1e8a0d042418e9e86370c6c79f842b011e1164796408f801e234447185950b22023c23784810c8e1ad479c44598da2194c00785f10b26523428087b30f723ce400c8f190376006c22bc4c3097a05a424c846d18610c6e79f842b11a2238c007831b1e5a11641a084571e890d0679f842b11ae21cc2ef83411db20b04155828502fe3c2222ccf3f08562344471831b1e5a235c439800f1d3e11647a28483892a094476c4459801e115e2f88653077a1a1218dc00f0c9a120c2408eed1e8a3ce42f887bf06350dfe215809b1d490d06128800e8573181c22b94a5001d047e372811f09bd0a06329844330190656067800e82f703240b7817b06d5026e2ca85930329003e00781a51e960a0404d82b91d663d1479c84f31d8a5f7c23f8f2c8573026c140800f034a3d2c2c8858f1d663d1479c87a10572247c1a042b9801e3acc7a581a51e8a0a0479c87a1013616442c782b906835f6c2bd42b99e9606947a2800f1d661164491892110e6258c1a0837f05710d067a58821034a3d141408f3908fe3cb43d084590b2a16442c78ec506823c9c24b8e671cca198473443418b2a164c0279537085a10cc79f84490bf216ec912870906821d1c5c58ed888b3026c140800f034a3acc7a28f391d3e11fc2638f2c8137003c04d42b9afc23b6204dc1111d65026604d809908b10a060d28f4505023d2c2d5849d1e321e8c08884a1057e0ae476c8abb1dd912862c8858f1ae216046bc449d87ee0a0220bc0430c310a060078eb280fb044cbe7400f8942003c7a5849d0bca0a042c885930b1e3cb42788f33082e1b7426b890311fa20ac44788cf0a660fac24b8f2709d63b8c03e954b165e3a1477692e90c96579c2de82c729cd01f62998f4b093a13c4007858f00fa377462180b700362eda03ec58f00f914ce24e84850b563ce2278c49d09e2121479c44f189423cb400785910b1e14cc2d58e748943120c24e407d9cfa1e8c78c400f9e96127414084a1001e3ccc2788ec509ca16ac1f5849b247a424a007c5ab0b22163c272853300fa174c2c28587001e50547768e05075a3c62275c5950b2658fa250c4a11e7113962418f2c898316ac29383bb14d11286242849d834a3d12039c507092e11045ad84eb0b6601ca140c449034a3d2c2c9845d08aa) (ReplayFast.packedGroup 6 0x1db4138800f0092080c0e581d1093e1304287820a801f081411a84552b9a20640fb807f011e053c12186d10eda1f24138800f0712147c220850d0956127c4448a0102ee08cc05d9748801f1db41c486d10032092c9cc86132a621a547c1851701a21e442c28091001d090e22a808f09ea01820a7c81903ee18d4aaf87750a9e51c4b0e80612486053a102c6d708aa023c40c823503ee0814ae686d100320e9c030852d0eee4e6430995a3019e1c6c28b8597168610940ec827d2c0508d603f89ba846714ac291821b25be039c22a876d0a3e098409187c90a1a089e444843b084908863638270840b133437a41f78fd21cdc1df41ef8c7a1f020f3c0530945077e138879109f105eeb6687528087010c0bd41db806a5c820dbc56d0ade15e45e140af8a26127c05741af87d61a8c2c3416babbe118c0c5807f0ed217b40c094a5290e48fc044816b0d3a1814303862f040a28dc0c387e512b20c5cb9d835b001201040d7836082df098c04f411b84ba4a0a00fc2d3054d005e37680170e3a007c18a819d2b323424a9d401f834249ec00b871d0b82086c9a08a1d1801005e088811b1d4622540fe89f102221bb41758815023605bc392823510021ed413895db1d46065400b8317003e2b6a016c45f0719007e44a816905c20b74152801f005a0184040838c803f07f4b6b80850719005e00b801f045106561bd861104e6007c1d7416fa7ee56640ee411b82361bb411a82eb1002205408887b503a2576c392827102de0df4181837b0a560dac0308053007a00b20b7c1d10396205430a8061007a57fc6f7411b82221bb439286ed0696046a088c71702221ecc00c816f0cfa256c1f8416f90261c6408887b302de006438b857082df1c4438b811f823e124a09dc0191001047e163813b10c1044607388130e221c5c38c8111023e05bc0ee81fd0f6a225400c801b043654ec4ca84fd033e1d642b88383046605fe315844c82df047c00c87110e2e204c3ac801b029205bc3da827110c23a420b7c21b0032204c3e3844f0cb2076c3c58af725560b820b6c16d05c1044610d875b00321c4438b8813023e10fc1708801066609c418487b503ba50949558110825b0b5c775411f807210fa08dc14b04364ff4976841b27a64bbc1b585d9007a231402b8384822f046c31b411182de2542086d3f71685000e001893c81e734fc13a40c98436175c13540ada44613b419d8424813f03cc04f80a10642318c1c58c5e813f317468b80f307220284689409b82be0a7204cc49f0415024e534848681170c74786840b1c3e2e6ca0589a1125207ac6e740739cbe2eac61a8e191abe20144cb81eb15bd015602a8e5f186a15dc72540559892328c72840398eda01543da878f0f1601fc00c871701a21fa440c871110022d0c0398181012e503420d80a1089a00e4a2c407380321c5c02a80d10e22200403086130f6a3c4c0b4852500fe0fac47597dd25dd01b6554810480ab1c5c00c871110020fba027c7b3012500e6292803d1ea248fc044805525560884a54400f91122ada001c0030572003a001c0031e4d003e0018f27009e026404d800f0b26065479f8ed91e123ce414380391e66141c0458a0b09ce3b8ca008efb06ce327201ccf3f0132026c76c82870bc6013c7848073009e3c2404d8ed900720cbc78c4039801e3b1401c80431e7e026404d8ed9050e163c787886911f6047c77d835100da04b2039c335023613bca39404f8132026c007876d1e7e3b640ca81831e723b140398f33015a240c439804e80e7065422a800f0dd6141c045807309c6007c097937316d2111204cc09b00063a7c7938ed908be02640c0818b11ca3b14784887305323cfa04dc00f2b4600e204cc039021a006401e80990dc65034004862107d5023e08684ce809f3c3c19d8f1880070324796809b0892000c04f8f45001e013c0fb87690bda023c23f8f38811f003c37585ab04061ed43dd85270032023a001c09b089200e400180c51e89000e01c809b080a043406484491e7e3cb42ef800309d63b8c0c58f092f9e044476c400391ae234443988e3000504461428039021a025c00c803d00ae06040168ec5022e0cd4a9081b125690326027809b0192101400d800f03ee1bac3b48da700723424066855f09d10326c078038809f013c799409b809e3ccc01c800f01923a7c04d88d711a221cc471817f1e8a04440018f2d09ee3b640db8eed056a493c79f81bb8ed206f20dbc0390b261f4432f8ee31d9209e443d4003807216542c8864908fe19342378f391dda000c20b8abb1e323b1476c833b04ca06ea047c8f1011d05fe01c800f022217c4368837303cd032601c810d012e00f4064800902fe00e401e810d08be025c06480190b22164c2c78e4b1cbe39541f58e570ae6142c2708f39130a14aa0bfc039007a043422f8097019216442c9858f02d2395472b84c30b0213843c6939d03de0aba027c04f036e3b12027c04f0072165426c890311fa215c46784eb1dc6089c0bf81df1e7e0434a9b8e9e844f112422e845f06fd077e2758ee30b2a164c0bf8f3f2a6e17f474f843303165f3c0008f09066a3b620bfc00f0bda05fa0ddc243048d013e0db8ec5001e00e42778f391e3206ec77d86ed03be16ac08d85950b26006c1138ed90486099401d82470c6e21a40d88821119a23ec04c84df281a)) (q (ReplayFast.packedGroup 6 0x71c0cd4003801205541d08ddb197e2b84572801b1742000c055801f089207ec12d8389029618a40588171000e0c6403a81b10392191c32a886710ae04e40df41c995ee0eea0cdc4490335071e2ec85d107d902ae00481550742376c65f82571b0a052c3148df100362e84224838900ea086c36d82f7015617640cdc1fb03163ed2055c0ed0155000e00481550742376c65f82571b0a09541c4801b1742052c31480b102e237c403a8f11089a000c055c0ab1c4102c6058823b01ee27341474197915a21340cd41718c5208f41478171110502ae17b87830156065c0cdc0f7015222520cbc849108a21fc458828f07660ac41db40ab83d20784aec9503259d000e004815504aa0e846ed8cbf04ae36147888e2102961cbc3148ae51be2099c1c480ab032e066c12c8e2f0f0a1a4c2af96cd000502ae0048155197e0e846ed8df10036095422681ff029618a43978ba1000e0e2403a821b0156201cb06875102f638d43fe86f90486075422d81f90293342418b40ab92e625d44b688bd109a221422880f7051e02ac15e836d0f0a05220aac14b07420e2400d880902aa2d8c5c786292c1a25cc0b8c8bd2ccd055605c814e82970e9c004801b0682052c5d1807102aa15645d14155801238dc00d8ba304321a2c49694390b4609f42af82050aa638a20a5c3410712052c03893851781052e1c493851782382410a83cd080e231c42685588293212445a939101ed050e17a81552bb103ce790862901bd01d60a1814902e201d435989f08193289c15982b505824052043d3f524d501d60b8821b0286052403a86b3041501d60e480750306052c00483db0192027c04391728193068c0e381c900ea060c0d2817102965e840a181490012098c06485d12a9a09d44d1831a80eb060c0d2817102965e840a181490012086c00d801905c20bac1d889510d420cd440a820b0d1e073c00e959703461f2415784d5046a044403a823f05aa1134131805711763a3c0798c988433086410b8ba28197002427f40b3800e011403080b301960d3c7b58f0726120a248089029203a19dcaf740b3800e0184783804501960d3c1288f6b051240a405992f50781032e022800705c201843508f07207e3dac3a486170bc20184357828906822064534898910622b1c2da8945129a40f4808902906ea1b3a04ac2c30c15011603f80450196025478989bb2bfe092c003926d05c211342df84bb03e609ca13ec81118b50656378827c829b1f840ca412b8fbe04aa04ec4630299007e04e801e86fb069400b411382265e62094c1ff02510c8e03f8322854b117415242018a5608021b9c0191b150dc60d8845286cf01a430d422f845e108a19cc1ff06710cf60d185ac82571fac09542e784f60b9a13fc4cd0679094e0af83c68463166412941f384621e4a094c1f3025100ae368802a84ef41bc13b828504fe414213bd05b04ee418a1aed49b273201821acc20916fe02fc5ac434199860d7467f880f06b233ec1a0816917b608441b8840d118e0dcc2a8899b06cd0dce1b8835919f60d040b48bdb19ca15d48cb437186b233ec1a0816917b6330c1f28c7286830d741ac8cfb00120d021aec35919f60d740048bda86bb31cc6618ce50aea01fc1ae8d0316da0d6467d83710956336a1b8c0b507ca0d6467d870105fa4d5c67a8465196215f435d435d80fe2db410a8e3b118e02d41f2857910bd0d661ac8bdb18e615bc2058cc286b3330c63983591a060f9c1ae42d585aa0ab43c5827086cf006c5b6435da62215a46724359998631cc00d82eb144232c41a8c6d106690d066818bdb003633fc6618c9116d90cd6a0a807f002e3a82185c07f06163a8400b9414821b4ff420d810d08990cc61128e1d07c230e2197c5ab1e6d0cb64798cb719350ace82582b3229500de0c08c211fea00dc82c432b8d421a7434f8bcb2d710c8e350869f2cbd0c860d28b2c863f355403f8b768637469486682c1205905ae0c58d82829b05ac0a6431385a2098a188d0752db60cd418f90b4837f41d40df909083cf01640f34309814a2da2104c0b704110c165c480b917090c0e338831d18490bf610a80d90dde4ea215cc03b2c29087e195821e83bf1dbc3ae81de855700ec4bc8078854b0cac320412f825e59ea14cc30f156a0c4a140ce2719fa15cc670427d86f60c4213ac319132109ae52c95ec84cb16bc1ca8264816702ccafb960284cf0ff41fc83fb1ba509965b68ba307222e4a027c01904ca3ae4027853484cb0064365889284c304443e442438d82247211ac1a527f908ce3da87bb04e108167188a211c0d013e4b3867d0cfe172c0278e9283ef320cadd8c8c839b29a44c4414f859a08da01ccdd91d6d003e03f80cd0012149401c807f001e0fac091814f0f960b820a7c7611032136c182849b077500e603f860d1376018435486d7029e00e40e68f4900fe183403089bb014209ca0e6c6d700fe0334004852500fe00641d38de9029e1d6400780cd05c20734783871b2b46206468489bb07d623ac3e5814703be13e41348a14839b00646f48061079249220a7c07f13762064049860d00c102ee1f5923f0012503204cc2670745023e40586328093202430e400f88aa01fc0078179009207340e3818300c24e64be1850f013101262a3800f80fe342410286d1103208d422a95cd011e053c12581f70486) (q (ReplayFast.packedGroup 6 0x1b5c08888130da254bc0b483eb009e022c363800f02aa184c19c8b2682ab172420e849f00ea0fb4226408b85c2204c368816901160444a97833304360fac3638155014209b4b17856a82ab03b435583c32c3a082a045c1110a69013e088804e80e7061402a80731942022cadd8c1e82a307fc98b414b80ea054209ec13d07bd050e73d839d19c104f618783230b8904e6129945882631474273412f8f5a0a141418f6e825b001c10e8013199504ae3c08410824f15e44cd4125ac02264a086c07527a5040ea10832c818b01bc06281690aa2040c670855501ee337a081c06f018a05a42a885670ab633cc07bc1a301e701d417740c580de0024140406f80de29e45e8857919cd01be63c80c50aea338400d80c50aea158c2908cdf01e62d9c6648cb919c602dc29183410552146466e83d50e5a0aec1c98399190e383c6548191079e4e3c9bd88c7117e1f5c03788b105f60eca079ccb916ce148c1a084ab1016335406c899718d1031663c8bd717a2156c5ea801b15ae0b3a058c58701c631bc109855118c6204498895bb079e4d2c135809f18c224a470788e91e9e189400d86630a3e190c24584652ff902ae401865d28210276199878f0fca1a745e940438036010a040c009197e00246a9809d1c6e0204054801b174202ac70c862900e203dc424887f016206f406280f3051e463407ac2bf22e103ce00d8009013a38dc055808105d61b6436380c5016206f4022807504360e6c5608da31426188c2f984b70bb605ac08687a71c7102c600d80091742020405480ab1c3201c407b884910fe027471b86291aa60e24001828f0472368a055c01b0526020400d82eb091a02ac004808100360bac02286d7091a0b846a9809d0c1a086c00480b1077628740308ac11e0e2aa2058c15d025902ae0408009008a38846a981a303964a2c7179223084a119c15f8a8723bd027600d80090a4a130c0078081801202ac6d18081013a0d2c07980031c31027603a81fd25be145400480b11c6e01d4a9d81fd0156368c96f802b010202740d18cbf1c32149c314918315820e3403b826f2fd62c5c6a940b180ea54ec00481a303ba154410d93230a3e028461740818012389403a81fd112a02ac6d18cbf2a76068c10d932303f204c405892df06c60104114808100ae0e3469385d919de049c36286d50bde087a058c0752a7600240558da3016238e47128cbf03ba154410d9323000e0e841d380271c6e172c2e186fd0316002471b81a300362e84617851d1c32190403886291fc502c60048e2500ea02ac6d181dd00362e8407a81f90d6202c446d40f580ea00240ee80ab1b4632fc00d8ba10e320df471b80f31c32059c03886291fa6062c115807d06b503ce03a8895001202ac6d1953b033e068c0ee855104364c8c28e8c2f0742284c5658f7d010a020430883f48157002400d8ba1015602c605c8d52815701d4a9d821b0012006c99180ab07ae40a2055ce250632067c0d1942b112a0774055812f08062a4c4ac812b073e17442e1873b07e60fc434240ab83ba0c6446d87bf06fa04440558dc708f502ae8148ecf064a0d5a037c911109a140c0f68f2a809315e4b0983e9180900860b18fd0803f2da4139400387420e9c1c480090036000c79080f3003e00845be8b7f167e2dca010d3851aee14a4699401f96ee34b40928d5680070e841d3838900ea002410d801b00064f4c2a8801f00422d8c5d08b8f174618a437d8973125e55f2010c01f00ea086c00193d30aa24c8c054801b03420e841d38389001200840248ddb0e5e32fc0388629071203dc424896d100e05ec71a8ad70615012640482370092053c49580d300e224344b6835f192e5834225810280430d0471b807104320b342d1401f80ea086c00193d30aa24c8c05481a107420e9c1c48009003656ec00f8021068201c403780d31b1e201474a815d24f501be00181a10775008610a807504364f4c2a895bb264602a40d080092a26231c4268021193e01c40d480f50e5a034c1af8de480430854a8988c312da22ac40587290df207e417695d903da18ca00fcbc116d62e444058629004225a44ba88a91192173c2078bc303c6595496c400387420e24004801b0296000c405801f00de230c4b6938516d62e44314802080df49a420483cd172d007e001814b07420e2410a9513117e22c4461896d270a01d4004801f0e5e1ca40d486f90a9a0f34670968d19fa157c0fc96af19e5007e10a9513117e22c4463884d118621fc9c28dd5193e0f34314807103521e5c14780f70faa4e4a001c14b07420e9c00383890036000c00f8c9700e22e3a00fc01b001201d4397801f16c62e845ca89a90c5201bc404962b2c1a078c0f0897312d225ac49788a9116222442d0814306de57642a8825504f20bdc0558a7d174a155c3c091f7076a02a414a8675058902ae03a801b05d620541218aa1046a106c0ee81a70899007e397844900ea002410d8071197e2024a1c8b8d042e24ac09e896d0e9e1be465c961f198a157c40a824308b607e465e80270bb2154c05480d30f9d000e0a583a1000e0e2403a80090436006c0aa8cbf1742376c314872f00060a34441887d11022134454897101ee5bf43a8817b01520bb437c96df004d000e0a58009074205546ed8cbf0c5237c400d8ba1071201d410d825500060bd40a18197089a) (ReplayFast.packedGroup 6 0xb451e40bb815e010422f80bb1e9e01040378017208102ee0378041015e085c00b806701be4e1405d8809046e14144ea95b3125a352c34586ab01f6035c68540bb896a037c9c28d2d0b8e06f2057c45f0061010622f8036802f006402b82e105ae05d414e8041007a03fc0b6806f03ba067c368807f06b60d8c00b8af2812f40840da9170811706040c3807d008201fca7992cb24820d84029808b00fe113409481f8806302ec037838d0061022e2ea8f572596007402985c113aa0ab422640318dae00c404b86d1015e010413182e105a600fc04580c901fd02be0c086d700621b4404b80af04c6022c064822c815f0604a7980bb00fe1754965805303f21134094822c812f025c05d806f0719025e03f8097247e503204bc0ef008a01fc0bc80a9011601bc0338097015e059c0078a431706053c11240af80fe342414c409781de011403f817906b60d8c37680970fd250740a44097801e01fc0bc804506c60d6c077806f00fe1b4400b821b007a00645b4885902ea025c293962d015e0592077c03d00fe57fa064c4d102520d6a05dc0571ea201fc05d805705a248fcaa740bb8da201f4131408b93860c840458041241e53cc03f923f049e17041568181045a0ee40fc408b8da20a4201bc6d7006301bc40c800f00fe048c1f586d1030205d428f8187006e126c07f8031046209fc3f487590e6a1ccc44481ef0c7216240458fc5020640e2045c0a1103201fc07392c502fd00c61f5849b092e00c42b581af0116550201bc00f0e8e1b4435781e71f6659042ea803721be3a5c14281ab0bf20d743e5935503f501be40d86d100fe12ac25885ab0012148c28c821901de1a8428680bb247e2b8c015825f03fe03e49138479043a191cbdf802f00823ee40a5816f1d4e0c643ce80c900de0a1431483591fe9032636886af0192436c0df91ca81df12ac368807f0236014c0778b9d05d2097a08dc4ab10361b4403f80ff043a004c01e825f244e28d408d844c843b03fc2558175001216cc03f80190da2162c12f92271dba015c226421980fe02220a5c07f096248fc25580bb0da2148c0a5818104be11e42e08f5706c5052e965807f096212ac05d86d1043a052c0b7865f04bd052e96584b1095601fc05d80890432489c19084b90296292a10ec07f247e0024a06890a84331b44b20420b9aa62df44a98d6881370b5c04d41bd98c64e9c637419b96c64c445b54135837a371c117412b816e2572005c3a12f2608541c4951311822584461896d114e0d9457f8afd199a36b41f1819b25821dfc095800b0efa1dec2ef861f0b7a228409a82391abd04d61a28343026a0bfa0cdc3a11b5a0f8c40583890aa201540cd80750436068c8fb8a1d0152034c319419b8336392c2ae8e5683371bfc16d93d51c91051607c8438822b5964b8740f980fe377c1c48cd102be03e40a292432c721d0cb12819b0012284c248807d0be6082c1ce81151dea0df4b6a420b99a2002410583891cba4e241e897012daa08cc731419b81f2377c6688389028a589428c820b043a0f3c0cd839d022905160a285268417329c1ce8dfe828b01fc07c820b1bbe057c66886d10712088c00484ab1036087405b8219052e01840a285470406097c01092270656150406d932b1bae3ee41448341194e0314623421d979e0e7461c421980fe082c05b84ab01760024101903900de15d41ce8e4e81f3377c668807f07122e6c07c80090956307c05b81070176002460f8e130406596a083c07f1736002460f80b7095638440fe895d108e216c28c881b0446057c3688297026605142a38e1300c2080c12f85750656041c0c7854081f3377c1c4821d01f24e642a4806081f301fc5cd8e19042e18c470e85a9125a1a2c49488e91bbe334410c869f01f2307c5098067029e02e46a440f9842e02dc2b780f901a6128c2328488843b377c66883892c4a37ac70c863100fe2e6c7098567043a307c5098067240e352210ece811a910866708807f1736036410b815f071216a4ad9892d00ce1a2c0bd80f9150235220cdc19b1c9d082e5b2839d1759081603a91f683fb083c10a8c1e83f717f42ff911283ef48bc012853e8357178c63e4167862206ac837833b064a42ca096c167094e222416b812d1f4e0eea0b3c1a5111216ac16882d702ce14c40fb973b07761fa4585954083ef062c00781f682cf222436c82d70b56059c3e5820283ef06941c483a5074e297c6ec82631e41059e0c588890aa201fc0d283890c264a3cb0d81f9164a14ac038412d831622242d5844908aa22242a881a500fe0e2416882d702ce001c125812d11b60fcc1824167854622240d285e107125d146ec81db1e42059c4a48873048a0c649b7809082cf01fc35781a529f618b451485f902ce03320f1c1e30045058e0b18a6e83eb0b7c0d083da83db1d241a040f181e23eca0f4c5df0b7214f20f1c44903c21b5c2f541e1834a3d8a015c02b1ec507562258412825f04bc79141cf933624220e4c217038f3bdc6ab41bf8bce37ea0dec7bb0e4506a615c9058834f5bd40fa8d448337397470e8dff264e30e20cbd3fd0665061600c889705b105ee03a92de82e301d44ca404380ea010a0b3d61b0a55058e061878f05bd055602782ea8117013c9618260809f0444368804f0f9101c67688ecf0d2e2cf419f8419170a01c40fb404f8436)))) (q (q (ReplayFast.packedGroup 6 0x1aa03bc02b0da23d8a035c07f0c0206ec37c802b046616ac058872b01be04bca8a8fac80d320540dd802b04a253cca448061002601a422387b503ba01ac0718f4f0c7d01ae36880611e0e00ac03f8b2d04ca144405a807280d30d3c03f80190da206eca7980611e0e4c2412882e10df200ac1348077053e0ccc0cb872b0aa216ac5ff8995041a01a4596807300d60d62039c6d101664134599919880d72d1c10480bf073a2d42034c06901be54540e38d5280d300ac03f834d01c61b4403f83710166069a027c815094e12ba026c39707320d02015cf13005600be0b98016805700ac01781cb009a05741dd404d805e072c022807f00560b84350800f00921b5c40a86d1071205a4054844d1e22034c1f58455009e1be428e804d1fe2037c04781c901010136368804c809f17dc1b9404985ae0eea015c02f00fe26ec02288150da205a40e581d303a20cd4030802b0dae003c024805517fe111c26880a5160101267b88bbe805f1b4415781970f1a49d40178f13002e021c7b3402f80fe033436897170f921b5c0b982af0f1e065cabb807f1a1201d41be8169027e0e243c69275102a0f6401781d9015a3742017c8d302d206c418c81d91e42488c27681170c6e5d4408c828722d5002e00d800b005e12ac5cd8e1100920e840378106809303240048c1f016e2574423885b1b3e384c2ba81370366070a017c02f014203e2017c00b00362e6c0648e190092015405083a11c3a367c0178e152c121c0c709402f8016352402480550742367c050804f1bd60f4c70e863100362e6c0648e1900d610540d18e170f0e00bc05d8e1e805f002c0d18e170f0e067c0ce818f0e8601541d08d9f07a632d411c801b173603245688acd102a047436389e30a860954103815b0bba00bc05c8555240e1f3c9a5946100d20354495892708d621fc458828b0766187c17982f125fd01ae17080ed07d5013e6cf8d490da20cd452080ae8093002c00d8e19183e0c0c024868b125a002cab28e128093002c60f801b0092019c70c8b9b016e19ac0f580a10c62581cb758133009e0e840d9404fa5ea006c03981150365012600d8993173500b6368809d070d002e00580490712006c1d283a1005a013c5a98bad170e08441f08519174e2ea438180fa809f00b4255804907420e940058389042a013c28c81231016046c1988158809f085401684ab00920e841d2800b0712006c1718407118e213408d880b0216013c28c94570251013e0938bfc805b01241d2802d074236b4725802d0016006c5d58e5d00920e2461a842f118e21340a488c3114e0f846668703026e0d141439776801701241c4802d0da2006c1d283a1001201d472e8dad199a2eac10a9513118e22fc46e88b1009e1a7c0058e5f102a0cd436b8dfd0796392c0f28e550e8609c43c68e570ab6499ca0b852f05da119426280c102a636f409680cf031653546b9400b80120e9472e801b17561e740058e4a809f00241f5404980aa04ac3a380f9101601ac016801b275e04e417682152a2622fc458804f186a012472180d9132e357a024c2150d3e02dc31981eb0092397c40a87e504e237f43bc83cf0c1d013e255804e8293264c61a412b80aa00b405086d101f204ac72e413980aa1b445d5812b80de379c2d585471ec501ae02a87390e8601ac255852680ab057c02a406b8e72013e07c83eb00de379c2a385ab03c100b69c2802d00360e2407c804f0dae1ce42969013070e4e22016c02d02be4e141c48055802e05ea016c02d0b3e03e402a95ba805b01ac007801b1022042c9dd859f005a28ac0958397268e2ff41808327271100b61c48075005a2652095ca2b07223032035c00f0b3e56ec2a8812b00d656ea085c10b175d04ae10280548247002410a80f9081e231c426811b024604a6720812b1861048e10a840f118e1b44a1686f90cc23a8460b88dd109a048c6168c332782304a091c215025602dcb868df8823730e40958e448217042c669811b07120e5c1c880371b66378429196dd1426040c72f83272621046e10a840f118e213408d84ab0012391c0958c3a8217042c07c800902374e1472f410b9876042c2ba8e508217085407c840f118e30ec533899a81f71cb46c040ef8bc6177c86840d78da2371c58540c9842e07f40048e18815f387c70e807f173603e405740bb9dde5bb49ed40af9c320b6c709409b80d6395c725855d1cbd021e1c4807525dd021615f82bd207901f60b182de80d7306c50f402988921d5c0144059821605e2015c3ff01f9005e10d8075002e06841a9845f1ea24c8a00bc02b00de117c1f5869f006e01fc0448075002e1b6436b83811efa01642ea819902ce01aa02cc02d00ea1a7c10d801700de006402c81e706a6054413f833d0456170432d85090ae23732015c06f08be0fac03f802d0be600ac2a8807d0d3e02240188075002e1b641c08167171100b6020802d08be086c03a807f080100b610d801700fe00b4042813926aa172c18a8193094e0222042c02d00ae005c00c84d1010e021404d4087802e00c404f402d802e01fc268815f010e117c0444017815e010400b806f005a117c05d838d1f8102ee0378041002e02bc016845f1aee354c405807f16fa1b44033820b2f4605d406980d7099627c4688964103c213ec355402d80fe02bc02080bb0d5e0c7c00b806f270a) (q (ReplayFast.packedGroup 6 0x3ca4b96b925021dac2e092b10db20b2c01c400f808a000c004802b0306106c2c28177001e0ea40c4836b00c607fc22a84a70da204fc36386d902ba17dc083811d05ae04a2036c00913e2366420d97fd0b09018e015800f0e450116007806107ee0b840f9806300ca129c03086c70db20fdc022802b04e6111c2df876b00da134403a846906c501b6030806300ca03f42588fbb0dae011436890bf021e0a1c054406380c21b5c36c83f7008a1b4403684ab0b56018c170806505a202ac07c800b088e1dac7b340ab8da2008c80b805480db018436b83f7008a1b4417082d100da03e402a80ab202d015602a8f4e8157018417080ab07ed01b603082e105a21b5c1fb804500da008c055c1f3106101b6368806c810b437c0428b3c814f088c0534087800605ea041c0e30962029404181230156073c6a9405daf86017416e40598b563282028cfbb0992031c7dd8087204200f406590bf23060164089906f22f600ec778910300a20b9c1638493002e1a0a043c0d31f76031c065808701c6005c21c4087b01e060404340d3834a47e2065c1a5217e03d48c240c79f76117c04440a782be029c0c6402180420a240f040bd8206163464c40a7830601fa04dc377220613748c182a122f501fe2d58523265601fc2918145013501fe0d2807f03020cbc03f85190492097a04dc07f03c101ae05e861515ba287202dc18b00dd01061f5805b102a00ac22f80610da24bd46e38041131611e423a832b03ed010622f87b525ea134440a802b00c21b44363806b06f60f14020405b83024a84391862f00b612c428c937d088a0944030802b0da209cc94182d102de008c005405b80c205f49508723102a18bc02092830d420b4416b87e5032a4c22020c7230082370c015862f03760694061805b03024a8474780611f0e0c4c941405b8e4601040618dc3005618bc6e381bb034a026c6c18e8f1812016c4c3818706d213f4053409b9b86069471f8f8702ce098c17c9582808300ac00b8170805b149401688130a46052404d402d8a4604043888717027600ac36888130eb200b4255806a805b1c4438b813b07de01043b681850e32044429280612b721e343ac802b0da2032c06393c5005a2e62053c26302ce029a020c76d008210fa065c7110e2e032c09d811e81971ed41f7409782d65d22031c063012d02d63f8814c815b01d4a9d40a9834a2efa050cbff00c1024e40c80928137069444c4091834a2c92040c28703a9009e1d081a5043601d421c81f9004e0cd40158815123a50ac1d74027812201d40fc8131074e0e84003809b0712009c05080811bb20d0464b80e12d4e3312050c09b004e0284054809100ea07e4098851d074e001c1c480092b7637641a08ceb1d6233f2054c027012201d40fc81310aa22222050c09100ea07e4176851d074e0e841c48009014256ec2a881c50235028605a80bf014202b4b5d92312799009e21c817700ea07e41d383a1000e0e24004821b0db21b1c6f1814b06aa5b3401382010152034c20d808f0aa21f3c040409b88ba000c7b940918196000e04d855100ea0e24004821b00060e940738819074e052409e800f2a7622540d186d703161db428f839f00721b1c21492ad049900e60488039071d000e004809b0006072c1f582e101da0eea001c0d7000600240d280070742026c2a883890dae328462c818b1641035e9bf80d700120fac086809b093e14aa086c18b00ea035c00483eb013615441c481a5019e125c03840d7875200241f5869f013601d4086953b112a0544251865b01ae5502086c15f00120fac04d81c10a55026e03a81dd0056002404d40f38db2088204dc6d702c6000c10d810d1506001c1c480f30346062c164809b1ae5058e0b181f501e5058e0c5807503ba01148cc80f3034241d41c48fc321961b6436382872b2e0ca476141238d5e037c091831e8273084c10780de814b03ac33880a50271056e16a82a68247048c9384159850e493c9b581e8814b0854052415583b606a20a9c00b0751006e00d819a8297006c2b24071803601c20a4c01b02a9051e00d83588273006c18140198032077a09bc01b195504ce00d8642825b00640a3412b80361132094c01b05c9049e00d8b848247006c0db411d8032166a08dc01b1389046600d879a822f006c5a3411580363eb2085c01b1fe1042600d923e820f006408440fb803211f2075c01b0639038600d8b6281bf006c5be40d580362dda068c01b16fd033600d8b728193006c5b740c180362dea05fc01b178102ee00d8b64816f006c5bc40b580362eea057c01b16d502b600d8b90814b006c5ab40a180362f0a04ed19905123f0a04bd3352f8610dc075408b95b21a342b040898316022c21c4087812e41ba03fc01b00ea033203bc73701c101ae11984af131501a6034806b0da220543e4802b0b5629c444c406b83020d8c22f808a80d31b4448e802b102a01fc38e81bb05c201a4035801700de117c0c0852702ea00c4044835b01c601dc3da823301621d0c3158f4f012e09da03bc81500321b44157819726662aac1038c95201101ae03486d1005601ac1318f0700c101ae00c86d10e3a0b840358f4f00ee0abc0cb8f4101a101de015806b14e2038c7a780690da224740dd807f046616ac05880611d1e04bc783837b26120dc2035c0690da22474015807714e2) (ReplayFast.packedGroup 6 0x3043338019019205041d080cc8013003400e80091ab50076170801987d6001400b922700021b44350801908f2172432d805d0c4e0cba00cc6a107d6001491380010da200540128a0d0dae5f0c197400987d6206c913800d08ca31940058d2f0282343400c80092ede11dc00e84468013352400086d1068e0bf400481f080330fac91386d70d4200346328005001e007c000812b248e19cc47b863b01d207c409681d6802f005c292800d096200640628c6f0cce319c1a080d910121f3c09980551e41006600b802f003e1b5c030832b0962003c91380210db24eb47d3806b003205f401580bc805f117c00b402b86b64b2405a804e802f0fac291800500c25f0c1f5881b0dae000436880a7044601fc97a8615065e0514019400f801a027c00b802b003e003a00bc45f002e003404f40178a4a007c006802b002e1b5c01a872b1f7612c400080e3027200bc0978137028e20242d4892b12da3db43a94035805600040798033a75a0782017c0010162078200bc6d7001a007c01580170da2234c00483eb0892115404f8fbb217e026c0bd402ba44e0004368802b05c21a8492385c90cb600bc258800500ba189c19784db02a500be17086a1244e00ac923865b001a03cc3f082dd01ca11dc0ff8389003e1b5c017803307522bd479080c3012d00ce91382e10d4200ac923865b05ba07fc006802f07d60e24368843d00fa00b40718473010500be00080ac80570cac00f800d0da200ac1d488310e8e206401780a301b614ec2a281ad2516123c291979d061a18ac06180e308e61ada017c04905c100ae17082d706f203cc51a83ba803f007c0038b228043000436880211f71007e00f95e9242a17bc03080150656182407d82a4803f2c74913800d00021b4400f83eb04060d1c00086d11731007e0188b1d1646000400f820500021b447dc802103c204cc059401f80621b642588b23275a00642c6802d00d10066030825d002301d410d80a0801b0004368801f04c6004440c800d0062018400c832b14be48b46e181cc803300440068061065600640158015003a5224049402b801a0044030832b00320b84000801f10320c840179489049e026499d85c12c5e11e42538087005500be006801100c20cac00c8819003e00041908013008e121c29c81dd0055006630492150bde005400c4011803e0034008800106421b5c017803188be0012017c6d10002098c0b8802a8023007c000800d06421b44131824d259648b490780610b8200542f484791652129c07c400d803e00043688263003e0004368800d000e0044126920f0b82005423c84a7092e126c594800b14be04aa015c0010da201cc08b809d056e0b0c7d782892299007e91384a7258a552c0d6849b0fa20eec002806080370384add80ae801f001400086d11f7642fcb2081e109f6154436b81e32306408414380bb01720162002c067031601440c5806f006e00c400780051aa6019c6ab80d5022a053a002c067001e062c0378031006e001400d839d003d006e408806f014a019c07180d10ade0492002c18b006e01bc0078005007e022400d8ac1009a00ac1ce8c8d254e5cda015c225254e2c4a00dc18b00de00dc560804d001e0294002803f0112019c00d822518a202fc08c92a71c1206449ac85750285006e052839d1016031400d8bd719b21032013c0010da2037200fc3410266199c0a78c6e800b490402d83eb000a014c00f834901fd007e920805300ae04aa002c69f03cd0006000803d000a0424a72802f0001003e0018016800b117c000c6d7008a00e4022800f07420e9c003802b0da2129c25880010066007caa0858d0776009c5b48ea715aa4a047cd974d050e001200fc4b10056012c00f4033896200cc0228043001e001c18c802b0da200d47f08f7f1f260afc2f3803b048e21c442a805f00c6040c7ee4063808a003c01a80431efe001c7c9803b0da23f842f3831900660afc123887110aa017c258802b0b19017e0038f9300760c640d8802705360d2c7da4035800212c4022800f07420e9c015803504f6012c00f95410b1a0eec0138b6915aa3e7a00fc001008a003c003801f1f21012e2a8810301ee022a01ac045001e001c7c740018066011400783a1000e0c6400080351f1e12c422a8449008a010c01586af0bc6012c01d8edf126221ac412828129f618b47ec8fa10bf2017a025c5e30da21abc7bd8f8129f60afc9b58240806b3f4c000c4b108aa112401980450086003c003800121ba0c6401586d1006a012c92a883710d65d54122404ba11a476415f85e7055652d41b381b1037216348eb400189621154022800f074e0d04224803300860e8418c83890da21abc03180350bc602044988edf10e221ac42a883b104a01e403d862d009617e42fd82732242418415f800106ce056407583e90b4a32fa031c045001e010c003815508aa1124022800f000e435436886af29fe20f44a488d329f500ce0078319008a001c7e191990d5e018c22486d101de010c83a803300da055c22a801f221a020484c401f808a003c1d083a700560fdc032801f004d01b6022800f000e46647e182872195018e022803980060fda007c3f7008a05dc0c1806300561b4400184a70a3a01b400783bb0a564a2c0d18537044d003e0158045030605dc00184a70a3a01b4004818906d6018c1c4841b0aa2))) (q (ReplayFast.packedGroup 4 0x14368800100160034042400b8016003600086d1000a262c2d580090316000c00386c7026a36e41c4818300e1002e00286d1000200240c5898b0b561b5c1c480f11e41000e29280090ec2148c00280010da20fac079800303820cdc1dd4009800a00043689641000a0024006828900160004368800f0d2e1d242928340801f001401880010da2262c030800b0962129c2928309002216340348040801b001400086d10019002e00280010da2002c006c6d71f65002e00080050da2262c01880610012185c144820304da002c2258027019e4e6434b807703d90026018800500021b4476840058dae002400784a7000a00340308017003200a43688a8b00022b1c01180610d5e0b843e8809f058e5f1418c864b011a57944bb88872c8e252cbe8830704a22ab40b880948033002425384ab001a041400484a70956003c002800101f205c40168a2b0b1a008200bc4970011003e00484ab094e00340078d5f002e000c090400f8012129c36b8497000a00045638009094e12ac0068389001d005e1c48ca0801f000c104810a8013005c007800d000200242588019003a15442b780e325162bba00cc3a70712037c6b48d771aa6036400c808e803b0e9c1c495bb1a9603546ab80d910121f3c00cc209251602b2004c017001e00342328009016e) (q (ReplayFast.packedGroup 2 0x3c40038135242e3c945c4400b8006002c0049217000e483c00a8013000a00043688ecf13161b1c09a86970b561b646dc8389167a0244579833f06a214d40ad8127017219da005c6d70da2234c00080050012062c078800b08923b444c585ab1f6636e41c486af05c2006c16380b910ea098c16881608017) (ReplayFast.packedGroup 0 0x10e4368800500022cf4005898b0b5600240c586c71b72000c36b83891e42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36821 : (runProg 6 (evenMask 217) (s36821,get4 s36821 0) p36821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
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
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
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
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h76 h84 h86 h88 h94 h96 h98 h102 h104 h106 h108
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36821 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3266 63),Z6920,(R u1 Z3 1)⟩,⟨(R u79 Z749 79),(R Z4202 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5110,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),Z5671,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3512,(R (R Z7129 u34 34) u98 98),(R u76 Z176 76)⟩,⟨Z980,Z4368,Z980,Z980⟩,⟨(R u38 Z1933 38),(R Z5223 u84 84),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2800 u102 102),(R Z5851 u106 106),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u88 Z382 88),Z3704,(R Z7332 u94 94),(R u88 Z382 88)⟩,⟨Z1262,Z4576,Z1262,Z1262⟩,⟨Z2204,(R Z5311 u84 84),Z2204,Z2204⟩,⟨Z2979,Z6436,Z2979,Z2979⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z3878,(R (R Z7648 u34 34) u98 98),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1389,(R Z4798 u86 86),Z1389,Z1389⟩,⟨Z2384,Z5419,Z2384,Z2384⟩,⟨(R u63 Z3128 63),Z6746,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3318,(R (R Z6972 u34 34) u98 98),(R u65 Z26 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4246 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1770,(R (R Z5141 u96 96) u106 106),Z1770,Z1770⟩,⟨Z2661,(R Z5728 u96 96),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z237 65),Z3559,Z7186,(R u65 Z237 65)⟩,⟨Z1063,(R Z4444 u106 106),Z1063,Z1063⟩,⟨(R u104 Z2013 104),(R Z5244 u84 84),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2841 127),(R (R Z5992 u34 34) u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3747,Z7368,(R u65 Z434 65)⟩,⟨Z1292,(R Z4668 u106 106),Z1292,Z1292⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z5335 u86 86),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3013,(R Z6528 u94 94),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z647 79),Z4000,(R Z7709 u94 94),(R u79 Z647 79)⟩,⟨(R u76 Z1423 76),(R Z4855 u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z5535 u96 96) u106 106),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3194,Z6770,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3373,Z7007,(R u65 Z64 65)⟩,⟨Z886,(R Z4276 u86 86),Z886,Z886⟩,⟨Z1813,(R Z5173 u106 106),Z1813,Z1813⟩,⟨(R Z2697 u84 84),Z5762,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z268,Z3615,Z7229,Z268⟩,⟨Z1095,Z4500,Z1095,Z1095⟩,⟨(R u104 Z2081 104),(R (R Z5265 u84 84) u96 96),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u88 Z2889 88),(R Z6128 u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z485 u12 12),Z3793,(R (R Z7450 u34 34) u98 98),(R Z485 u12 12)⟩,⟨Z1308,Z4724,Z1308,Z1308⟩,⟨Z2339,(R Z5359 u86 86),Z2339,Z2339⟩,⟨(R u127 Z3062 127),(R (R Z6560 u34 34) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z695,(R Z4122 u84 84),(R (R Z7755 u34 34) u98 98),Z695⟩,⟨(R Z1494 u94 94),Z4899,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2526 113),Z5573,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3224,Z6827,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3458,Z7059,(R u65 Z129 65)⟩,⟨Z938,(R Z4311 u86 86),Z938,Z938⟩,⟨(R u104 Z1863 104),(R (R Z5196 u84 84) u86 86),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2750,Z5787,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z334 79),Z3661,(R (R Z7256 u34 34) u98 98),(R u79 Z334 79)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4537 u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2122,(R (R Z5294 u84 84) u106 106),Z2122,Z2122⟩,⟨(R u49 Z2927 49),(R (R Z6254 u34 34) u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3847,(R (R Z7591 u34 34) u98 98),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1339 u94 94),(R Z4771 u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u38 Z2356 38),(R Z5379 u86 86),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u108 Z3107 108),Z6714,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z726 15),Z4168,Z7840,(R u15 Z726 15)⟩,⟨Z1512,(R Z5075 u86 86),Z1512,Z1512⟩,⟨(R u49 Z2543 49),Z5616,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3249 127),Z6881,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3270 63),Z6929,(R u1 Z9 1)⟩,⟨(R u79 Z753 79),(R (R Z4210 u84 84) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1628 u24 24),Z5115,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2624 113),Z5703,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3521,(R (R Z7135 u34 34) u98 98),(R Z190 u84 84)⟩,⟨Z990,Z4376,Z990,Z990⟩,⟨(R (R u38 (R Z1946 u34 34) 38) u40 40),(R Z5229 u84 84),(R (R u38 (R Z1946 u34 34) 38) u40 40),(R (R u38 (R Z1946 u34 34) 38) u40 40)⟩,⟨(R (R Z2804 u86 86) u102 102),Z5859,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z390,Z3716,Z7341,Z390⟩,⟨Z1268,(R Z4624 u106 106),Z1268,Z1268⟩,⟨(R u108 Z2218 108),(R Z5315 u86 86),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2986,(R (R Z6455 u34 34) u98 98),Z2986,Z2986⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z3882,Z7682,(R u108 (R u76 Z610 76) 108)⟩,⟨Z1394,Z4822,Z1394,Z1394⟩,⟨(R Z2397 u106 106),(R Z5510 u96 96),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3151 127),Z6751,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3323,(R (R (R Z6982 u34 34) u94 94) u98 98),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4254 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1774,(R Z5146 u96 96),Z1774,Z1774⟩,⟨Z2667,(R (R Z5736 u96 96) u106 106),Z2667,Z2667⟩⟩,⟨⟨Z247,Z3572,(R (R Z7192 u34 34) u98 98),Z247⟩,⟨(R Z1071 u86 86),Z4456,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2063 104),(R (R Z5251 u84 84) u106 106),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z2850 127),Z6032,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3759,(R (R Z7413 u34 34) u98 98),(R u65 Z446 65)⟩,⟨Z1296,Z4684,Z1296,Z1296⟩,⟨Z2295,(R Z5339 u86 86),Z2295,Z2295⟩,⟨(R Z3017 u106 106),(R (R Z6536 u34 34) u98 98),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4007 u96 96),(R Z7730 u94 94),(R u79 Z658 79)⟩,⟨(R (R Z1442 u84 84) u96 96),Z4862,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5541 u96 96),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3198,(R Z6782 u94 94),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3394,Z7031,(R Z87 u98 98)⟩,⟨Z910,(R (R Z4288 u86 86) u106 106),Z910,Z910⟩,⟨Z1818,(R Z5177 u106 106),Z1818,Z1818⟩,⟨(R u49 Z2706 49),(R Z5769 u106 106),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3619,Z7237,(R Z295 u102 102)⟩,⟨Z1141,Z4510,Z1141,Z1141⟩,⟨Z2086,(R (R Z5270 u84 84) u106 106),Z2086,Z2086⟩,⟨(R u104 Z2897 104),Z6156,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u76 Z496 76),Z3800,Z7466,(R u76 Z496 76)⟩,⟨Z1317,(R Z4752 u86 86),Z1317,Z1317⟩,⟨Z2343,(R (R Z5363 u86 86) u96 96),Z2343,Z2343⟩,⟨Z3086,(R (R Z6566 u34 34) u98 98),Z3086,Z3086⟩⟩,⟨⟨Z704,Z4132,(R (R Z7763 u34 34) u98 98),Z704⟩,⟨Z1499,(R Z5060 u84 84),Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z5581,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3228 u94 94),(R Z6837 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨Z147,Z3488,(R (R Z7097 u34 34) u98 98),Z147⟩,⟨Z961,Z4324,Z961,Z961⟩,⟨(R u38 Z1875 38),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u38 Z2763 38),(R Z5822 u106 106),(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R u79 Z343 79),Z3672,Z7288,(R u79 Z343 79)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4542 u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R Z2134 u106 106),(R Z5298 u84 84),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2943 113),(R Z6308 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3858,(R (R Z7596 u34 34) u98 98),(R u79 Z556 79)⟩,⟨Z1355,(R Z4778 u84 84),Z1355,Z1355⟩,⟨Z2360,(R Z5393 u86 86),Z2360,Z2360⟩,⟨(R u108 Z3111 108),(R Z6720 u94 94),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z731 15),Z4180,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1516,(R Z5080 u86 86),Z1516,Z1516⟩,⟨(R u49 Z2550 49),Z5652,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3253 127),Z6889,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3274 63),(R (R Z6936 u34 34) u98 98),(R u1 Z18 1)⟩,⟨(R u15 Z761 15),(R (R Z4228 u84 84) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1659,(R Z5127 u96 96),Z1659,Z1659⟩,⟨(R u113 Z2635 113),(R Z5709 u96 96),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3528,Z7170,(R u1 Z211 1)⟩,⟨Z1023,(R Z4396 u106 106),Z1023,Z1023⟩,⟨Z1989,(R Z5233 u84 84),Z1989,Z1989⟩,⟨(R u63 Z2815 63),Z5869,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3722,(R Z7351 u94 94),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1283,Z4636,Z1283,Z1283⟩,⟨Z2235,(R Z5323 u86 86),Z2235,Z2235⟩,⟨Z2992,Z6480,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z621 15),(R Z3906 u84 84),(R (R (R Z7688 u34 34) u94 94) u98 98),(R u15 Z621 15)⟩,⟨Z1399,Z4834,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5519,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3162 127),Z6760,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3335,(R Z6990 u94 94),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4262 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1789,Z5151,Z1789,Z1789⟩,⟨Z2672,(R Z5745 u96 96),Z2672,Z2672⟩⟩,⟨⟨Z259,Z3589,Z7200,Z259⟩,⟨Z1081,(R Z4470 u96 96),Z1081,Z1081⟩,⟨(R u104 Z2073 104),(R Z5256 u84 84),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R Z2880 u40 40),(R (R Z6062 u34 34) u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z452 65),Z3763,(R (R (R Z7434 u34 34) u94 94) u98 98),(R u65 Z452 65)⟩,⟨Z1300,Z4696,Z1300,Z1300⟩,⟨Z2319,(R (R Z5345 u86 86) u106 106),Z2319,Z2319⟩,⟨(R u63 Z3037 63),(R (R Z6546 u34 34) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z671,(R Z4024 u106 106),(R (R Z7738 u34 34) u98 98),Z671⟩,⟨Z1465,Z4877,Z1465,Z1465⟩,⟨(R u108 (R u104 Z2497 104) 108),Z5549,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3203,(R (R Z6808 u34 34) u98 98),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3412,Z7037,(R u1 Z104 1)⟩,⟨(R Z914 u84 84),(R Z4296 u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5188,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2731 113),(R Z5773 u106 106),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3645,(R Z7246 u94 94),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 Z1156 88),(R Z4515 u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2096,(R Z5275 u84 84),Z2096,Z2096⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6186,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R Z510 u106 106),Z3826,(R Z7567 u94 94),(R Z510 u106 106)⟩,⟨Z1324,(R Z4757 u96 96),Z1324,Z1324⟩,⟨Z2348,(R (R Z5368 u86 86) u96 96),Z2348,Z2348⟩,⟨(R Z3095 u44 44),Z6628,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z712,Z4144,(R (R Z7767 u34 34) u98 98),Z712⟩,⟨Z1504,(R (R Z5066 u84 84) u106 106),Z1504,Z1504⟩,⟨(R u113 Z2534 113),Z5586,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3234 63),(R (R Z6844 u34 34) u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z160,Z3495,Z7114,Z160⟩,⟨(R Z966 u84 84),Z4340,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1911,(R (R Z5205 u84 84) u86 86),Z1911,Z1911⟩,⟨(R u38 Z2769 38),Z5829,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z353,Z3682,Z7292,Z353⟩,⟨Z1241,(R Z4550 u96 96),Z1241,Z1241⟩,⟨Z2146,(R Z5302 u84 84),Z2146,Z2146⟩,⟨(R u113 Z2953 113),Z6336,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z3862,(R (R (R Z7633 u34 34) u94 94) u98 98),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1369,(R Z4785 u86 86),Z1369,Z1369⟩,⟨Z2364,(R Z5408 u86 86),Z2364,Z2364⟩,⟨Z3115,Z6729,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4190 u84 84) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1520,(R Z5084 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2572 113),(R Z5659 u96 96),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3257 127),Z6905,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3295 127),Z6944,(R u65 Z22 65)⟩,⟨(R u15 Z768 15),(R Z4238 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5135,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,(R Z5713 u96 96),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z226 65),Z3543,(R Z7177 u94 94),(R u65 Z226 65)⟩,⟨Z1038,Z4424,Z1038,Z1038⟩,⟨(R u104 Z2006 104),(R Z5237 u84 84),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2826 63),Z5970,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3738,(R (R Z7358 u34 34) u98 98),(R u1 Z414 1)⟩,⟨Z1288,(R Z4652 u106 106),Z1288,Z1288⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5330 u86 86),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3004,(R (R (R Z6495 u34 34) u94 94) u98 98),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z633 15),(R Z3982 u84 84),(R (R (R Z7694 u34 34) u94 94) u98 98),(R u15 Z633 15)⟩,⟨Z1407,Z4848,Z1407,Z1407⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5528,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3166 127),Z6764,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3355,(R (R Z6997 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z875,(R Z4268 u86 86),Z875,Z875⟩,⟨Z1809,Z5155,Z1809,Z1809⟩,⟨Z2690,(R Z5749 u96 96),Z2690,Z2690⟩⟩,⟨⟨(R u38 Z263 38),Z3602,Z7224,(R u38 Z263 38)⟩,⟨Z1085,(R Z4488 u106 106),Z1085,Z1085⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R (R Z5261 u84 84) u96 96) u106 106),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6100,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z480 u12 12),Z3769,(R (R Z7444 u34 34) u98 98),(R Z480 u12 12)⟩,⟨Z1304,Z4710,Z1304,Z1304⟩,⟨Z2329,(R (R Z5352 u86 86) u96 96),Z2329,Z2329⟩,⟨(R u127 Z3051 127),(R (R Z6555 u34 34) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z690,Z4036,(R (R Z7744 u34 34) u98 98),Z690⟩,⟨Z1490,(R Z4888 u106 106),Z1490,Z1490⟩,⟨(R u49 Z2514 49),(R Z5568 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3214,(R Z6818 u94 94),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3451,(R (R Z7043 u34 34) u98 98),(R u65 Z118 65)⟩,⟨Z925,(R Z4304 u86 86),Z925,Z925⟩,⟨(R u104 Z1851 104),Z5192,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2739 113),Z5782,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3654,(R (R Z7251 u34 34) u98 98),(R u15 Z309 15)⟩,⟨(R u88 Z1162 88),(R (R Z4528 u96 96) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2105,(R Z5287 u84 84),Z2105,Z2105⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6195 u34 34) u98 98),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z531 15),Z3830,(R Z7585 u94 94),(R u15 Z531 15)⟩,⟨Z1334,Z4766,Z1334,Z1334⟩,⟨Z2352,(R (R Z5372 u86 86) u96 96),Z2352,Z2352⟩,⟨(R u108 Z3100 108),Z6700,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z720 u94 94),Z4152,Z7794,(R Z720 u94 94)⟩,⟨Z1508,(R Z5070 u84 84),Z1508,Z1508⟩,⟨(R u113 Z2538 113),(R (R Z5601 u96 96) u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3241 63),Z6852,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3503,(R Z7124 u94 94),(R Z165 u12 12)⟩,⟨Z973,Z4356,Z973,Z973⟩,⟨(R Z1920 u102 102),(R (R Z5211 u84 84) u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u38 Z2773 38),(R Z5847 u106 106),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3688,Z7304,(R (R Z377 u24 24) u40 40)⟩,⟨Z1256,Z4568,Z1256,Z1256⟩,⟨(R Z2159 u44 44),(R Z5307 u84 84),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2965,(R (R Z6410 u34 34) u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z602 76),Z3868,(R Z7642 u94 94),(R u76 Z602 76)⟩,⟨Z1376,(R Z4789 u86 86),Z1376,Z1376⟩,⟨(R u38 Z2368 38),(R Z5414 u86 86),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3124,(R (R Z6738 u34 34) u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z745 79),(R Z4197 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5103,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,Z5664,Z2594,Z2594⟩,⟨(R u127 Z3261 127),Z6913,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3267 63),(R Z6921 u94 94),(R u1 Z4 1)⟩,⟨(R u79 Z750 79),(R Z4204 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5111,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),(R Z5692 u106 106),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3514,(R (R Z7131 u34 34) u98 98),(R u76 Z178 76)⟩,⟨Z984,Z4370,Z984,Z984⟩,⟨(R u38 Z1934 38),(R (R Z5224 u84 84) u96 96),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2801 u86 86),(R Z5852 u106 106),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u104 Z383 104),Z3706,(R (R Z7333 u34 34) u98 98),(R u104 Z383 104)⟩,⟨Z1264,Z4580,Z1264,Z1264⟩,⟨(R Z2212 u44 44),(R Z5312 u84 84),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2981,Z6448,Z2981,Z2981⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z3879,(R (R Z7649 u34 34) u98 98),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1390,Z4813,Z1390,Z1390⟩,⟨Z2390,Z5429,Z2390,Z2390⟩,⟨(R u63 Z3137 63),Z6747,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3319,Z6978,(R u65 Z27 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4248 u84 84),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1771,(R Z5143 u96 96),Z1771,Z1771⟩,⟨Z2664,(R (R Z5733 u96 96) u106 106),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z238 65),Z3560,Z7187,(R u65 Z238 65)⟩,⟨Z1064,Z4448,Z1064,Z1064⟩,⟨Z2029,(R Z5245 u84 84),Z2029,Z2029⟩,⟨(R u127 Z2846 127),Z6018,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3749,Z7375,(R u65 Z437 65)⟩,⟨Z1293,(R Z4672 u106 106),Z1293,Z1293⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5336 u86 86),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R Z3014 u106 106),(R Z6532 u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z648 79),Z4002,(R Z7727 u94 94),(R u79 Z648 79)⟩,⟨Z1424,(R Z4857 u96 96),Z1424,Z1424⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5538 u96 96),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3195,Z6775,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3378,Z7014,(R u65 Z66 65)⟩,⟨Z887,(R Z4282 u86 86),Z887,Z887⟩,⟨Z1814,(R Z5174 u106 106),Z1814,Z1814⟩,⟨(R Z2698 u84 84),Z5764,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨Z275,Z3616,Z7234,Z275⟩,⟨Z1096,Z4502,Z1096,Z1096⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z5266 u84 84) u96 96),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u104 Z2891 104),(R (R Z6130 u34 34) u98 98),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u76 Z486 76),Z3794,(R (R Z7451 u34 34) u98 98),(R u76 Z486 76)⟩,⟨Z1310,Z4728,Z1310,Z1310⟩,⟨Z2340,(R Z5360 u86 86),Z2340,Z2340⟩,⟨(R u127 Z3063 127),(R (R Z6562 u34 34) u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z696,(R Z4124 u84 84),(R (R Z7756 u34 34) u98 98),Z696⟩,⟨(R Z1495 u94 94),Z4900,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2527 113),Z5575,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3225 u94 94),(R (R (R Z6829 u34 34) u94 94) u98 98),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,Z7065,(R u65 Z130 65)⟩,⟨Z940,(R Z4312 u86 86),Z940,Z940⟩,⟨(R u108 Z1864 108),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2753,Z5788,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z335 79),Z3665,Z7263,(R u79 Z335 79)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4538 u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2130 u106 106),(R (R Z5295 u84 84) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2930 49),(R (R Z6255 u34 34) u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3848,(R (R Z7593 u34 34) u98 98),(R u79 Z550 79)⟩,⟨(R Z1340 u94 94),(R (R Z4773 u84 84) u96 96),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u38 Z2357 38),(R Z5380 u86 86),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3108,Z6715,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z727 15),Z4172,Z7849,(R u15 Z727 15)⟩,⟨Z1513,(R Z5076 u86 86),Z1513,Z1513⟩,⟨(R u49 Z2545 49),(R Z5636 u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3250 127),Z6882,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3271 63),Z6930,(R u1 Z12 1)⟩,⟨(R u79 Z757 79),(R (R Z4212 u84 84) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1629,(R Z5116 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2632 113),Z5704,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z194,Z3522,(R (R Z7136 u34 34) u98 98),Z194⟩,⟨(R Z992 u24 24),(R Z4378 u96 96),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5230 u84 84),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R (R Z2805 u86 86) u102 102),Z5863,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u88 Z391 88),Z3718,(R (R (R Z7343 u34 34) u94 94) u98 98),(R u88 Z391 88)⟩,⟨Z1273,Z4628,Z1273,Z1273⟩,⟨(R u108 Z2219 108),(R (R Z5316 u86 86) u96 96),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2987,(R (R Z6456 u34 34) u98 98),Z2987,Z2987⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z3883,Z7684,(R u108 (R u76 Z611 76) 108)⟩,⟨Z1395,Z4824,Z1395,Z1395⟩,⟨(R Z2398 u102 102),Z5511,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3152 127),Z6752,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3324,(R Z6984 u94 94),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4258 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1786,(R Z5147 u96 96),Z1786,Z1786⟩,⟨Z2669,(R (R Z5737 u96 96) u106 106),Z2669,Z2669⟩⟩,⟨⟨Z250,Z3575,Z7193,Z250⟩,⟨(R Z1072 u86 86),Z4460,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2064 104),(R Z5252 u84 84),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2852 127),Z6036,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3760,(R Z7423 u94 94),(R u65 Z447 65)⟩,⟨Z1297,Z4688,Z1297,Z1297⟩,⟨Z2300,(R Z5340 u86 86),Z2300,Z2300⟩,⟨Z3018,(R (R Z6538 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z659 79),(R Z4008 u96 96),(R (R Z7733 u34 34) u98 98),(R u79 Z659 79)⟩,⟨Z1447,Z4864,Z1447,Z1447⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z5544 u106 106),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3200,(R (R Z6783 u34 34) u98 98),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z88,Z3395,Z7032,Z88⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4290 u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1828,Z5179,Z1828,Z1828⟩,⟨(R u49 Z2707 49),(R Z5770 u106 106),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3620,(R (R (R Z7238 u34 34) u94 94) u98 98),(R (R Z296 u86 86) u102 102)⟩,⟨Z1142,Z4512,Z1142,Z1142⟩,⟨Z2087,(R Z5272 u84 84),Z2087,Z2087⟩,⟨(R u88 Z2898 88),Z6164,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u76 Z497 76),Z3810,Z7484,(R u76 Z497 76)⟩,⟨Z1318,Z4754,Z1318,Z1318⟩,⟨Z2344,(R (R Z5365 u86 86) u96 96),Z2344,Z2344⟩,⟨(R Z3092 u44 44),(R (R Z6567 u34 34) u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z706,Z4136,(R (R Z7764 u34 34) u98 98),Z706⟩,⟨Z1501,(R Z5061 u84 84),Z1501,Z1501⟩,⟨(R u113 Z2531 113),Z5582,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3229 u94 94),(R (R Z6839 u34 34) u98 98),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨Z148,Z3489,Z7104,Z148⟩,⟨Z962,(R Z4326 u96 96),Z962,Z962⟩,⟨(R u38 Z1879 38),(R (R Z5202 u84 84) u86 86),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u38 Z2765 38),Z5823,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3675,Z7289,(R u79 Z344 79)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4544 u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2135,(R Z5299 u84 84),Z2135,Z2135⟩,⟨(R u113 Z2946 113),(R (R Z6310 u34 34) u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3859,Z7620,(R u79 Z557 79)⟩,⟨Z1363,(R Z4780 u84 84),Z1363,Z1363⟩,⟨Z2361,(R (R Z5399 u86 86) u106 106),Z2361,Z2361⟩,⟨Z3112,(R (R Z6721 u34 34) u98 98),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z732 15),Z4184,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1517,(R (R Z5081 u86 86) u106 106),Z1517,Z1517⟩,⟨(R u113 Z2568 113),(R Z5653 u96 96),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3254 127),(R (R Z6891 u34 34) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3291 127),Z6937,(R u65 Z19 65)⟩,⟨(R u15 Z762 15),(R Z4232 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5128,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),(R (R Z5710 u96 96) u106 106),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3536,Z7173,(R u1 Z213 1)⟩,⟨Z1025,Z4408,Z1025,Z1025⟩,⟨(R Z2001 u40 40),(R Z5234 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2820 63),Z5870,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3733,(R (R Z7353 u34 34) u98 98),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1285,Z4640,Z1285,Z1285⟩,⟨Z2241,(R Z5327 u86 86),Z2241,Z2241⟩,⟨Z2995,Z6482,Z2995,Z2995⟩⟩,⟨⟨(R u15 Z622 15),(R Z3930 u96 96),(R (R (R Z7689 u34 34) u94 94) u98 98),(R u15 Z622 15)⟩,⟨Z1401,Z4836,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5521 u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3163 127),Z6761,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3341,(R (R Z6992 u34 34) u98 98),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4264 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1791,Z5152,Z1791,Z1791⟩,⟨Z2673,(R Z5746 u96 96),Z2673,Z2673⟩⟩,⟨⟨(R u38 Z260 38),Z3591,Z7215,(R u38 Z260 38)⟩,⟨Z1082,(R Z4472 u96 96),Z1082,Z1082⟩,⟨(R u104 Z2074 104),(R Z5257 u84 84),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z2881 u24 24),(R (R Z6063 u34 34) u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z459,Z3764,(R Z7440 u94 94),Z459⟩,⟨Z1301,Z4700,Z1301,Z1301⟩,⟨Z2326,(R Z5348 u86 86),Z2326,Z2326⟩,⟨(R u127 Z3045 127),(R (R Z6547 u34 34) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z683,Z4028,(R (R Z7739 u34 34) u98 98),Z683⟩,⟨Z1470,Z4879,Z1470,Z1470⟩,⟨(R u108 (R u104 Z2498 104) 108),Z5550,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3208,Z6812,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3417,Z7040,(R u65 Z115 65)⟩,⟨(R Z915 u86 86),(R Z4298 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R (R (R Z1844 u34 34) u40 40) u44 44),Z5189,(R (R (R Z1844 u34 34) u40 40) u44 44),(R (R (R Z1844 u34 34) u40 40) u44 44)⟩,⟨(R u113 Z2732 113),Z5774,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z300,Z3647,(R Z7247 u94 94),Z300⟩,⟨(R u88 Z1158 88),(R Z4516 u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2099,(R Z5276 u84 84),Z2099,Z2099⟩,⟨(R u104 Z2902 104),Z6188,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z512,Z3827,(R (R Z7568 u34 34) u98 98),Z512⟩,⟨Z1328,Z4758,Z1328,Z1328⟩,⟨Z2349,(R (R Z5369 u86 86) u96 96),Z2349,Z2349⟩,⟨(R Z3096 u44 44),Z6670,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z715,(R Z4146 u96 96),(R (R Z7768 u34 34) u98 98),Z715⟩,⟨Z1505,(R Z5067 u84 84),Z1505,Z1505⟩,⟨(R u113 Z2535 113),(R Z5587 u96 96),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3235 63),(R (R Z6845 u34 34) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3496,Z7117,(R Z162 u12 12)⟩,⟨(R Z967 u84 84),(R Z4344 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1912,(R (R Z5206 u84 84) u86 86),Z1912,Z1912⟩,⟨(R u38 Z2770 38),Z5831,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨Z364,Z3683,Z7295,Z364⟩,⟨Z1242,(R Z4552 u96 96),Z1242,Z1242⟩,⟨Z2155,(R Z5303 u84 84),Z2155,Z2155⟩,⟨(R u113 Z2955 113),Z6404,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z599 76),Z3863,(R Z7639 u94 94),(R u76 Z599 76)⟩,⟨Z1370,(R Z4786 u86 86),Z1370,Z1370⟩,⟨(R u38 Z2365 38),(R Z5411 u86 86),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u108 Z3116 108),Z6731,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4191 u84 84) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1522,(R Z5085 u86 86),Z1522,Z1522⟩,⟨(R u113 Z2574 113),(R Z5660 u96 96),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3258 127),(R Z6906 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3298 127),Z6945,(R u65 Z23 65)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4240 u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5136,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2654,(R Z5714 u96 96),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z227 65),Z3553,(R (R Z7178 u34 34) u98 98),(R u65 Z227 65)⟩,⟨Z1045,(R Z4428 u96 96),Z1045,Z1045⟩,⟨(R u104 Z2007 104),(R (R Z5240 u84 84) u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2834 127),(R Z5988 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3739,(R (R Z7359 u34 34) u98 98),(R u1 Z415 1)⟩,⟨Z1289,(R Z4656 u106 106),Z1289,Z1289⟩,⟨(R u108 Z2276 108),(R Z5332 u86 86),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3006,(R (R (R Z6496 u34 34) u94 94) u98 98),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z634 15),(R Z3984 u84 84),(R (R (R Z7695 u34 34) u94 94) u98 98),(R u15 Z634 15)⟩,⟨Z1409,(R Z4849 u96 96),Z1409,Z1409⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5530,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3175,Z6767,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,(R (R Z6998 u34 34) u98 98),(R u1 Z43 1)⟩,⟨Z876,(R (R Z4270 u86 86) u96 96),Z876,Z876⟩,⟨Z1810,Z5156,Z1810,Z1810⟩,⟨Z2694,(R Z5750 u96 96),Z2694,Z2694⟩⟩,⟨⟨(R u38 Z265 38),Z3603,Z7226,(R u38 Z265 38)⟩,⟨Z1086,Z4494,Z1086,Z1086⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5262 u84 84) u96 96),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6104,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z482 u12 12),Z3771,(R (R Z7445 u34 34) u98 98),(R Z482 u12 12)⟩,⟨Z1305,Z4712,Z1305,Z1305⟩,⟨Z2330,(R Z5353 u86 86),Z2330,Z2330⟩,⟨(R u127 Z3056 127),(R (R Z6556 u34 34) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z691,Z4040,(R (R Z7745 u34 34) u98 98),Z691⟩,⟨Z1491,Z4890,Z1491,Z1491⟩,⟨(R u49 Z2515 49),(R Z5569 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3215,(R (R Z6819 u34 34) u98 98),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3452,Z7050,(R u65 Z126 65)⟩,⟨Z926,(R Z4306 u86 86),Z926,Z926⟩,⟨(R u108 Z1852 108),(R (R Z5193 u84 84) u86 86),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2743 113),Z5783,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3656,(R (R Z7253 u34 34) u98 98),(R u15 Z320 15)⟩,⟨Z1168,(R Z4532 u96 96),Z1168,Z1168⟩,⟨Z2107,(R Z5290 u84 84),Z2107,Z2107⟩,⟨Z2912,(R (R Z6196 u34 34) u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3831,(R Z7587 u94 94),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1335 u94 94),Z4767,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u38 Z2353 38),(R Z5374 u86 86),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3101,Z6703,Z3101,Z3101⟩⟩,⟨⟨(R Z721 u94 94),Z4158,Z7804,(R Z721 u94 94)⟩,⟨Z1509,(R Z5071 u84 84),Z1509,Z1509⟩,⟨(R u113 Z2540 113),(R Z5604 u96 96),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3244 63),Z6861,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3505,(R Z7125 u94 94),(R Z166 u12 12)⟩,⟨Z974,Z4360,Z974,Z974⟩,⟨(R Z1922 u102 102),(R Z5212 u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2775,(R Z5848 u106 106),Z2775,Z2775⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3697,Z7305,(R (R Z378 u24 24) u40 40)⟩,⟨Z1259,Z4572,Z1259,Z1259⟩,⟨(R (R Z2162 u34 34) u44 44),(R Z5308 u84 84),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨Z2968,(R (R Z6411 u34 34) u98 98),Z2968,Z2968⟩⟩,⟨⟨(R u76 Z603 76),Z3873,(R (R Z7643 u34 34) u98 98),(R u76 Z603 76)⟩,⟨Z1382,(R Z4791 u86 86),Z1382,Z1382⟩,⟨Z2371,(R Z5415 u86 86),Z2371,Z2371⟩,⟨(R u63 Z3125 63),Z6739,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4198 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5104 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2596 49),(R Z5665 u106 106),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3263 127),Z6914,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3268 63),(R (R Z6922 u34 34) u98 98),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),(R Z4206 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5113,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),Z5698,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3515,(R (R Z7133 u34 34) u98 98),(R u76 Z182 76)⟩,⟨Z985,Z4372,Z985,Z985⟩,⟨(R u38 Z1944 38),(R Z5225 u84 84),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z5853,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u88 Z385 88),Z3708,Z7339,(R u88 Z385 88)⟩,⟨Z1265,Z4584,Z1265,Z1265⟩,⟨(R Z2214 u44 44),(R Z5313 u86 86),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2982,(R Z6452 u94 94),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z608 76),Z3880,(R (R Z7650 u34 34) u98 98),(R u76 Z608 76)⟩,⟨Z1392,(R Z4815 u96 96),Z1392,Z1392⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5460 u96 96),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3139 63),Z6748,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3320,Z6979,(R u65 Z28 65)⟩,⟨(R u79 Z793 79),(R Z4250 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1772,(R Z5144 u96 96),Z1772,Z1772⟩,⟨Z2665,(R (R Z5734 u96 96) u106 106),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z239 65),Z3561,Z7190,(R u65 Z239 65)⟩,⟨Z1065,Z4452,Z1065,Z1065⟩,⟨(R u104 Z2061 104),(R (R Z5247 u84 84) u96 96),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z2847 127),Z6019,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3756,Z7392,(R u65 Z440 65)⟩,⟨Z1294,Z4676,Z1294,Z1294⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z5337 u86 86),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R Z3015 u106 106),(R (R Z6534 u34 34) u98 98),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z656 79),Z4004,(R Z7728 u94 94),(R u79 Z656 79)⟩,⟨(R u76 Z1430 76),(R Z4858 u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2477 u44 44),(R Z5539 u96 96),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3196,Z6776,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3392,Z7023,(R u65 Z67 65)⟩,⟨Z888,(R Z4284 u86 86),Z888,Z888⟩,⟨Z1815,(R Z5175 u106 106),Z1815,Z1815⟩,⟨(R Z2699 u84 84),Z5766,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z284,Z3617,Z7235,Z284⟩,⟨(R Z1102 u24 24),Z4504,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2083,(R (R Z5267 u84 84) u96 96),Z2083,Z2083⟩,⟨(R u88 Z2892 88),(R (R Z6131 u34 34) u98 98),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u76 Z488 76),Z3795,(R (R Z7452 u34 34) u98 98),(R u76 Z488 76)⟩,⟨Z1314,Z4732,Z1314,Z1314⟩,⟨Z2341,(R Z5361 u86 86),Z2341,Z2341⟩,⟨Z3068,(R (R Z6563 u34 34) u98 98),Z3068,Z3068⟩⟩,⟨⟨Z697,(R Z4126 u86 86),(R (R Z7757 u34 34) u98 98),Z697⟩,⟨(R Z1496 u94 94),(R (R Z5057 u84 84) u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2528 113),Z5577,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3226 u94 94),(R Z6835 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨Z139,Z3465,(R (R Z7072 u34 34) u98 98),Z139⟩,⟨Z941,Z4320,Z941,Z941⟩,⟨Z1871,(R (R Z5198 u84 84) u86 86),Z1871,Z1871⟩,⟨(R u38 Z2756 38),(R Z5818 u106 106),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3670,Z7270,(R u79 Z340 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4539 u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2131 u106 106),(R (R Z5296 u84 84) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2932 49),(R (R Z6256 u34 34) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3849,(R (R Z7594 u34 34) u98 98),(R u79 Z551 79)⟩,⟨Z1341,(R Z4774 u84 84),Z1341,Z1341⟩,⟨Z2358,(R Z5381 u86 86),Z2358,Z2358⟩,⟨(R u108 Z3109 108),Z6716,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z728 15),Z4174,Z7852,(R u15 Z728 15)⟩,⟨Z1514,(R (R Z5077 u86 86) u96 96),Z1514,Z1514⟩,⟨(R u49 Z2546 49),Z5639,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3251 127),Z6884,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u63 Z3272 63),Z6934,(R u1 Z14 1)⟩,⟨Z758,(R Z4216 u84 84),Z758,Z758⟩,⟨(R Z1630 u24 24),Z5117,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2633 113),Z5706,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3524,Z7142,(R u1 Z200 1)⟩,⟨(R Z995 u24 24),(R Z4380 u96 96),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R u38 (R Z1950 u34 34) 38) u40 40),(R Z5231 u84 84),(R (R u38 (R Z1950 u34 34) 38) u40 40),(R (R u38 (R Z1950 u34 34) 38) u40 40)⟩,⟨Z2806,Z5865,Z2806,Z2806⟩⟩,⟨⟨(R u104 Z392 104),Z3719,(R Z7344 u94 94),(R u104 Z392 104)⟩,⟨Z1274,Z4632,Z1274,Z1274⟩,⟨(R u108 Z2223 108),(R Z5317 u86 86),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2989,Z6464,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z612 76),Z3884,Z7685,(R u76 Z612 76)⟩,⟨Z1396,Z4825,Z1396,Z1396⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5514 u106 106),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3153 127),(R Z6753 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3325,(R Z6988 u94 94),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4259 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1787,Z5149,Z1787,Z1787⟩,⟨Z2670,(R Z5739 u96 96),Z2670,Z2670⟩⟩,⟨⟨(R u38 Z251 38),Z3578,Z7198,(R u38 Z251 38)⟩,⟨(R Z1074 u86 86),Z4466,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2065 104),(R Z5254 u84 84),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2855,Z6056,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z449 65),Z3761,(R (R Z7424 u34 34) u98 98),(R u65 Z449 65)⟩,⟨Z1298,Z4692,Z1298,Z1298⟩,⟨Z2312,(R (R Z5341 u86 86) u96 96),Z2312,Z2312⟩,⟨(R u63 Z3024 63),(R (R Z6539 u34 34) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4012,(R (R Z7735 u34 34) u98 98),(R u79 Z660 79)⟩,⟨Z1452,Z4866,Z1452,Z1452⟩,⟨(R u104 Z2494 104),Z5547,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3201,Z6790,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3397,Z7034,(R u1 Z91 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4292 u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R (R (R Z1839 u34 34) u40 40) u44 44),Z5183,(R (R (R Z1839 u34 34) u40 40) u44 44),(R (R (R Z1839 u34 34) u40 40) u44 44)⟩,⟨(R u49 Z2719 49),(R Z5771 u106 106),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3642,(R Z7244 u94 94),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1153 u24 24),(R Z4513 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2089,(R Z5273 u84 84),Z2089,Z2089⟩,⟨(R u104 Z2899 104),Z6168,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u76 Z499 76),Z3813,Z7486,(R u76 Z499 76)⟩,⟨Z1322,Z4755,Z1322,Z1322⟩,⟨Z2345,(R (R (R Z5366 u86 86) u96 96) u106 106),Z2345,Z2345⟩,⟨Z3093,(R (R Z6568 u34 34) u98 98),Z3093,Z3093⟩⟩,⟨⟨Z708,Z4140,(R (R Z7765 u34 34) u98 98),Z708⟩,⟨Z1502,(R (R Z5062 u84 84) u96 96),Z1502,Z1502⟩,⟨(R u113 Z2532 113),Z5583,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3232 63),(R (R Z6840 u34 34) u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z154,Z3491,(R Z7107 u94 94),Z154⟩,⟨(R Z964 u84 84),(R Z4328 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1887,(R (R Z5203 u84 84) u86 86),Z1887,Z1887⟩,⟨(R u38 Z2767 38),Z5824,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u79 Z346 79),Z3679,Z7290,(R u79 Z346 79)⟩,⟨Z1235,(R Z4546 u96 96),Z1235,Z1235⟩,⟨Z2142,(R Z5300 u84 84),Z2142,Z2142⟩,⟨(R u113 Z2947 113),(R (R Z6311 u34 34) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z593 76),Z3860,Z7627,(R u76 Z593 76)⟩,⟨Z1364,(R Z4782 u84 84),Z1364,Z1364⟩,⟨(R u38 Z2362 38),(R (R Z5401 u86 86) u106 106),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u108 Z3113 108),Z6727,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z735 15),Z4186,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1518,(R Z5082 u86 86),Z1518,Z1518⟩,⟨(R u113 Z2569 113),(R (R Z5656 u96 96) u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3255 127),Z6901,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3292 127),Z6942,(R u65 Z20 65)⟩,⟨(R u15 Z766 15),(R Z4234 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5131 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2645,(R Z5711 u96 96),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z221 65),Z3539,Z7175,(R u65 Z221 65)⟩,⟨Z1031,Z4412,Z1031,Z1031⟩,⟨(R Z2002 u40 40),(R Z5235 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2821 63),Z5871,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3735,(R (R Z7354 u34 34) u98 98),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1286,Z4644,Z1286,Z1286⟩,⟨(R u108 Z2273 108),(R Z5328 u86 86),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2998,Z6492,Z2998,Z2998⟩⟩,⟨⟨(R u15 Z630 15),Z3970,(R (R (R Z7691 u34 34) u94 94) u98 98),(R u15 Z630 15)⟩,⟨Z1403,(R Z4838 u96 96),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5522,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3164 127),Z6762,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3351,(R (R Z6993 u34 34) u98 98),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4266 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1796,Z5153,Z1796,Z1796⟩,⟨Z2678,(R Z5747 u96 96),Z2678,Z2678⟩⟩,⟨⟨Z261,Z3593,(R Z7216 u94 94),Z261⟩,⟨Z1083,Z4476,Z1083,Z1083⟩,⟨(R u104 Z2075 104),(R (R Z5258 u84 84) u96 96),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6064 u34 34) u98 98),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z469,Z3765,(R Z7441 u94 94),Z469⟩,⟨Z1302,Z4704,Z1302,Z1302⟩,⟨Z2327,(R Z5350 u86 86),Z2327,Z2327⟩,⟨(R u127 Z3049 127),(R (R Z6548 u34 34) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z688,Z4032,(R (R Z7740 u34 34) u98 98),Z688⟩,⟨Z1471,(R Z4884 u106 106),Z1471,Z1471⟩,⟨(R u49 Z2509 49),Z5564,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3209,Z6815,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3418,Z7041,(R u65 Z116 65)⟩,⟨Z917,(R Z4300 u86 86),Z917,Z917⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5190,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u113 Z2733 113),Z5775,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3649,(R (R Z7248 u34 34) u98 98),(R u15 Z302 15)⟩,⟨(R u88 Z1159 88),(R Z4522 u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2102,(R (R Z5285 u84 84) u106 106),Z2102,Z2102⟩,⟨(R u88 Z2903 88),(R Z6192 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z524 15),Z3828,Z7577,(R u15 Z524 15)⟩,⟨Z1329,Z4760,Z1329,Z1329⟩,⟨(R u38 Z2350 38),(R (R Z5370 u86 86) u96 96),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3097 u44 44),Z6672,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4148 u96 96),Z7770,(R Z718 u94 94)⟩,⟨Z1506,(R Z5068 u84 84),Z1506,Z1506⟩,⟨(R u113 Z2536 113),Z5594,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3237 63),(R (R Z6846 u34 34) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3498,(R (R (R Z7118 u34 34) u94 94) u98 98),(R Z163 u12 12)⟩,⟨Z969,Z4348,Z969,Z969⟩,⟨(R Z1918 u102 102),(R (R Z5207 u84 84) u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2771,(R Z5843 u106 106),Z2771,Z2771⟩⟩,⟨⟨(R Z374 u24 24),Z3684,(R Z7296 u94 94),(R Z374 u24 24)⟩,⟨Z1247,Z4560,Z1247,Z1247⟩,⟨(R (R Z2157 u34 34) u44 44),(R Z5305 u84 84),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R u113 Z2956 113),(R Z6408 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z3864,(R Z7640 u94 94),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1371,(R Z4787 u86 86),Z1371,Z1371⟩,⟨(R u38 Z2366 38),(R Z5412 u86 86),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u108 Z3117 108),Z6735,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4192 u84 84) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1525,(R Z5086 u86 86),Z1525,Z1525⟩,⟨(R u113 Z2576 113),(R Z5661 u96 96),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3259 127),(R (R Z6907 u34 34) u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3316 u96 96),(R (R Z6961 u34 34) u98 98),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),(R Z4242 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5137,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2655,(R Z5715 u96 96),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z232 65),Z3555,Z7184,(R u65 Z232 65)⟩,⟨Z1046,Z4432,Z1046,Z1046⟩,⟨(R u104 Z2009 104),(R Z5241 u84 84),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2837 127),(R (R Z5990 u34 34) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3741,(R (R Z7360 u34 34) u98 98),(R u1 Z424 1)⟩,⟨Z1290,(R Z4660 u106 106),Z1290,Z1290⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z5333 u86 86) u106 106),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3009,(R Z6512 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z645 79),(R Z3986 u86 86),(R (R (R Z7696 u34 34) u94 94) u98 98),(R u79 Z645 79)⟩,⟨Z1412,(R (R Z4852 u96 96) u106 106),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5531,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3177,(R Z6768 u94 94),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3359,(R (R Z6999 u34 34) u98 98),(R u65 Z62 65)⟩,⟨Z877,(R (R Z4272 u86 86) u96 96),Z877,Z877⟩,⟨Z1811,Z5166,Z1811,Z1811⟩,⟨(R Z2695 u84 84),(R Z5751 u96 96),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u38 Z266 38),Z3613,(R Z7227 u94 94),(R u38 Z266 38)⟩,⟨Z1093,Z4496,Z1093,Z1093⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z5263 u84 84) u96 96),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2886,Z6112,Z2886,Z2886⟩⟩,⟨⟨(R Z483 u12 12),Z3773,(R (R Z7447 u34 34) u98 98),(R Z483 u12 12)⟩,⟨Z1306,Z4716,Z1306,Z1306⟩,⟨Z2331,(R (R Z5356 u86 86) u106 106),Z2331,Z2331⟩,⟨(R u127 Z3057 127),(R (R Z6558 u34 34) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z693,Z4044,(R (R Z7746 u34 34) u98 98),Z693⟩,⟨Z1492,Z4894,Z1492,Z1492⟩,⟨(R u49 Z2524 49),(R Z5570 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3217,Z6825,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3455,Z7052,(R u65 Z127 65)⟩,⟨Z934,(R Z4308 u86 86),Z934,Z934⟩,⟨(R u108 (R u104 Z1861 104) 108),(R (R Z5194 u84 84) u86 86),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u113 Z2744 113),Z5784,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3658,(R (R Z7254 u34 34) u98 98),(R u79 Z328 79)⟩,⟨Z1181,(R Z4534 u96 96),Z1181,Z1181⟩,⟨Z2108,(R (R Z5292 u84 84) u106 106),Z2108,Z2108⟩,⟨(R u49 Z2920 49),Z6222,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3832,(R (R Z7588 u34 34) u98 98),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1336 u94 94),(R (R Z4768 u84 84) u86 86),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2354,(R (R Z5375 u86 86) u106 106),Z2354,Z2354⟩,⟨(R u108 Z3105 108),Z6712,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z722 u94 94),Z4160,Z7812,(R Z722 u94 94)⟩,⟨Z1510,(R Z5072 u84 84),Z1510,Z1510⟩,⟨Z2541,(R Z5606 u96 96),Z2541,Z2541⟩,⟨(R u63 Z3247 63),Z6878,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3508,(R Z7127 u94 94),(R Z167 u12 12)⟩,⟨Z978,Z4364,Z978,Z978⟩,⟨Z1923,(R Z5216 u84 84),Z1923,Z1923⟩,⟨Z2781,(R Z5849 u106 106),Z2781,Z2781⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3699,(R Z7321 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1260,Z4573,Z1260,Z1260⟩,⟨Z2189,(R Z5309 u84 84),Z2189,Z2189⟩,⟨Z2977,(R (R Z6412 u34 34) u98 98),Z2977,Z2977⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z3874,(R (R Z7644 u34 34) u98 98),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1383,(R Z4795 u86 86),Z1383,Z1383⟩,⟨Z2377,(R Z5416 u86 86),Z2377,Z2377⟩,⟨(R u63 Z3126 63),Z6744,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4199 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5105,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),Z5668,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3264,Z6915,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3269 63),Z6923,(R u1 Z7 1)⟩,⟨(R u79 Z752 79),(R Z4208 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1627 u24 24),Z5114,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2623 113),Z5700,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3517,(R (R Z7134 u34 34) u98 98),(R u76 Z185 76)⟩,⟨Z986,Z4374,Z986,Z986⟩,⟨(R (R u38 (R Z1945 u34 34) 38) u40 40),(R (R Z5228 u84 84) u106 106),(R (R u38 (R Z1945 u34 34) 38) u40 40),(R (R u38 (R Z1945 u34 34) 38) u40 40)⟩,⟨(R (R Z2803 u86 86) u102 102),Z5857,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3710,Z7340,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1267,Z4588,Z1267,Z1267⟩,⟨(R u108 Z2217 108),(R Z5314 u86 86),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2984,(R (R Z6454 u34 34) u98 98),Z2984,Z2984⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z3881,(R (R Z7651 u34 34) u98 98),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1393,Z4816,Z1393,Z1393⟩,⟨(R (R Z2396 u102 102) u106 106),Z5509,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3140 63),Z6749,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3321,Z6980,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4252 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1773,(R Z5145 u96 96),Z1773,Z1773⟩,⟨Z2666,(R (R Z5735 u96 96) u106 106),Z2666,Z2666⟩⟩,⟨⟨Z244,Z3566,(R Z7191 u94 94),Z244⟩,⟨(R Z1070 u86 86),Z4454,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2062 104),(R Z5248 u84 84),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z2849 127),Z6022,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3758,Z7395,(R u65 Z441 65)⟩,⟨Z1295,Z4680,Z1295,Z1295⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z5338 u86 86),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨(R Z3016 u106 106),(R (R Z6535 u34 34) u98 98),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4006 u96 96),(R Z7729 u94 94),(R u79 Z657 79)⟩,⟨(R u76 Z1436 76),(R Z4861 u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2478 u40 40),(R Z5540 u96 96),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3197,Z6777,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3393,Z7024,(R u65 Z69 65)⟩,⟨Z889,(R (R Z4286 u86 86) u106 106),Z889,Z889⟩,⟨Z1817,(R Z5176 u106 106),Z1817,Z1817⟩,⟨Z2700,Z5767,Z2700,Z2700⟩⟩,⟨⟨(R Z294 u86 86),Z3618,Z7236,(R Z294 u86 86)⟩,⟨Z1129,Z4508,Z1129,Z1129⟩,⟨Z2084,(R Z5269 u84 84),Z2084,Z2084⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6132 u34 34) u98 98),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z491,Z3799,Z7459,Z491⟩,⟨Z1316,(R Z4751 u84 84),Z1316,Z1316⟩,⟨Z2342,(R Z5362 u86 86),Z2342,Z2342⟩,⟨Z3071,(R (R Z6564 u34 34) u98 98),Z3071,Z3071⟩⟩,⟨⟨Z702,(R Z4128 u86 86),(R (R Z7758 u34 34) u98 98),Z702⟩,⟨(R Z1497 u94 94),(R Z5059 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2529 113),Z5579,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3227 u94 94),(R Z6836 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨Z141,Z3467,(R Z7096 u94 94),Z141⟩,⟨Z960,Z4322,Z960,Z960⟩,⟨(R u38 Z1873 38),(R (R Z5200 u84 84) u86 86),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2761 38),(R Z5819 u106 106),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3671,Z7287,(R u79 Z341 79)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4540 u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2133 u106 106),(R (R Z5297 u84 84) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2940 113),Z6280,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3854,(R (R Z7595 u34 34) u98 98),(R u79 Z555 79)⟩,⟨Z1343,(R (R Z4777 u84 84) u106 106),Z1343,Z1343⟩,⟨(R u38 Z2359 38),(R (R Z5390 u86 86) u106 106),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3110,Z6719,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z730 15),Z4176,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1515,(R Z5078 u86 86),Z1515,Z1515⟩,⟨(R u49 Z2548 49),Z5648,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3252 127),Z6888,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z3273 63),(R Z6935 u94 94),(R u1 Z15 1)⟩,⟨(R u15 Z760 15),(R Z4224 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1631 u24 24),Z5125,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2634 113),Z5707,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3525,Z7167,(R u1 Z201 1)⟩,⟨(R Z996 u24 24),Z4384,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1977,(R Z5232 u84 84),Z1977,Z1977⟩,⟨(R u63 Z2814 63),Z5868,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u88 Z393 88),Z3721,(R Z7350 u94 94),(R u88 Z393 88)⟩,⟨Z1282,Z4634,Z1282,Z1282⟩,⟨(R u108 Z2224 108),(R (R Z5320 u86 86) u106 106),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2990,Z6472,Z2990,Z2990⟩⟩,⟨⟨Z618,Z3885,Z7686,Z618⟩,⟨Z1398,(R Z4827 u96 96),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5517,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3154 127),(R (R Z6754 u34 34) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨Z35,Z3327,(R Z6989 u94 94),Z35⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4260 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1788,(R Z5150 u106 106),Z1788,Z1788⟩,⟨Z2671,(R Z5743 u96 96),Z2671,Z2671⟩⟩,⟨⟨(R u38 Z256 38),Z3585,Z7199,(R u38 Z256 38)⟩,⟨Z1075,Z4468,Z1075,Z1075⟩,⟨(R u104 Z2066 104),(R Z5255 u84 84),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2859,(R Z6060 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z450 65),Z3762,Z7432,(R u65 Z450 65)⟩,⟨Z1299,Z4693,Z1299,Z1299⟩,⟨Z2318,(R Z5342 u86 86),Z2318,Z2318⟩,⟨(R u63 Z3025 63),(R (R Z6540 u34 34) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z669,Z4020,(R (R Z7737 u34 34) u98 98),Z669⟩,⟨Z1453,Z4867,Z1453,Z1453⟩,⟨(R u104 Z2495 104),Z5548,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3202,Z6791,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3399,Z7035,(R u1 Z92 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4294 u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R (R Z1840 u34 34) u40 40) u44 44),Z5186,(R (R (R Z1840 u34 34) u40 40) u44 44),(R (R (R Z1840 u34 34) u40 40) u44 44)⟩,⟨(R u113 Z2727 113),(R Z5772 u106 106),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3644,(R Z7245 u94 94),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1154 u24 24),(R Z4514 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2090,(R Z5274 u84 84),Z2090,Z2090⟩,⟨(R u88 Z2900 88),Z6184,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z502,Z3823,Z7487,Z502⟩,⟨Z1323,Z4756,Z1323,Z1323⟩,⟨Z2347,(R (R Z5367 u86 86) u96 96),Z2347,Z2347⟩,⟨(R Z3094 u44 44),Z6624,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z710,Z4142,(R (R Z7766 u34 34) u98 98),Z710⟩,⟨Z1503,(R Z5063 u84 84),Z1503,Z1503⟩,⟨(R u113 Z2533 113),Z5584,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3233 63),(R (R Z6842 u34 34) u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z157,Z3493,(R (R Z7108 u34 34) u98 98),Z157⟩,⟨(R Z965 u84 84),Z4332,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1897,(R (R Z5204 u84 84) u86 86),Z1897,Z1897⟩,⟨Z2768,Z5828,Z2768,Z2768⟩⟩,⟨⟨Z349,Z3680,Z7291,Z349⟩,⟨Z1236,(R Z4548 u96 96),Z1236,Z1236⟩,⟨Z2143,(R Z5301 u84 84),Z2143,Z2143⟩,⟨(R u113 Z2952 113),(R (R Z6312 u34 34) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z594 76),Z3861,Z7631,(R u76 Z594 76)⟩,⟨Z1366,(R Z4784 u86 86),Z1366,Z1366⟩,⟨(R u38 Z2363 38),(R (R Z5402 u86 86) u106 106),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u108 Z3114 108),Z6728,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z739 15),Z4188,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1519,(R Z5083 u86 86),Z1519,Z1519⟩,⟨(R u113 Z2571 113),(R Z5658 u96 96),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3256 127),Z6902,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3293 127),Z6943,(R u65 Z21 65)⟩,⟨(R u15 Z767 15),(R Z4236 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5134,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,(R Z5712 u96 96),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z225 65),Z3542,Z7176,(R u65 Z225 65)⟩,⟨Z1032,Z4420,Z1032,Z1032⟩,⟨(R u104 Z2004 104),(R (R Z5236 u84 84) u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2823 63),(R (R Z5915 u34 34) u98 98),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z406,Z3737,(R (R Z7356 u34 34) u98 98),Z406⟩,⟨Z1287,Z4648,Z1287,Z1287⟩,⟨(R u108 Z2274 108),(R (R Z5329 u86 86) u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3002,(R (R (R Z6494 u34 34) u94 94) u98 98),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z632 15),Z3980,(R (R (R Z7693 u34 34) u94 94) u98 98),(R u15 Z632 15)⟩,⟨Z1405,Z4845,Z1405,Z1405⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5525 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3165 127),Z6763,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,(R (R Z6995 u34 34) u98 98),(R u1 Z40 1)⟩,⟨Z864,(R Z4267 u86 86),Z864,Z864⟩,⟨Z1799,Z5154,Z1799,Z1799⟩,⟨Z2684,(R Z5748 u96 96),Z2684,Z2684⟩⟩,⟨⟨(R u38 Z262 38),Z3598,(R (R Z7217 u34 34) u98 98),(R u38 Z262 38)⟩,⟨Z1084,Z4484,Z1084,Z1084⟩,⟨(R u104 Z2076 104),(R (R Z5260 u84 84) u96 96),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6088,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z478,Z3767,(R Z7442 u94 94),Z478⟩,⟨Z1303,Z4708,Z1303,Z1303⟩,⟨Z2328,(R Z5351 u86 86),Z2328,Z2328⟩,⟨(R u127 Z3050 127),(R (R Z6554 u34 34) u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z689,Z4034,(R (R Z7742 u34 34) u98 98),Z689⟩,⟨Z1473,(R Z4885 u106 106),Z1473,Z1473⟩,⟨(R u49 Z2511 49),(R Z5567 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3211,Z6817,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3420,(R Z7042 u94 94),(R u65 Z117 65)⟩,⟨Z922,(R Z4302 u86 86),Z922,Z922⟩,⟨(R u104 Z1850 104),Z5191,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2738 113),Z5779,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3651,(R (R Z7249 u34 34) u98 98),(R u15 Z308 15)⟩,⟨(R u88 Z1161 88),(R Z4524 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2104,(R Z5286 u84 84),Z2104,Z2104⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6194 u34 34) u98 98),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z525 15),Z3829,(R (R (R Z7578 u34 34) u94 94) u98 98),(R u15 Z525 15)⟩,⟨Z1330,Z4764,Z1330,Z1330⟩,⟨Z2351,(R (R Z5371 u86 86) u96 96),Z2351,Z2351⟩,⟨Z3099,Z6696,Z3099,Z3099⟩⟩,⟨⟨Z719,Z4150,Z7791,Z719⟩,⟨Z1507,(R Z5069 u84 84),Z1507,Z1507⟩,⟨(R u113 Z2537 113),(R Z5598 u96 96),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3238 63),(R (R Z6847 u34 34) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z164,Z3500,(R Z7120 u94 94),Z164⟩,⟨Z972,Z4352,Z972,Z972⟩,⟨(R Z1919 u102 102),(R Z5210 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u38 Z2772 38),(R Z5846 u106 106),(R u38 Z2772 38),(R u38 Z2772 38)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3686,Z7298,(R (R Z376 u24 24) u40 40)⟩,⟨Z1248,(R Z4564 u106 106),Z1248,Z1248⟩,⟨(R (R Z2158 u34 34) u44 44),(R Z5306 u84 84),(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨(R u113 Z2958 113),(R (R Z6409 u34 34) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z3866,(R Z7641 u94 94),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1375,(R (R Z4788 u86 86) u96 96),Z1375,Z1375⟩,⟨Z2367,(R Z5413 u86 86),Z2367,Z2367⟩,⟨Z3119,(R Z6737 u94 94),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z744 79),(R Z4196 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1553,(R Z5087 u86 86),Z1553,Z1553⟩,⟨(R Z2593 u98 98),(R Z5662 u96 96),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R u127 Z3260 127),Z6908,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,(R Z6971 u94 94),(R u65 Z25 65)⟩,⟨(R u79 Z788 79),(R Z4244 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1765,(R Z5138 u96 96),Z1765,Z1765⟩,⟨Z2656,(R Z5716 u96 96),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z233 65),Z3557,Z7185,(R u65 Z233 65)⟩,⟨Z1048,Z4440,Z1048,Z1048⟩,⟨(R u104 Z2010 104),(R Z5243 u84 84),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2840 127),(R (R Z5991 u34 34) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3742,(R (R Z7361 u34 34) u98 98),(R u1 Z426 1)⟩,⟨Z1291,(R Z4664 u106 106),Z1291,Z1291⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5334 u86 86),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R Z3012 u106 106),(R Z6520 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z646 79),Z3992,(R Z7701 u94 94),(R u79 Z646 79)⟩,⟨(R Z1418 u12 12),(R Z4854 u96 96),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2454,(R Z5532 u96 96),Z2454,Z2454⟩,⟨Z3190,(R (R Z6769 u34 34) u98 98),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3372,(R (R Z7000 u34 34) u98 98),(R u65 Z63 65)⟩,⟨Z885,(R Z4274 u86 86),Z885,Z885⟩,⟨Z1812,Z5168,Z1812,Z1812⟩,⟨(R Z2696 u84 84),(R Z5752 u96 96),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u38 Z267 38),Z3614,(R (R Z7228 u34 34) u98 98),(R u38 Z267 38)⟩,⟨Z1094,Z4498,Z1094,Z1094⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5264 u84 84) u96 96),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 Z2888 104),Z6124,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z484,Z3774,(R (R Z7449 u34 34) u98 98),Z484⟩,⟨Z1307,Z4720,Z1307,Z1307⟩,⟨Z2338,(R Z5358 u86 86),Z2338,Z2338⟩,⟨(R u127 Z3061 127),(R (R Z6559 u34 34) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z694,Z4046,(R (R Z7747 u34 34) u98 98),Z694⟩,⟨Z1493,Z4897,Z1493,Z1493⟩,⟨(R u113 Z2525 113),(R Z5571 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3220,Z6826,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3456,(R (R Z7058 u34 34) u98 98),(R u65 Z128 65)⟩,⟨Z935,(R Z4310 u86 86),Z935,Z935⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R Z5195 u84 84) u86 86),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u113 Z2745 113),Z5785,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3660,(R (R Z7255 u34 34) u98 98),(R u79 Z331 79)⟩,⟨(R u88 Z1218 88),(R Z4536 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2109,(R (R Z5293 u84 84) u106 106),Z2109,Z2109⟩,⟨(R u49 Z2921 49),Z6232,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3842,(R (R Z7589 u34 34) u98 98),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1337 u94 94),(R Z4770 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2355,(R Z5378 u86 86),Z2355,Z2355⟩,⟨Z3106,Z6713,Z3106,Z3106⟩⟩,⟨⟨(R Z723 u94 94),(R Z4164 u106 106),Z7813,(R Z723 u94 94)⟩,⟨Z1511,(R Z5074 u86 86),Z1511,Z1511⟩,⟨(R u49 Z2542 49),Z5615,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3248 127),Z6879,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3510,(R (R Z7128 u34 34) u98 98),(R u76 Z172 76)⟩,⟨Z979,Z4366,Z979,Z979⟩,⟨(R u38 Z1932 38),(R Z5222 u84 84),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2790,(R Z5850 u106 106),Z2790,Z2790⟩⟩,⟨⟨Z380,Z3703,(R (R Z7322 u34 34) u98 98),Z380⟩,⟨Z1261,Z4575,Z1261,Z1261⟩,⟨Z2203,(R Z5310 u84 84),Z2203,Z2203⟩,⟨Z2978,Z6428,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z605 76),Z3875,(R (R Z7646 u34 34) u98 98),(R u76 Z605 76)⟩,⟨Z1388,(R Z4797 u86 86),Z1388,Z1388⟩,⟨Z2378,(R Z5417 u86 86),Z2378,Z2378⟩,⟨(R u63 Z3127 63),Z6745,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4200 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5108 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z5670,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3265 63),Z6917,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36821 ok36821)
