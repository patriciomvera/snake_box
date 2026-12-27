import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s39214 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023647) (lf 8117477196528920117260) (lf 57349)) (node (lf 1237135) (lf 12215148598) (lf 9003002001051137835064) (lf 1237135)) (node (lf 57730333745221) (lf 119858847760436) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315726437) (lf 122607492530226) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731907719) (lf 3195173) (lf 81369229721620) (lf 9731907719)) (node (lf 1071952929991475342) (lf 1135020368882270286) (lf 127550597431364) (lf 1071952929991475342)) (node (lf 14765629580) (lf 7896125296833490157620) (lf 14765629580) (lf 14765629580)) (node (lf 16040943787) (lf 108858899685446) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 3539279) (lf 891803991053746214) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 8265069165716397735952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134155184259220) (lf 9150593979034708475980) (lf 134155184259220) (lf 134155184259220)) (node (lf 66528306159669) (lf 630578721870413832) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12416376969) (lf 3277173) (lf 97862441009202) (lf 12416376969)) (node (lf 12685107357) (lf 12214255656) (lf 12685107357) (lf 12685107357)) (node (lf 105181121531399715726917660) (lf 122604942622732) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1153058410180968632) (lf 1044909887320686600) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 1335431) (lf 2105593) (lf 1098955282677858316) (lf 1335431)) (node (lf 160535408967684) (lf 15033983072) (lf 8560199080687033729084) (lf 160535408967684)) (node (lf 50033081294923) (lf 113263120072776) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449927751) (lf 990893079467360312) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624254603) (lf 3522863) (lf 81371108868116) (lf 13624254603)) (node (lf 11289920815357093109778) (lf 85771570872336) (lf 111057922818122) (lf 11289920815357093109778)) (node (lf 1071978770998018190) (lf 8855355989767643299894) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584211047) (lf 1099000918181838922) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570453523) (lf 3277145) (lf 801734197529428010) (lf 5570453523)) (node (lf 66524279136309) (lf 1080949679992406044) (lf 66524279136309) (lf 66524279136309)) (node (lf 999917328870719638) (lf 9150666042126304673878) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712114405) (lf 747672310840082440) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550643867) (lf 3359103) (lf 1044932977064869938) (lf 12550643867)) (node (lf 565315) (lf 963869282075574312) (lf 565315) (lf 565315)) (node (lf 16980353181) (lf 81370236518420) (lf 16980353181) (lf 16980353181)) (node (lf 16846119099) (lf 6567788564747913576460) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 172037) (lf 3211529) (lf 9002776801278559600660) (lf 172037)) (node (lf 7046766631) (lf 963877534721294388) (lf 1044938474891575356) (lf 7046766631)) (node (lf 8043708269824413548682) (lf 136353267253326) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500754985) (lf 1044957721713770556) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 86321394720907) (lf 3440955) (lf 6936777503711955402790) (lf 86321394720907)) (node (lf 3557187605) (lf 1134986279256391696) (lf 127550597431376) (lf 3557187605)) (node (lf 53331750395921) (lf 7896134315027861192776) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946257) (lf 1044950569250971730) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1243022085866012676) (lf 3490145) (lf 93464394498090) (lf 1243022085866012676)) (node (lf 2039993) (lf 7379508363183486566428) (lf 2039993) (lf 2039993)) (node (lf 67626072694859) (lf 1004406080123928584) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577880279) (lf 9002812823478508863496) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127537679366701088780) (lf 89620666974236) (lf 945857082321043512) (lf 85837127537679366701088780)) (node (lf 56630151012359) (lf 1117002666804314152) (lf 56630151012359) (lf 56630151012359)) (node (lf 70925010280529) (lf 1004411579695415334) (lf 70925010280529) (lf 70925010280529)) (node (lf 139105067245789) (lf 9002812825677532119052) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 11208302727) (lf 3195157) (lf 7748461254658811691028) (lf 11208302727)) (node (lf 837765199679471754) (lf 1008916278633300040) (lf 115454224498756) (lf 837765199679471754)) (node (lf 59928820162629) (lf 7527082325669036064814) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 122610311200836) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3154255887) (lf 3227975) (lf 828753598149492774) (lf 3154255887)) (node (lf 134702859460787) (lf 8855247882485865283600) (lf 134702859460787) (lf 134702859460787)) (node (lf 102158438020456222074355730) (lf 9150666034429723279432) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332435) (lf 122610311331932) (lf 8255332435) (lf 8255332435))) (node (node (lf 12147925125) (lf 3195245) (lf 7748461271151486107698) (lf 12147925125)) (node (lf 138001260109979) (lf 8265069172313467502620) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029675162) (lf 1098953083654496264) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955258445950943288) (lf 909801896486141960) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 990895282651873420) (lf 1597480) (lf 9002920936257845018680) (lf 990895282651873420)) (node (lf 8486466154191170060422) (lf 1117015860944044072) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892581) (lf 1004411579963850794) (lf 1892581) (lf 1892581)) (node (lf 1007735) (lf 891789696731480076) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 90119) (lf 8658067577) (lf 990868890010124300) (lf 90119)) (node (lf 2214830097) (lf 13423108168) (lf 891816085010546748) (lf 2214830097)) (node (lf 48933703852041) (lf 138550545711156) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852630117) (lf 1004423675128807474) (lf 7852630117) (lf 7852630117))) (node (node (lf 13490004101) (lf 3326245) (lf 1098959680724041748) (lf 13490004101)) (node (lf 1974417) (lf 1117010368419266646) (lf 9002920943954426413126) (lf 1974417)) (node (lf 61028197556295) (lf 7896134304032744914996) (lf 61028197556295) (lf 61028197556295)) (node (lf 1126030764498567338) (lf 111057050402890) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10035389081661512728588) (lf 3260753) (lf 990883183661285414) (lf 10035389081661512728588)) (node (lf 135802102669491) (lf 8265105194513416765456) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254355) (lf 8265105228598277226574) (lf 65426915254355) (lf 65426915254355)) (node (lf 112434676557187077582389300) (lf 6936642379230459625480) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12349259924) (lf 3375481) (lf 7453376416366379712562) (lf 12349259924)) (node (lf 16980091061) (lf 13825065000) (lf 16980091061) (lf 16980091061)) (node (lf 16980353243) (lf 1004400583371014164) (lf 16980353243) (lf 16980353243)) (node (lf 8389615675) (lf 1044909887589253128) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597579) (lf 3162371) (lf 747678906567671828) (lf 1597579)) (node (lf 56628003282983) (lf 16644595832) (lf 103361341423676) (lf 56628003282983)) (node (lf 99739700883462732043010058) (lf 131954818023496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040927463) (lf 122607895412792) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624369291) (lf 3391797) (lf 990873288056700948) (lf 13624369291)) (node (lf 6863008549520194945170) (lf 9150287701274697891856) (lf 111057922883658) (lf 6863008549520194945170)) (node (lf 62127843434573) (lf 7527172404258653405242) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194347) (lf 14965997648) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 3391835) (lf 7305739408983605051434) (lf 12013707411)) (node (lf 1405189058262908980) (lf 98966515908636) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 53332287348809) (lf 9150666047623862812768) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549813) (lf 9002758780282980319240) (lf 16980549813) (lf 16980549813))) (node (node (lf 12550627467) (lf 3506559) (lf 1044932977333436466) (lf 12550627467)) (node (lf 1630403) (lf 900819985864507432) (lf 1630403) (lf 1630403)) (node (lf 794719) (lf 1044957719029415956) (lf 794719) (lf 794719)) (node (lf 68727732019261) (lf 7453232280287582666764) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 10000343173) (lf 3440907) (lf 7305712375291212873748) (lf 10000343173)) (node (lf 7046897705) (lf 1135014320561684532) (lf 108857020432452) (lf 7046897705)) (node (lf 1679437) (lf 136353804124246) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 108858027065412) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112709673787525) (lf 3244349) (lf 801731999043043366) (lf 112709673787525)) (node (lf 3825639445) (lf 109960827043856) (lf 1098993765584830546) (lf 3825639445)) (node (lf 62127843385361) (lf 9150512912042392404040) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577312605488510992464) (lf 1098993765584724050) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147925139) (lf 3195235) (lf 990885382684540970) (lf 12147925139)) (node (lf 67623924949035) (lf 8855256896282189807644) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357961242) (lf 909801897895477256) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577650871) (lf 828737104132898824) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736230924) (lf 13087506460) (lf 101162318069816) (lf 85837127663781805736230924)) (node (lf 98531217785703672605851654) (lf 1008918473160097832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101313244) (lf 122606687289382) (lf 15101313244) (lf 15101313244)) (node (lf 141304224719037) (lf 828739302619283468) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11208417415) (lf 3326229) (lf 828743702544842772) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 927853686511222860) (lf 7248412740) (lf 8633913991695749628042)) (node (lf 59928820162573) (lf 7379517383576880857140) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117024664621465828) (lf 14966161476) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5301985295) (lf 3457353) (lf 846767994779959334) (lf 5301985295)) (node (lf 134702591025301) (lf 8043681215233716191248) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309248211) (lf 8265069198701746569292) (lf 16309248211) (lf 16309248211)) (node (lf 16577896691) (lf 127558314983528) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838921751) (lf 3342701) (lf 828760195219259442) (lf 5838921751)) (node (lf 1126003273486450842) (lf 8855401011470265925660) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332555817037) (lf 1004400582834143244) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905775554793) (lf 74774039003144) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270351) (lf 113260637044776) (lf 1044936275599687736) (lf 270351)) (node (lf 48933166964805) (lf 109962840309806) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876131) (lf 1004423674591936554) (lf 1876131) (lf 1876131)) (node (lf 974959) (lf 76971720081420) (lf 974959) (lf 974959))))) (node (node (node (node (lf 9518817189505810874372) (lf 8658034785) (lf 945832894810177548) (lf 9518817189505810874372)) (node (lf 1400995) (lf 13825761358) (lf 103361341325372) (lf 1400995)) (node (lf 128106595147913) (lf 123157516910646) (lf 128106595147913) (lf 128106595147913)) (node (lf 958565) (lf 1004406083345154104) (lf 958565) (lf 958565))) (node (node (lf 2885787659) (lf 3162411) (lf 8560181044298291658772) (lf 2885787659)) (node (lf 30240126951443) (lf 1080983770423492698) (lf 1098987168514834502) (lf 30240126951443)) (node (lf 100949364644900102929432590) (lf 8265105214304626065460) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824881924623630630988) (lf 122609103208522) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9731956873) (lf 3277139) (lf 1044926379995103270) (lf 9731956873)) (node (lf 135801968418983) (lf 8855446040869469945872) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254295) (lf 8855446074954330406990) (lf 65426915254295) (lf 65426915254295)) (node (lf 13724936103172250566708) (lf 8559955857719852957704) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1946378259) (lf 3506553) (lf 8560181060790966075442) (lf 1946378259)) (node (lf 516151) (lf 16107044904) (lf 516151) (lf 516151)) (node (lf 15101305037) (lf 1004406080929234964) (lf 15101305037) (lf 15101305037)) (node (lf 16980599027) (lf 6789068428839538032652) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1089541) (lf 3252619) (lf 9002758786880050085908) (lf 1089541)) (node (lf 10847144912192706764806) (lf 918841538044854318) (lf 8560235109484052758588) (lf 10847144912192706764806)) (node (lf 129206509478091) (lf 117661435084876) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911047) (lf 1004411581171810364) (lf 16040911047) (lf 16040911047))) (node (node (lf 15944059559947) (lf 3473719) (lf 8560280123490093989908) (lf 15944059559947)) (node (lf 8929061901273685835922) (lf 819734300642836496) (lf 115455969345616) (lf 8929061901273685835922)) (node (lf 44535523123217) (lf 8265069188806141919290) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040943823) (lf 127558314950736) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013756563) (lf 3277149) (lf 828755795830571050) (lf 12013756563)) (node (lf 12416639157) (lf 112160655638556) (lf 12416639157) (lf 12416639157)) (node (lf 12691900407449987498056) (lf 122608163479612) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8121147479) (lf 765686708812726280) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286173) (lf 878300893047848976) (lf 846777890384609336) (lf 1286173)) (node (lf 11953832472922519257092) (lf 1135007169977434152) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1843423) (lf 1098959680724262932) (lf 1843423) (lf 1843423)) (node (lf 68727329235005) (lf 747674511205515276) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1543577607) (lf 3326221) (lf 8560090972305744085012) (lf 1543577607)) (node (lf 1342130966965370923) (lf 1135014320695902262) (lf 108858899480644) (lf 1342130966965370923)) (node (lf 44535388921869) (lf 138553095848026) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807456308923179341512744) (lf 5369266239) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7526974222789667537028) (lf 3178821) (lf 6936804525309719674918) (lf 7526974222789667537028)) (node (lf 7852236853) (lf 123154966773776) (lf 1099005860212736104) (lf 7852236853)) (node (lf 1728595) (lf 9150548940839411433544) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 127550328922200) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537312389) (lf 3506535) (lf 990885382684606506) (lf 10537312389)) (node (lf 103916399648939) (lf 8265042150715703230492) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733439131) (lf 1004418174752014344) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528440295513) (lf 846751501300236296) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 121506572230797) (lf 918841536836894748) (lf 891813887195267128) (lf 121506572230797)) (node (lf 113812943986823) (lf 1008919572671741992) (lf 113812943986823) (lf 113812943986823)) (node (lf 843877) (lf 122606687453222) (lf 843877) (lf 843877)) (node (lf 1153060609606975676) (lf 828739304498331660) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1122313) (lf 3490077) (lf 7453331363877431509012) (lf 1122313)) (node (lf 11142328850567594819598) (lf 1008918479804039244) (lf 115455969345604) (lf 11142328850567594819598)) (node (lf 59929625468941) (lf 7527172400960118521908) (lf 59929625468941) (lf 59929625468941)) (node (lf 1117024664621449416) (lf 108858027147334) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 11745222795) (lf 3260747) (lf 846767996659007526) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 7600977371862391160848) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443482323) (lf 8265105227498765598796) (lf 16443482323) (lf 16443482323)) (node (lf 16577880275) (lf 6124949611188743929864) (lf 16577880275) (lf 16577880275))) (node (node (lf 1761431) (lf 3457393) (lf 846774592386596914) (lf 1761431)) (node (lf 33539064504349) (lf 9298140883638609985564) (lf 33539064504349) (lf 33539064504349)) (node (lf 51133398229021) (lf 1004411577950584844) (lf 51133398229021) (lf 51133398229021)) (node (lf 141303956283577) (lf 8560181037701221892104) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 778267) (lf 123156241842216) (lf 8560235107285029503032) (lf 778267)) (node (lf 57729796874311) (lf 131953073193006) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892515) (lf 1099000916034355242) (lf 1892515) (lf 1892515)) (node (lf 2105595) (lf 1098955282677530636) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1335429) (lf 17249050849) (lf 76973062422540) (lf 1335429)) (node (lf 160532187643908) (lf 14631067738) (lf 8560181066288524214332) (lf 160532187643908)) (node (lf 127556839325832) (lf 109963645616186) (lf 127556839325832) (lf 127556839325832)) (node (lf 1892455) (lf 1004413779926663224) (lf 1892455) (lf 1892455))) (node (node (lf 80396297311661228071944203) (lf 3359023) (lf 9002920916466635718676) (lf 80396297311661228071944203)) (node (lf 63225878437907) (lf 1080987068958376032) (lf 9003056051943247773766) (lf 63225878437907)) (node (lf 131405532684431) (lf 7896107283534492270646) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788191944845590604) (lf 1044957722653294666) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3422724115) (lf 3473751) (lf 9003056034351061729318) (lf 3422724115)) (node (lf 1107986675685179542) (lf 10469310492) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804116164807) (lf 8265123247394833252438) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549875) (lf 6936723444023752441864) (lf 16980549875) (lf 16980549875))) (node (node (lf 3959644171) (lf 3391869) (lf 1044932977064804402) (lf 3959644171)) (node (lf 2105533) (lf 819754091852234792) (lf 2105533) (lf 2105533)) (node (lf 123709890863261) (lf 1004413777510744084) (lf 123709890863261) (lf 123709890863261)) (node (lf 16846315739) (lf 666609716033650700) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 4630585349) (lf 3326211) (lf 765693305882492948) (lf 4630585349)) (node (lf 1035927981061849222) (lf 878304193998700596) (lf 103361341489212) (lf 1035927981061849222)) (node (lf 129207314800843) (lf 136353133035596) (lf 129207314800843) (lf 129207314800843)) (node (lf 15503777959) (lf 1004418178241675324) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797105876965343236) (lf 3277113) (lf 765703200681836582) (lf 9887797105876965343236)) (node (lf 64325255864371) (lf 963849490866176016) (lf 134148203937872) (lf 64325255864371)) (node (lf 53331750395977) (lf 8265060189303468556360) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040714415) (lf 134155384815696) (lf 16040714415) (lf 16040714415))) (node (node (lf 1220629) (lf 3375457) (lf 846770194340085802) (lf 1220629)) (node (lf 16711622839) (lf 123155772080156) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 1004384089891045384) (lf 1794139) (lf 1794139)) (node (lf 16712130803) (lf 7305712368694143107080) (lf 16712130803) (lf 16712130803))) (node (node (lf 51129237020685) (lf 981891930814890000) (lf 9002857885863061717048) (lf 51129237020685)) (node (lf 1630279) (lf 927851479636181032) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 1004403883113906214) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658288700) (lf 801717704049704972) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4765048839) (lf 3490065) (lf 828743699860488212) (lf 4765048839)) (node (lf 102816082649227) (lf 1135014320964337722) (lf 111056580591684) (lf 102816082649227)) (node (lf 59929625469003) (lf 136355548954736) (lf 59929625469003) (lf 59929625469003)) (node (lf 136905372803303) (lf 122609640030276) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918820095555379332) (lf 3293509) (lf 7748461264554416341030) (lf 918820095555379332)) (node (lf 103916265447603) (lf 7379508356586416799760) (lf 103916265447603) (lf 103916265447603)) (node (lf 12470512453668972421186) (lf 9298140907827865796680) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986913395) (lf 134148203995224) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220741) (lf 3260777) (lf 828760192534904882) (lf 1220741)) (node (lf 138001394393259) (lf 8043699236229295472668) (lf 138001394393259) (lf 138001394393259)) (node (lf 120410684874907) (lf 1004423672310235144) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528305946681) (lf 8560136001704948105224) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121508719730829) (lf 1116999920441557020) (lf 7748542339243313807416) (lf 121508719730829)) (node (lf 118211393151111) (lf 1135024762163740712) (lf 118211393151111) (lf 118211393151111)) (node (lf 942183) (lf 1004403883382341674) (lf 942183) (lf 942183)) (node (lf 1153060609204125884) (lf 846753701665669132) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 9740061023700435124228) (lf 3473695) (lf 8560136008302017871892) (lf 9740061023700435124228)) (node (lf 11745419407) (lf 1135019269370642508) (lf 7248478276) (lf 11745419407)) (node (lf 120960038027404) (lf 8265042163909842763828) (lf 120960038027404) (lf 120960038027404)) (node (lf 7449960523) (lf 122608834773062) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892968591) (lf 3408207) (lf 91265371242534) (lf 13892968591)) (node (lf 1499191) (lf 8855355968876922372112) (lf 1499191) (lf 1499191)) (node (lf 16376365266) (lf 8855419052257054507084) (lf 16376365266) (lf 16376365266)) (node (lf 16309182643) (lf 7453115184498247565320) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642887) (lf 3424627) (lf 9002857882564526833714) (lf 14429642887)) (node (lf 1423205656064114740) (lf 9298239962830412316700) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 68725987057693) (lf 990868890211549196) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445854497302812360888) (lf 990866690986868744) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86441664369572614215221262) (lf 11678277678) (lf 101162318233656) (lf 86441664369572614215221262)) (node (lf 57729259986953) (lf 109963242962996) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990851) (lf 122607492431922) (lf 1990851) (lf 1990851)) (node (lf 2056439) (lf 9002902897670079692812) (lf 2056439) (lf 2056439)))))) (node (node (node (node (node (lf 90117) (lf 1958111) (lf 8560199054298754662412) (lf 90117)) (node (lf 1826967) (lf 12214362166) (lf 1044936275868319800) (lf 1826967)) (node (lf 48933166948361) (lf 123157382692916) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852597349) (lf 1004418177570586674) (lf 7852597349) (lf 7852597349))) (node (node (lf 110510650499207) (lf 3227941) (lf 945837291111743508) (lf 110510650499207)) (node (lf 1433745) (lf 981902379597906006) (lf 1099005860212703300) (lf 1433745)) (node (lf 1695823) (lf 8043699249423435006004) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 122608834936902) (lf 16846250187) (lf 16846250187))) (node (node (lf 44532435656717) (lf 3178833) (lf 909818391442309158) (lf 44532435656717)) (node (lf 93696104730989123407757334) (lf 8855364976076177129488) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16376365204) (lf 9298167931624653324364) (lf 16376365204) (lf 16376365204)) (node (lf 68727329415221) (lf 6124985639985762959368) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12416360585) (lf 3309941) (lf 1044932977064706098) (lf 12416360585)) (node (lf 16980091067) (lf 12482723880) (lf 16980091067) (lf 16980091067)) (node (lf 15101305051) (lf 1098955282677751820) (lf 15101305051) (lf 15101305051)) (node (lf 2056315) (lf 74774039166984) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597575) (lf 17248952545) (lf 6567788569145960087572) (lf 1597575)) (node (lf 1368103) (lf 16107462768) (lf 103359999246396) (lf 1368103)) (node (lf 58829979639883) (lf 117661166649416) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798663) (lf 1004423675531460664) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476787339) (lf 3162419) (lf 1098959680724140052) (lf 11476787339)) (node (lf 102816619602099) (lf 7379400270195359711248) (lf 945866979670638666) (lf 102816619602099)) (node (lf 8781650092016033906830) (lf 8265069186607118663734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 115455096930384) (lf 7584211023) (lf 7584211023))) (node (node (lf 82814444134824463330082835) (lf 3293529) (lf 8560090984400371990570) (lf 82814444134824463330082835)) (node (lf 66524279136297) (lf 1116978477548240924) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108007568553951382) (lf 8855446081551400173658) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641205941) (lf 8117315064743311228936) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14698127515) (lf 3383707) (lf 97863783350322) (lf 14698127515)) (node (lf 581699) (lf 1008905279020367912) (lf 581699) (lf 581699)) (node (lf 139103053652125) (lf 122605479329812) (lf 139103053652125) (lf 139103053652125)) (node (lf 9298289549712696230074) (lf 6789149493632830849036) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4630683653) (lf 3227913) (lf 6789203541226405904404) (lf 4630683653)) (node (lf 57728185999399) (lf 981891933230809140) (lf 9003056046445689634876) (lf 57728185999399)) (node (lf 8634004080183119200394) (lf 138552290541646) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642341) (lf 103361341546556) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112709673787531) (lf 3506491) (lf 801731997700866086) (lf 112709673787531)) (node (lf 7852171315) (lf 98965710602256) (lf 1099005860212703312) (lf 7852171315)) (node (lf 62127843418129) (lf 8043708267617806041160) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722695761) (lf 1044957723190165586) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10182836931262867980292) (lf 3514795) (lf 1044928579018194986) (lf 10182836931262867980292)) (node (lf 1531963) (lf 7527082315773431414812) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 74773166587912) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577880247) (lf 6936804508817045258248) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663781805736280084) (lf 107212853018652) (lf 101160975892536) (lf 85837127663781805736280084)) (node (lf 56630687883271) (lf 1135017065582231592) (lf 56630687883271) (lf 56630687883271)) (node (lf 106390194929471084095537184) (lf 1004413778718703654) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139105067245757) (lf 828739301813977100) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13355786375) (lf 3227925) (lf 828743701202665492) (lf 13355786375)) (node (lf 1053944579064422562) (lf 1008916280780783688) (lf 5906235460) (lf 1053944579064422562)) (node (lf 44535388872717) (lf 7527172397661583638574) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 127550328922180) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5301739535) (lf 3260743) (lf 9002839861568947552294) (lf 5301739535)) (node (lf 134702322573461) (lf 7527091316375616405520) (lf 134702322573461) (lf 134702322573461)) (node (lf 14698602707) (lf 9298276015816687157320) (lf 14698602707) (lf 14698602707)) (node (lf 8255332403) (lf 1098999263142862940) (lf 8255332403) (lf 8255332403))) (node (node (lf 1237015) (lf 3244397) (lf 828760193877082162) (lf 1237015)) (node (lf 138001260044443) (lf 8855364982673246896156) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956933029609626) (lf 1099000913752653832) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 113643749955258445950812216) (lf 74772159954952) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 990895282651824268) (lf 100066497314856) (lf 945857082321141816) (lf 990895282651824268)) (node (lf 8486466157489704943750) (lf 1135030259721961512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925349) (lf 93464864358442) (lf 1925349) (lf 1925349)) (node (lf 1007727) (lf 909804095509397516) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 155655) (lf 8658067569) (lf 1044912086343876620) (lf 155655)) (node (lf 6509830173) (lf 13423370312) (lf 103359462277180) (lf 6509830173)) (node (lf 57729796874249) (lf 102266795671606) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 1044957721042681906) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490069641) (lf 3162407) (lf 7453376399873705295892) (lf 13490069641)) (node (lf 16107552912) (lf 1135024766928781398) (lf 108857557385286) (lf 16107552912)) (node (lf 43435743043599) (lf 8265069185507607035956) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930667) (lf 122609103142986) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10035389081661512728584) (lf 3162451) (lf 1044926379995037734) (lf 10035389081661512728584)) (node (lf 101717107859607) (lf 8855401004873196158992) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587159) (lf 8855401038958056620110) (lf 48934106587159) (lf 48934106587159)) (node (lf 13724936103172250681396) (lf 666607516205088776) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12349259912) (lf 3424633) (lf 891810588123512882) (lf 12349259912)) (node (lf 16980091037) (lf 14362001448) (lf 16980091037) (lf 16980091037)) (node (lf 14832853149) (lf 828743701672427540) (lf 14832853149) (lf 14832853149)) (node (lf 8255332443) (lf 9003056017858387312648) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 1335443) (lf 3187075) (lf 747678907372978196) (lf 1335443)) (node (lf 56628540137479) (lf 16912769148) (lf 1098981670956695612) (lf 56628540137479)) (node (lf 99740291179273090748661770) (lf 136352864600136) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577798375) (lf 1099000916973879352) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3424565) (lf 1044916484390453268) (lf 13624500363)) (node (lf 8929061901273753084066) (lf 9297861653864642740240) (lf 1098989367538155594) (lf 8929061901273753084066)) (node (lf 44535523155985) (lf 8265042167208377647162) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194343) (lf 120952655151184) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 3473755) (lf 7453313361573549899818) (lf 14161191059)) (node (lf 11511308765289750364200) (lf 100066027552796) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 66526963769431) (lf 9298240000213807661152) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443547829) (lf 6789167505832317108232) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698111115) (lf 3539327) (lf 9003056040948131495986) (lf 14698111115)) (node (lf 1663171) (lf 918834384642424872) (lf 1663171) (lf 1663171)) (node (lf 778331) (lf 81371108990996) (lf 778331) (lf 778331)) (node (lf 70926889558125) (lf 747674509326467084) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 10000375941) (lf 3178765) (lf 801722102901522452) (lf 10000375941)) (node (lf 7046766601) (lf 918841538581725238) (lf 945864778902454340) (lf 7046766601)) (node (lf 44535388921925) (lf 123159932829786) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129453998121) (lf 122608834625604) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112710479126669) (lf 3277117) (lf 8560090982201348735014) (lf 112710479126669)) (node (lf 7852204085) (lf 112159850332176) (lf 127550597431384) (lf 7852204085)) (node (lf 62128917192721) (lf 8043744296414825070664) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577380161132323242064) (lf 1099000918718709842) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1220755) (lf 3309923) (lf 1044928579018293290) (lf 1220755)) (node (lf 94905178124558541550665770) (lf 7379535384781250838556) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357895706) (lf 74773166686216) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9150697582724241866934) (lf 8560117987306438590472) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86322065875085) (lf 878297595318222876) (lf 1098979471933341752) (lf 86322065875085)) (node (lf 98531217821732469624815622) (lf 1080976068271767592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140752589668572) (lf 1004423674323501094) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224522429) (lf 7748461250260765179916) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13355901063) (lf 3375389) (lf 9002839851673342902292) (lf 13355901063)) (node (lf 1433647) (lf 963882483530252364) (lf 134148203872324) (lf 1433647)) (node (lf 59929625468997) (lf 7527091336166825705524) (lf 59929625468997) (lf 59929625468997)) (node (lf 1080992019110461640) (lf 134148203995204) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731956875) (lf 3162443) (lf 846767995316830246) (lf 9731956875)) (node (lf 134702859460757) (lf 8265042144118633463824) (lf 134702859460757) (lf 134702859460757)) (node (lf 14698569875) (lf 8855365009061525962828) (lf 14698569875) (lf 14698569875)) (node (lf 16846332147) (lf 1099005867393450088) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237139) (lf 3285391) (lf 9002839868166017318962) (lf 1237139)) (node (lf 1126003273486385306) (lf 9298122869240100470812) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 68725987057755) (lf 1004403881369075724) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775554745) (lf 1098953083654275080) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 778273) (lf 117658683621416) (lf 101162318168120) (lf 778273)) (node (lf 57729259987013) (lf 112161863598126) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925351) (lf 1044957720505810986) (lf 1925351) (lf 1925351)) (node (lf 974943) (lf 990868890010025996) (lf 974943) (lf 974943))))) (node (node (node (node (lf 1106053) (lf 8657969249) (lf 9002956940865608237068) (lf 1106053)) (node (lf 1466531) (lf 13826023502) (lf 1098981670956597308) (lf 1466531)) (node (lf 15570903238) (lf 131953610063926) (lf 15570903238) (lf 15570903238)) (node (lf 827461) (lf 101161445654584) (lf 827461) (lf 827461))) (node (node (lf 5033271307) (lf 3244331) (lf 9002902902068126203924) (lf 5033271307)) (node (lf 63225610018867) (lf 1117012567442522202) (lf 1044943972181147718) (lf 63225610018867)) (node (lf 131405532717255) (lf 8855401024664405458996) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314408036) (lf 990902975072010314) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731940489) (lf 3342675) (lf 1098969576328855590) (lf 9731940489)) (node (lf 828762948696850582) (lf 9150593946049359642640) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 47834326425623) (lf 9150593980134220103758) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028083) (lf 9002677715489687502856) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3959660571) (lf 3187075) (lf 9002902918560800620594) (lf 3959660571)) (node (lf 516143) (lf 16643981352) (lf 516143) (lf 516143)) (node (lf 16980386013) (lf 81370236354580) (lf 16980386013) (lf 16980386013)) (node (lf 16980599019) (lf 6936642381429482881036) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 872488965) (lf 3285391) (lf 6789167512429386874900) (lf 872488965)) (node (lf 819750800901554310) (lf 963877534318641198) (lf 945859283089244220) (lf 819750800901554310)) (node (lf 113813212455051) (lf 119860458373196) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911015) (lf 1004413780195098684) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559941) (lf 3506487) (lf 1044916484659019796) (lf 15944059559941)) (node (lf 1482805) (lf 900799095143464976) (lf 120952453791824) (lf 1482805)) (node (lf 62128917192783) (lf 8265105217603160948794) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943791) (lf 7248535632) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161240211) (lf 3293533) (lf 8117396148228301717546) (lf 14161240211)) (node (lf 136901614297269) (lf 113260167282716) (lf 136901614297269) (lf 136901614297269)) (node (lf 1549291054346977352) (lf 14965833791) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 8121147447) (lf 8560054936911655288840) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129237069845) (lf 918841536031588368) (lf 846777890921480248) (lf 51129237069845)) (node (lf 97926681079912863791333380) (lf 900822184887795752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827035) (lf 1099000914557960212) (lf 1827035) (lf 1827035)) (node (lf 68726792364093) (lf 765688907835981836) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2617319431) (lf 3375377) (lf 801722104780570644) (lf 2617319431)) (node (lf 1342130966160039946) (lf 918841538850160698) (lf 1098987168514752580) (lf 1342130966160039946)) (node (lf 51132458688581) (lf 131956428636256) (lf 51132458688581) (lf 51132458688581)) (node (lf 108807751456828358694338600) (lf 6375997508) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 918813498284261508) (lf 3195205) (lf 828753595465138214) (lf 918813498284261508)) (node (lf 64325524299797) (lf 131951059927056) (lf 64325524299797) (lf 64325524299797)) (node (lf 63228026216531) (lf 9298122893429356281928) (lf 63228026216531) (lf 63228026216531)) (node (lf 17248952553) (lf 127558314950744) (lf 17248952553) (lf 17248952553))) (node (node (lf 12147990677) (lf 3178857) (lf 1098971775352111146) (lf 12147990677)) (node (lf 103916399648923) (lf 8855337961075482624028) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139083) (lf 74773166751752) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926621122617) (lf 7453331357280361742344) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 103914386137229) (lf 963877533110681628) (lf 8560181064089500958776) (lf 103914386137229)) (node (lf 127008023060679) (lf 1080977167783411752) (lf 127008023060679) (lf 127008023060679)) (node (lf 876645) (lf 1098969576328912934) (lf 876645) (lf 876645)) (node (lf 9445872513900345000124) (lf 9002839847275296391180) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 22541129293831) (lf 3522845) (lf 846758099175309332) (lf 22541129293831)) (node (lf 11745452199) (lf 1080976071694614604) (lf 1098993765584617540) (lf 11745452199)) (node (lf 100344827939109294114947084) (lf 7600959377255090946100) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925227) (lf 122608834707526) (lf 1925227) (lf 1925227))) (node (node (lf 13892706443) (lf 3342667) (lf 9002857875967457067046) (lf 13892706443)) (node (lf 1098979476296319124) (lf 7896125277042280857616) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832787605) (lf 8855401037858544992332) (lf 14832787605) (lf 14832787605)) (node (lf 16577880243) (lf 6789032397843495747592) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159251) (lf 3482023) (lf 8117414167024857743410) (lf 12282159251)) (node (lf 68723570860085) (lf 8855446047466539712540) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605853) (lf 76972189941772) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905641238713) (lf 9002902895471056437256) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 188431) (lf 123158389325864) (lf 945857084065988664) (lf 188431)) (node (lf 44535120453641) (lf 138550143057966) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990891) (lf 1004403883919212594) (lf 1990891) (lf 1990891)) (node (lf 2105591) (lf 7453376395475658784780) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1597573) (lf 2105597) (lf 8560280119092047478796) (lf 1597573)) (node (lf 160535408967720) (lf 14631329882) (lf 891816087560699964) (lf 160535408967720)) (node (lf 127556839325832) (lf 112162668904506) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449944167) (lf 122607895183416) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3440943) (lf 81369766690836) (lf 9597722763)) (node (lf 11289668611578937106450) (lf 1117015865977405536) (lf 1098987168515063878) (lf 11289668611578937106450)) (node (lf 1071978770998051014) (lf 8265042165009354391606) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13429788193594314358860) (lf 111057922941002) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 5570207763) (lf 3490135) (lf 1098969576329019430) (lf 5570207763)) (node (lf 1107986125593821334) (lf 819740897712603164) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 118211661586583) (lf 8855446079352376918102) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662517) (lf 747672309497905160) (lf 16443662517) (lf 16443662517))) (node (node (lf 6107389979) (lf 3416479) (lf 97863783284786) (lf 6107389979)) (node (lf 2105529) (lf 900818886352863272) (lf 2105529) (lf 2105529)) (node (lf 139103322218653) (lf 81370236452884) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846315707) (lf 7748299120674179547148) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 7748398204264028389396) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 900827139937992756) (lf 1098981670956761148) (lf 8486322024707295297670)) (node (lf 120410416439435) (lf 138552156323916) (lf 120410416439435) (lf 120410416439435)) (node (lf 9076870068535266164902) (lf 122608163684412) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797112474236461066) (lf 3326265) (lf 765703201487142950) (lf 9887797112474236461066)) (node (lf 4094074931) (lf 1008885487810969616) (lf 1044956066809086032) (lf 4094074931)) (node (lf 62127843418185) (lf 8855355999663247949896) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855513644349823500462) (lf 115455096979538) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 29139004465171) (lf 3408225) (lf 8560136020396645777450) (lf 29139004465171)) (node (lf 1515701) (lf 131951865233436) (lf 1515701) (lf 1515701)) (node (lf 51133398278219) (lf 1004393985495842824) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130791) (lf 801715505831755784) (lf 16712130791) (lf 16712130791))) (node (node (lf 51131384569877) (lf 1008895936393117712) (lf 891813885987291192) (lf 51131384569877)) (node (lf 47834058006599) (lf 963880277192015912) (lf 47834058006599) (lf 47834058006599)) (node (lf 53332555800657) (lf 1004406082137194534) (lf 53332555800657) (lf 53332555800657)) (node (lf 114852675792889672121417788) (lf 7305712370893166362636) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 79187223900077411688054791) (lf 3522833) (lf 7305739396888977145876) (lf 79187223900077411688054791)) (node (lf 129205167055019) (lf 918844288233209928) (lf 990902974870536260) (lf 129205167055019)) (node (lf 51132458688525) (lf 138554572243056) (lf 51132458688525) (lf 51132458688525)) (node (lf 132506789404873) (lf 6376063044) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1171471) (lf 3342661) (lf 828753596807315494) (lf 1171471)) (node (lf 101716973740181) (lf 7527082309176361648144) (lf 101716973740181) (lf 101716973740181)) (node (lf 12470404365078690807826) (lf 8855446071655795523656) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7852679251) (lf 134155384815704) (lf 7852679251) (lf 7852679251))) (node (node (lf 1482901) (lf 3309929) (lf 7305739413381651562546) (lf 1482901)) (node (lf 138001394393243) (lf 8265060165114212745244) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003407790235) (lf 1044957718224109576) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926621024345) (lf 846751503984590856) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 846763051944411276) (lf 1135014318951071772) (lf 909828285704781880) (lf 846763051944411276)) (node (lf 8486466157489772093634) (lf 1008926169741606952) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 843843) (lf 1004406082405629994) (lf 843843) (lf 843843)) (node (lf 1056891) (lf 8560136003903971360780) (lf 1056891) (lf 1056891)))) (node (node (node (lf 9740205138888510980100) (lf 3490079) (lf 846758101054357524) (lf 9740205138888510980100)) (node (lf 16040452263) (lf 1008919577168183374) (lf 134148203937860) (lf 16040452263)) (node (lf 13758972044) (lf 8855337974269622157364) (lf 13758972044) (lf 13758972044)) (node (lf 8255266891) (lf 1004423676470984774) (lf 8255266891) (lf 8255266891))) (node (node (lf 7600842263877932630150) (lf 3440975) (lf 1044926379994939430) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 9150503874056812068880) (lf 31339772796967) (lf 31339772796967)) (node (lf 14765670548) (lf 9150566957436944203852) (lf 14765670548) (lf 14765670548)) (node (lf 9224480056519836713138) (lf 630578719991365640) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429905047) (lf 3539315) (lf 891810587452407858) (lf 14429905047)) (node (lf 11658900734477227950108) (lf 9298275991627431346204) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 68725718491165) (lf 1004423672578670604) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153058410315284664) (lf 1044909887320621064) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269911) (lf 12080930868) (lf 1098979471933505592) (lf 1269911)) (node (lf 48933703852101) (lf 112162266251316) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990819) (lf 1004411580500721714) (lf 1990819) (lf 1990819)) (node (lf 2056431) (lf 909804095912099852) (lf 2056431) (lf 2056431)))))) (node (node (node (node (node (lf 155653) (lf 1153058960071049438) (lf 909804097791148044) (lf 155653)) (node (lf 1826959) (lf 12483584058) (lf 9003056044246666379320) (lf 1826959)) (node (lf 57729259970569) (lf 131953475846196) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 122607492595762) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490004103) (lf 3260709) (lf 81369766592532) (lf 13490004103)) (node (lf 1974447) (lf 1008923975214694486) (lf 134148204101700) (lf 1974447)) (node (lf 44535523139655) (lf 8265060178308352278580) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250155) (lf 1098987168514957382) (lf 16846250155) (lf 16846250155))) (node (node (lf 82209907356971112272592904) (lf 3211601) (lf 945847186716491814) (lf 82209907356971112272592904)) (node (lf 101717107957927) (lf 9150512881256066826256) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 9150666036628746534988) (lf 1761367) (lf 1761367)) (node (lf 68727597867061) (lf 6567707497755597504520) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 101165137297544) (lf 3342709) (lf 97863783186482) (lf 101165137297544)) (node (lf 139100906021021) (lf 13422362664) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890977997) (lf 1004393986301149204) (lf 123709890977997) (lf 123709890977997)) (node (lf 8389615731) (lf 1098953083654438920) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1204363) (lf 2105585) (lf 6789149498030877360148) (lf 1204363)) (node (lf 30239724216359) (lf 16107724912) (lf 990895278289190972) (lf 30239724216359)) (node (lf 50033081278475) (lf 119860189937736) (lf 50033081278475) (lf 50033081278475)) (node (lf 6912794663) (lf 1044957721445335096) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 3227955) (lf 945837291514511380) (lf 13624270987)) (node (lf 102816485367955) (lf 8043483056850111528976) (lf 9002956974950468698186) (lf 102816485367955)) (node (lf 44535523156041) (lf 8265105215404137693238) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584210991) (lf 122609640030288) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 3342681) (lf 9002812842170206535722) (lf 10134659219)) (node (lf 66524279119913) (lf 1134992876326158364) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108007568553853078) (lf 9298167939321234718810) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114357) (lf 8560036922513145774088) (lf 16712114357) (lf 16712114357))) (node (node (lf 12550627475) (lf 3408255) (lf 1098976173398622258) (lf 12550627475)) (node (lf 614467) (lf 1080962874132037672) (lf 614467) (lf 614467)) (node (lf 9298167940976811278492) (lf 990873288258060308) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2072701) (lf 6936723446222775697420) (lf 2072701) (lf 2072701)))) (node (node (node (lf 565253) (lf 3293449) (lf 6936777493816350752788) (lf 565253)) (node (lf 57727112241161) (lf 1008913530995081268) (lf 1098981670956924988) (lf 57727112241161)) (node (lf 8634058123378647646346) (lf 123159664394326) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129454227497) (lf 122608163848252) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 112710479093899) (lf 3522875) (lf 7453286337776762372134) (lf 112710479093899)) (node (lf 64324987412501) (lf 100065222246416) (lf 134148204101712) (lf 64324987412501)) (node (lf 62128917192777) (lf 8265069196502723313736) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084186193) (lf 115455969452114) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1243022086335799300) (lf 3539297) (lf 9002902914162754109482) (lf 1243022086335799300)) (node (lf 33539064487979) (lf 8043591149838238384156) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357961290) (lf 122604673859592) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577781975) (lf 828737102790721544) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280076) (lf 10940022812) (lf 990893079265837112) (lf 85837127663781805736280076)) (node (lf 98531217821735768226848834) (lf 927853678659469352) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 106390194929471084095471648) (lf 122606687223846) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139105067049149) (lf 7305739392490930634764) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 11208351879) (lf 3277077) (lf 8117396136133673811988) (lf 11208351879)) (node (lf 1053937981793255562) (lf 1117002671837872200) (lf 120952453726276) (lf 1053937981793255562)) (node (lf 59929625501773) (lf 7896107279136445759534) (lf 59929625501773) (lf 59929625501773)) (node (lf 136905372803273) (lf 127558314950724) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5301723147) (lf 3342663) (lf 846767993974652966) (lf 5301723147)) (node (lf 103916265447573) (lf 7527172381168909221904) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 7896134317226884448332) (lf 16309215443) (lf 16309215443)) (node (lf 7718199347) (lf 1099000919389798492) (lf 7718199347) (lf 7718199347))) (node (node (lf 3691175955) (lf 3260781) (lf 8117396152626348228658) (lf 3691175955)) (node (lf 846779546229620890) (lf 9150512887853136592924) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9224371956382669815962) (lf 1004384090159480844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643749955258445145505848) (lf 74772696825864) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270363) (lf 109962102112296) (lf 101160975990840) (lf 270363)) (node (lf 1646665) (lf 1135043453861691432) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 122606955659306) (lf 1990885) (lf 1990885)) (node (lf 1007711) (lf 76971183210508) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 155659) (lf 8658067553) (lf 76973062357004) (lf 155659)) (node (lf 6509830161) (lf 13691543628) (lf 103359999148092) (lf 6509830161)) (node (lf 57730333745161) (lf 109963377180726) (lf 57730333745161) (lf 57730333745161)) (node (lf 893029) (lf 122607492759602) (lf 893029) (lf 893029))) (node (node (lf 900799099506311300) (lf 3309863) (lf 891794095449096212) (lf 900799099506311300)) (node (lf 1466419) (lf 1008926174237950042) (lf 1044943972181082182) (lf 1466419)) (node (lf 100949364644900102929465414) (lf 8855364995867386429492) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930661) (lf 1004418179181199434) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10035389081661512712200) (lf 3195219) (lf 91266713518118) (lf 10035389081661512712200)) (node (lf 135802102669479) (lf 8265123208911926280208) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 9150548944137946316878) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724918087124272316468) (lf 7305577260705321746440) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12349243528) (lf 3449251) (lf 7748524321546269409330) (lf 12349243528)) (node (lf 1135011022429913244) (lf 14630469672) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 139103053766861) (lf 1004403881905946644) (lf 139103053766861) (lf 139103053766861)) (node (lf 8255332411) (lf 1098953083654602760) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1597587) (lf 3195139) (lf 747678907909849108) (lf 1597587)) (node (lf 10847144912193109426215) (lf 16913031292) (lf 945859281747066940) (lf 10847144912193109426215)) (node (lf 99740291233316286277107722) (lf 138551887888456) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15638257863) (lf 103360468910140) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3359031) (lf 81371108933652) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 9664004112) (lf 990902975944425546) (lf 8929043885775664726162)) (node (lf 53331750412361) (lf 9298059835337991585850) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194319) (lf 122610311200848) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 3490139) (lf 828755795293700138) (lf 12013723795)) (node (lf 1405189058262892584) (lf 102265050841116) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 66526426882121) (lf 122606687084582) (lf 66526426882121) (lf 66526426882121)) (node (lf 9298276040563618513076) (lf 6936741458422261956616) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14698373275) (lf 10939924496) (lf 1098976173398786098) (lf 14698373275)) (node (lf 1728707) (lf 927841584031383592) (lf 1728707) (lf 1728707)) (node (lf 778327) (lf 122605479493652) (lf 778327) (lf 778327)) (node (lf 68727329366109) (lf 747674509863337996) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 81373256810629) (lf 3244301) (lf 7748434233061047418900) (lf 81373256810629)) (node (lf 57728185999369) (lf 963877534855512118) (lf 108857557303364) (lf 57728185999369)) (node (lf 51132727140427) (lf 131956025983066) (lf 51132727140427) (lf 51132727140427)) (node (lf 66527500509225) (lf 111057050353732) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112710479093893) (lf 3350935) (lf 801732000385220646) (lf 112710479093893)) (node (lf 64325255864341) (lf 113259361976336) (lf 1099005860212703320) (lf 64325255864341)) (node (lf 101553901350691461298487368) (lf 8265105225299742343240) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 13577380161132323209296) (lf 120952655151192) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10537312403) (lf 3342691) (lf 1098971775352045610) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 7896107269240841109532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733439179) (lf 122604673957896) (lf 121510733439179) (lf 121510733439179)) (node (lf 2039929) (lf 828737105475076104) (lf 2039929) (lf 2039929))) (node (node (lf 103914386186389) (lf 878300893853155356) (lf 7453376419664914595896) (lf 103914386186389)) (node (lf 118211393167559) (lf 1117004865827602472) (lf 118211393167559) (lf 118211393167559)) (node (lf 140752589668572) (lf 1044957720237375526) (lf 140752589668572) (lf 140752589668572)) (node (lf 139104664395965) (lf 828739303156154380) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13356032135) (lf 3391773) (lf 846758098370002964) (lf 13356032135)) (node (lf 11142112669538808283150) (lf 981896882039767116) (lf 115454627168324) (lf 11142112669538808283150)) (node (lf 51132458639373) (lf 7896026217641687826484) (lf 51132458639373) (lf 51132458639373)) (node (lf 1117020816129425608) (lf 134155384815684) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9731956871) (lf 3195211) (lf 8117414160427787976742) (lf 9731956871)) (node (lf 846777897163571348) (lf 8855337954478412857360) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16309182611) (lf 9150512914241415659596) (lf 16309182611) (lf 16309182611)) (node (lf 16443662547) (lf 134148204101727) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237127) (lf 3375473) (lf 846774591044419634) (lf 1237127)) (node (lf 1126002723126591642) (lf 8265123215508996046876) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332555816989) (lf 76972189843468) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905775456441) (lf 891787498379329544) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 221207) (lf 117660831105064) (lf 1098979471933440056) (lf 221207)) (node (lf 40136939708425) (lf 113261375242286) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990887) (lf 93465736896554) (lf 1990887) (lf 1990887)) (node (lf 909407) (lf 1044912086343778316) (lf 909407) (lf 909407))))) (node (node (node (node (lf 1138821) (lf 17249050873) (lf 990868890010189836) (lf 1138821)) (node (lf 3557105669) (lf 14362632278) (lf 891816085681651772) (lf 3557105669)) (node (lf 13490503816) (lf 136351656640566) (lf 13490503816) (lf 13490503816)) (node (lf 16443580645) (lf 122607895085112) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885804043) (lf 3309867) (lf 7748542319452104507412) (lf 2885804043)) (node (lf 63225878454323) (lf 1135026965952036954) (lf 108858899628102) (lf 63225878454323)) (node (lf 113813078204559) (lf 8855446060660679245876) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429734148749317144652) (lf 1004423676739420234) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 79724123619464) (lf 3359063) (lf 8560280133385698639910) (lf 79724123619464)) (node (lf 1107986675685277862) (lf 9298167898639304491024) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 103367511432038939215151126) (lf 9298167932724164952142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114419) (lf 6272640657369000624136) (lf 16712114419) (lf 16712114419))) (node (node (lf 6107144219) (lf 3219847) (lf 9002920932959310135346) (lf 6107144219)) (node (lf 1548473) (lf 16912449576) (lf 1548473) (lf 1548473)) (node (lf 15101304989) (lf 122605479165972) (lf 15101304989) (lf 15101304989)) (node (lf 16980599003) (lf 666609715228344332) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1409359877) (lf 3293443) (lf 6936741465019331723284) (lf 1409359877)) (node (lf 1035927981531652258) (lf 1008913530592428078) (lf 990895278289256508) (lf 1035927981531652258)) (node (lf 129207314784459) (lf 123158993305676) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577781959) (lf 103360469008444) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143965709) (lf 3522871) (lf 9003056024455457079316) (lf 42333143965709)) (node (lf 3825639475) (lf 918813493921382416) (lf 127550328864848) (lf 3825639475)) (node (lf 53331750412305) (lf 7600977402648716738632) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911055) (lf 14966161488) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161436819) (lf 3342685) (lf 8560118005998136262698) (lf 14161436819)) (node (lf 1515703) (lf 117658213859356) (lf 1515703) (lf 1515703)) (node (lf 1549304248486510664) (lf 122610311200831) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 7986896951) (lf 6936777487219280986120) (lf 7986896951) (lf 7986896951))) (node (node (lf 51129505521685) (lf 927831143100301328) (lf 8560136028093227171896) (lf 51129505521685)) (node (lf 11953940559313576148996) (lf 918836583665713192) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1827031) (lf 1004396186532397094) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419804) (lf 6789203536828359393292) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4764803079) (lf 3408145) (lf 9002812830075578630164) (lf 4764803079)) (node (lf 1342130966965346314) (lf 963877535123947578) (lf 111056043720772) (lf 1342130966965346314)) (node (lf 59928551710789) (lf 136354475212896) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751488355205487591464) (lf 14965932100) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 918820095555379338) (lf 3227973) (lf 7453313359374526644262) (lf 918820095555379338)) (node (lf 7852171285) (lf 136349106503696) (lf 7852171285) (lf 7852171285)) (node (lf 50033618214931) (lf 8265123239698251857992) (lf 50033618214931) (lf 50033618214931)) (node (lf 140753663541480) (lf 7248535640) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1286293) (lf 3211625) (lf 1098971775352274986) (lf 1286293)) (node (lf 138001394393267) (lf 9150485866255372320796) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733373595) (lf 122604674023432) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528306077785) (lf 846751502105542664) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 121506572181645) (lf 981891931620196380) (lf 891813888537444408) (lf 121506572181645)) (node (lf 118210990497927) (lf 1008923970718318632) (lf 118210990497927) (lf 118210990497927)) (node (lf 942181) (lf 1099000915765919782) (lf 942181) (lf 942181)) (node (lf 1153060609606779068) (lf 846753700323491852) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 22541129293829) (lf 3359007) (lf 7748479269057321205780) (lf 22541129293829)) (node (lf 11745452175) (lf 1080976073842098252) (lf 120952453791812) (lf 11745452175)) (node (lf 121509793849485) (lf 7896107282434980642868) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315742795) (lf 1004418178912763974) (lf 7315742795) (lf 7315742795))) (node (node (lf 11745222791) (lf 3391821) (lf 909818389160558630) (lf 11745222791)) (node (lf 1098981675319574676) (lf 8043699229632225706000) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16443400341) (lf 9150548943038434689100) (lf 16443400341) (lf 16443400341)) (node (lf 16846315731) (lf 6936606350433440595976) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642899) (lf 3506545) (lf 8560136024794692288562) (lf 14429642899)) (node (lf 68723570860061) (lf 9298167905236374257692) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057741) (lf 122604942393356) (lf 68725987057741) (lf 68725987057741)) (node (lf 141303956185273) (lf 909801898767892488) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 778263) (lf 138549404860456) (lf 990893079266000952) (lf 778263)) (node (lf 57730333745223) (lf 100067638165556) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925315) (lf 1004406082942500914) (lf 1925315) (lf 1925315)) (node (lf 2105583) (lf 891789697402585100) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1138823) (lf 17249018097) (lf 990868891083964428) (lf 1138823)) (node (lf 160535408869380) (lf 15033720928) (lf 9002902924058358759484) (lf 160535408869380)) (node (lf 15570903176) (lf 131953878499386) (lf 15570903176) (lf 15570903176)) (node (lf 7047274567) (lf 1004418177973239864) (lf 7047274567) (lf 7047274567))) (node (node (lf 10403029131) (lf 3457327) (lf 990873288056635412) (lf 10403029131)) (node (lf 11289920815357227335731) (lf 1135030264486920288) (lf 111056580640842) (lf 11289920815357227335731)) (node (lf 999912930287337614) (lf 7600977392753112088630) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1957999) (lf 122609103372362) (lf 1957999) (lf 1957999))) (node (node (lf 5570224147) (lf 3178841) (lf 6789203553321033809962) (lf 5570224147)) (node (lf 1515577) (lf 900805692213231644) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 9150593984532266614870) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028069) (lf 7453232278088559411208) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537361555) (lf 3506557) (lf 1098976173398556722) (lf 10537361555)) (node (lf 17181409464) (lf 918833285130780712) (lf 17181409464) (lf 17181409464)) (node (lf 16980353229) (lf 122605479264276) (lf 16980353229) (lf 16980353229)) (node (lf 16846250203) (lf 8559955859918876213260) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 106501) (lf 3457287) (lf 765693306419363860) (lf 106501)) (node (lf 3825541159) (lf 918841538447507508) (lf 8560280145480326545468) (lf 3825541159)) (node (lf 129207314768011) (lf 123159127523406) (lf 129207314768011) (lf 129207314768011)) (node (lf 1908841) (lf 990895278490615868) (lf 1908841) (lf 1908841))) (node (node (lf 9887797112474035109892) (lf 3359035) (lf 8560054953404329705510) (lf 9887797112474035109892)) (node (lf 33538661834773) (lf 1080943082922639376) (lf 120953527566416) (lf 33538661834773)) (node (lf 44535388905489) (lf 9150503904843137646664) (lf 44535388905489) (lf 44535388905489)) (node (lf 1974385) (lf 122609640079442) (lf 1974385) (lf 1974385))) (node (node (lf 1243008891726479364) (lf 3440993) (lf 9002857878166480322602) (lf 1243008891726479364)) (node (lf 16711622837) (lf 136349911810076) (lf 16711622837) (lf 16711622837)) (node (lf 67626206978123) (lf 1004400582565707784) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130775) (lf 801715506368626696) (lf 16712130775) (lf 16712130775))) (node (node (lf 51131384569869) (lf 1008913528579162128) (lf 909828284765208632) (lf 51131384569869)) (node (lf 56630151028807) (lf 1008916274136809512) (lf 56630151028807) (lf 56630151028807)) (node (lf 70925010313305) (lf 91265841004582) (lf 70925010313305) (lf 70925010313305)) (node (lf 114852565098911132447113276) (lf 801717704855011340) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9597689991) (lf 3490067) (lf 7453313349478921994260) (lf 9597689991)) (node (lf 129204361715851) (lf 963880284506996808) (lf 1044946171204288580) (lf 129204361715851)) (node (lf 59928551710733) (lf 138555109113976) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835915977) (lf 14965997636) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1140973579) (lf 3162439) (lf 8117396146029278461990) (lf 1140973579)) (node (lf 134702591025331) (lf 7600869285471334072336) (lf 134702591025331) (lf 134702591025331)) (node (lf 12470512451469747699730) (lf 9150593976835685220424) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7852679219) (lf 1044957723861254236) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537312389) (lf 3342697) (lf 7453313365971596410930) (lf 10537312389)) (node (lf 102816351084699) (lf 9150503880653881835548) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675210) (lf 74774039224328) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66527500640313) (lf 9002857859474782650376) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 990878240020267148) (lf 1335336) (lf 8560199078488010473528) (lf 990878240020267148)) (node (lf 7896134315035445444742) (lf 1135026961187029032) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 942187) (lf 93464864260138) (lf 942187) (lf 942187)) (node (lf 1056879) (lf 846753703007846412) (lf 1056879) (lf 1056879)))) (node (node (node (lf 79791760605864921497911300) (lf 3522847) (lf 9002857866071852417044) (lf 79791760605864921497911300)) (node (lf 96218744414351) (lf 1008919579315667022) (lf 1044956066809086020) (lf 96218744414351)) (node (lf 120960038027404) (lf 9298059832039456702516) (lf 120960038027404) (lf 120960038027404)) (node (lf 7181262891) (lf 1044943972181205062) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187857) (lf 3457359) (lf 91266713419814) (lf 1187857)) (node (lf 65424767508531) (lf 7896134284241535614992) (lf 65424767508531) (lf 65424767508531)) (node (lf 134155184259220) (lf 9298140910026889052236) (lf 134155184259220) (lf 134155184259220)) (node (lf 2007157) (lf 630578720528236552) (lf 2007157) (lf 2007157))) (node (node (lf 10134659209) (lf 3178869) (lf 97861904138290) (lf 10134659209)) (node (lf 1423205656064065564) (lf 11677319208) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 12839492374438441861196) (lf 1044957718492545036) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1121531563521933496) (lf 74774039101448) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1269903) (lf 12080144436) (lf 8560280143281303289912) (lf 1269903)) (node (lf 57729796874309) (lf 113261777895476) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 1004413779524010034) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056415) (lf 7748542315054057996300) (lf 2056415) (lf 2056415)))))) (node (node (node (node (node (lf 548869) (lf 2105473) (lf 76971720179724) (lf 548869)) (node (lf 122056126677134) (lf 13087752250) (lf 1098979471933669432) (lf 122056126677134)) (node (lf 57730333810761) (lf 136351522422836) (lf 57730333810761) (lf 57730333810761)) (node (lf 860261) (lf 990889780932476978) (lf 860261) (lf 860261))) (node (node (lf 9731907717) (lf 3309861) (lf 1044916484390289428) (lf 9731907717)) (node (lf 16174669969) (lf 1008923977362178134) (lf 909835983628353606) (lf 16174669969)) (node (lf 61028331806791) (lf 8855355988668131672116) (lf 61028331806791) (lf 61028331806791)) (node (lf 15772246187) (lf 1099000917913403462) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389073414974177288) (lf 3244369) (lf 91265371340838) (lf 10035389073414974177288)) (node (lf 101717107957911) (lf 8043744265628499492880) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106587207) (lf 9298276018015710412876) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936103172250681444) (lf 6789068426640514777096) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10067542152) (lf 3252619) (lf 1098976173398458418) (lf 10067542152)) (node (lf 12685058205) (lf 13690830888) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 1004396185324437524) (lf 14832853197) (lf 14832853197)) (node (lf 8389615707) (lf 8560280116893024223240) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1335435) (lf 2105569) (lf 6936723450620822208532) (lf 1335435)) (node (lf 25841275035655) (lf 16644333688) (lf 1044938474622943292) (lf 25841275035655)) (node (lf 99740291233317385855918146) (lf 123158724870216) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 108203214782563847118569510) (lf 101162318291000) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 11476885643) (lf 3375413) (lf 8560235087493820203028) (lf 11476885643)) (node (lf 133603213598867) (lf 8264843985735028801552) (lf 990902974870650954) (lf 133603213598867)) (node (lf 53331750412365) (lf 9150566945342316298294) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449731119) (lf 6376063056) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 3359067) (lf 828755794488393770) (lf 10403094675)) (node (lf 11511308765289750364200) (lf 95667980976156) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9076798001593970114710) (lf 9298239996915272777818) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 747672312182259720) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111123) (lf 3441023) (lf 9003001997752602951730) (lf 14698111123)) (node (lf 680003) (lf 1135006070465789992) (lf 680003) (lf 680003)) (node (lf 1826911) (lf 1004423673115541524) (lf 1826911) (lf 1826911)) (node (lf 68727732084845) (lf 747674508521160716) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 9463472261) (lf 3326217) (lf 801722102096216084) (lf 9463472261)) (node (lf 3825541129) (lf 1080971125033140276) (lf 909835981346619460) (lf 3825541129)) (node (lf 8634058124478159274122) (lf 131955757547606) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642313) (lf 1099000917242314812) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 86321394720901) (lf 3178813) (lf 801731998506172454) (lf 86321394720901)) (node (lf 4094107701) (lf 102264245534736) (lf 990907372917162066) (lf 4094107701)) (node (lf 53331750363153) (lf 8855365006862502707272) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577380161132323242088) (lf 122609640243282) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537312403) (lf 3162467) (lf 93464394596394) (lf 10537312403)) (node (lf 67624059232299) (lf 8264952078723155656732) (lf 67624059232299) (lf 67624059232299)) (node (lf 104575551798932480008470554) (lf 1004411577682149384) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577781943) (lf 828737103596027912) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663780156267462668) (lf 10469531676) (lf 1044936275599589432) (lf 85837127663780156267462668)) (node (lf 98530627489893313900199942) (lf 981896874993221672) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 106390194929471083827036192) (lf 1004418176765280294) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 141304224719069) (lf 7453313345080875483148) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13355835527) (lf 3293461) (lf 8560117993903508357140) (lf 13355835527)) (node (lf 1053944578863022218) (lf 1135017070347386952) (lf 127550328799300) (lf 1053944578863022218)) (node (lf 51132727140365) (lf 8265042160611307880494) (lf 51132727140365) (lf 51132727140365)) (node (lf 9150666052579048063176) (lf 7248535620) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5301723143) (lf 3424585) (lf 7453331373773036159014) (lf 5301723143)) (node (lf 134702859493557) (lf 7600959357463881646096) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134419) (lf 8043708269816829296716) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395719213236274) (lf 127550597431391) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3691175943) (lf 3309933) (lf 8560118010396182773810) (lf 3691175943)) (node (lf 1126003273486450858) (lf 8265105201110486532124) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1810525) (lf 1004393985764278284) (lf 1810525) (lf 1810525)) (node (lf 113643749955257345633878072) (lf 1044909887320522760) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270359) (lf 109964249595944) (lf 990893079265935416) (lf 270359)) (node (lf 44535120453701) (lf 98967723868206) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876163) (lf 122606955724842) (lf 1876163) (lf 1876163)) (node (lf 1007679) (lf 945832893065232396) (lf 1007679) (lf 1007679))))) (node (node (node (node (lf 548875) (lf 8658034801) (lf 1098955282677628940) (lf 548875)) (node (lf 1368227) (lf 13691805772) (lf 1044938474622844988) (lf 1368227)) (node (lf 99135754527527676485877768) (lf 112162400469046) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564549) (lf 1099000916571226162) (lf 7852564549) (lf 7852564549))) (node (node (lf 1138699) (lf 3326247) (lf 891794095985967124) (lf 1138699)) (node (lf 32439284441139) (lf 1008926176385433690) (lf 108858899562566) (lf 32439284441139)) (node (lf 100949364644900102929465358) (lf 9150512901047276126260) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930637) (lf 111057050468426) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956877) (lf 3227987) (lf 1098969576328790054) (lf 9731956877)) (node (lf 100617327796375) (lf 9298140877041540218896) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106488855) (lf 8265123242996786741326) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936101522781798452) (lf 666607517010395144) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1269787) (lf 3473785) (lf 891810588660383794) (lf 1269787)) (node (lf 516155) (lf 15033172008) (lf 516155) (lf 516155)) (node (lf 139103053766813) (lf 846758100181942292) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255135803) (lf 6124985642184786214924) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 8560036929110215540756) (lf 7158066364012550996100)) (node (lf 10847144907794660253702) (lf 878300895061114926) (lf 8117513251714218213436) (lf 10847144907794660253702)) (node (lf 120410416455883) (lf 113263388508236) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638257831) (lf 122608163520572) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3424567) (lf 1098959680724205588) (lf 1155085)) (node (lf 8929061900174174208146) (lf 810727101253877776) (lf 1098989367538319434) (lf 8929061900174174208146)) (node (lf 62127843434569) (lf 9150503897146556252218) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194287) (lf 127550328922192) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 3195229) (lf 7748461266753439596586) (lf 14161207443)) (node (lf 12416639157) (lf 109961632350236) (lf 12416639157) (lf 12416639157)) (node (lf 66526963769417) (lf 122607492390962) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023543) (lf 765686708007419912) (lf 2023543) (lf 2023543))) (node (node (lf 8043618171440365453450) (lf 13087408144) (lf 846777889579302968) (lf 8043618171440365453450)) (node (lf 11953940561512800755778) (lf 1008906378532012072) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 778319) (lf 1098959680724000788) (lf 778319) (lf 778319)) (node (lf 68727329366077) (lf 8560036924712169029644) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1105927) (lf 3293453) (lf 801722103438393364) (lf 1105927)) (node (lf 1400875) (lf 1008913531129298998) (lf 1044943972181000260) (lf 1400875)) (node (lf 59928820162635) (lf 136354072559706) (lf 59928820162635) (lf 59928820162635)) (node (lf 108807751488355205487820872) (lf 122609103093828) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 702640716170477700) (lf 3547567) (lf 9002812839971183280166) (lf 702640716170477700)) (node (lf 4094074901) (lf 117657408552976) (lf 134148204101720) (lf 4094074901)) (node (lf 101553310987325458780586000) (lf 8855401035659521736776) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577380161132188991568) (lf 122610311200856) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 12147925139) (lf 3424615) (lf 9002956957358282653738) (lf 12147925139)) (node (lf 94905178124558541550600218) (lf 8043681221830785957916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003542139091) (lf 945830694914506760) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528440393785) (lf 9002839845076273135624) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 103914386186381) (lf 878301993364799516) (lf 891813886658396216) (lf 103914386186381)) (node (lf 127007486189767) (lf 1135019264605519912) (lf 127007486189767) (lf 127007486189767)) (node (lf 17181712606) (lf 91266713640998) (lf 17181712606) (lf 17181712606)) (node (lf 1153060609606975708) (lf 8560117989505461846028) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 7305658333200028598407) (lf 3473693) (lf 7305757411287486660628) (lf 7305658333200028598407)) (node (lf 11142328850567594852366) (lf 1008918477656555596) (lf 1044950569250865220) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 7379535397975390371892) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117024664621465800) (lf 1004413780866187334) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 13892722831) (lf 3244363) (lf 8560136018197622521894) (lf 13892722831)) (node (lf 1098981675520925874) (lf 9150485859658302554128) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8929206034056095482002) (lf 8043744298613848326220) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 134155384815724) (lf 16443662515) (lf 16443662515))) (node (node (lf 1499287) (lf 3408241) (lf 846774591849726002) (lf 1499287)) (node (lf 1548349) (lf 8855419025868775440412) (lf 1548349) (lf 1548349)) (node (lf 68725718605901) (lf 122604942295052) (lf 68725718605901) (lf 68725718605901)) (node (lf 141303956283625) (lf 891787498916200456) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 221199) (lf 119857706909736) (lf 945857082723811384) (lf 221199)) (node (lf 48933703852103) (lf 123156980039726) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892547) (lf 122606955888682) (lf 1892547) (lf 1892547)) (node (lf 115457138689183988937637950) (lf 76973062258700) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1204357) (lf 17249050865) (lf 1044912086343942156) (lf 1204357)) (node (lf 6778429481) (lf 14362894422) (lf 8117459208518689669180) (lf 6778429481)) (node (lf 127556839325832) (lf 138550679928886) (lf 127556839325832) (lf 127556839325832)) (node (lf 16376463589) (lf 1004411580903374904) (lf 16376463589) (lf 16376463589))) (node (node (lf 5033517067) (lf 3326251) (lf 909808494495481876) (lf 5033517067)) (node (lf 63225878470707) (lf 1080987066810892384) (lf 1098987168514900038) (lf 63225878470707)) (node (lf 131405532717199) (lf 7527172402059630149686) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429788193594314408012) (lf 1044946171204460618) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1204243) (lf 3424599) (lf 1044926380263669798) (lf 1204243)) (node (lf 1107986675685277846) (lf 9150666003643397701648) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 103367511432038939215052822) (lf 9150666037728258162766) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641320629) (lf 6789149491433807593480) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3959644179) (lf 3375485) (lf 97862441107506) (lf 3959644179)) (node (lf 17248526521) (lf 810743593928343592) (lf 17248526521) (lf 17248526521)) (node (lf 139103322218701) (lf 1004411578487455764) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980598971) (lf 7305577262904345001996) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 73733) (lf 3318163) (lf 7305676346494193844244) (lf 73733)) (node (lf 1035923583015338118) (lf 1116999921649516590) (lf 1044938474623008828) (lf 1035923583015338118)) (node (lf 129206375243915) (lf 131955086458956) (lf 129206375243915) (lf 129206375243915)) (node (lf 16577781927) (lf 122608163618876) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000833945388945089052676) (lf 3211577) (lf 1098959680724369428) (lf 81000833945388945089052676)) (node (lf 31339638579221) (lf 927820693310341136) (lf 7248478288) (lf 31339638579221)) (node (lf 62127843434513) (lf 7896125307828606435400) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911023) (lf 134148203995216) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 828755797172748330) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 119857237147676) (lf 16711622839) (lf 16711622839)) (node (lf 1549304248956297288) (lf 666607518017028104) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 7986667575) (lf 801715505026449416) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537050976269) (lf 963877532305375248) (lf 846777892263657528) (lf 33537050976269)) (node (lf 11953940561512599404548) (lf 918844280247222312) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1827023) (lf 1004400584578973734) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419772) (lf 6936777489418304241676) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4764917767) (lf 3457297) (lf 6936804515414115024916) (lf 4764917767)) (node (lf 10994736881380318601226) (lf 1008913531397734458) (lf 945866977925742660) (lf 10994736881380318601226)) (node (lf 42336231399437) (lf 138553498501216) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751488355205353373736) (lf 115455096930372) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 918820095354028164) (lf 3260741) (lf 828753596270444582) (lf 918820095354028164)) (node (lf 93091568025198314593337364) (lf 138548129792016) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 63228026183699) (lf 9150566955237920948296) (lf 63228026183699) (lf 63228026183699)) (node (lf 1990771) (lf 14966161496) (lf 1990771) (lf 1990771))) (node (node (lf 12147925125) (lf 3228009) (lf 6936804531906789441586) (lf 12147925125)) (node (lf 103916399583387) (lf 9298059818845317169180) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003407855819) (lf 990866691188293640) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528306077753) (lf 846751502642413576) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121508719730837) (lf 1008913529384468508) (lf 909828285167910968) (lf 121508719730837)) (node (lf 127008023109831) (lf 1117010363385823272) (lf 127008023109831) (lf 127008023109831)) (node (lf 876647) (lf 1004400584847409194) (lf 876647) (lf 876647)) (node (lf 1139548161054572732) (lf 846753701128798220) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 40134926016521) (lf 3408159) (lf 846758099712180244) (lf 40134926016521)) (node (lf 16040452267) (lf 1117004870861127756) (lf 127550328864836) (lf 16040452267)) (node (lf 14765629642) (lf 8043681235024925491252) (lf 14765629642) (lf 14765629642)) (node (lf 7315742763) (lf 108858027212870) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892706439) (lf 3359055) (lf 91264834371622) (lf 13892706439)) (node (lf 1098981675520925844) (lf 8265060158517142978576) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16443482261) (lf 8265123241897275113548) (lf 16443482261) (lf 16443482261)) (node (lf 16846315699) (lf 630578719186059272) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 3539313) (lf 846774593728774194) (lf 12282159239)) (node (lf 68723570810909) (lf 9150666010240467468316) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555702301) (lf 122604942458892) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153058410315284712) (lf 74772696924168) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 778255) (lf 138551552344104) (lf 1044936275599753272) (lf 778255)) (node (lf 48933166964745) (lf 102266661453876) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925283) (lf 97862910771250) (lf 1925283) (lf 1925283)) (node (lf 2105567) (lf 891789699281633292) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1204359) (lf 17249018081) (lf 1044912086612508684) (lf 1204359)) (node (lf 1315106070263562244) (lf 15033172035) (lf 909830484728037436) (lf 1315106070263562244)) (node (lf 1663051) (lf 112163608428616) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 122607895248952) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 3506479) (lf 1044916484390387732) (lf 11476770955)) (node (lf 11289920813158069854226) (lf 1135039060579942512) (lf 1044946171204337738) (lf 11289920813158069854226)) (node (lf 1071978770998050958) (lf 8265060179407863906358) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584211051) (lf 1098989367538212938) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570256915) (lf 3211609) (lf 6936777505910978658346) (lf 5570256915)) (node (lf 31339772813353) (lf 1008892084880736284) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553951430) (lf 9298167937122211463254) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980582645) (lf 747672310303211528) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537361547) (lf 3539325) (lf 9002956961756329164850) (lf 10537361547)) (node (lf 1597507) (lf 927840484519739432) (lf 1597507) (lf 1597507)) (node (lf 14832738461) (lf 1004418175557320724) (lf 14832738461) (lf 14832738461)) (node (lf 16846250171) (lf 9002677717688710758412) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630618117) (lf 3178761) (lf 8560054943508725055508) (lf 4630618117)) (node (lf 2751782921) (lf 927848737702264884) (lf 9003002003250161090620) (lf 2751782921)) (node (lf 8634058124478226456770) (lf 131955220676686) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129454243881) (lf 1004423675799896124) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9887797112474236461060) (lf 3391803) (lf 6789203551122010554406) (lf 9887797112474236461060)) (node (lf 64325524299827) (lf 1116971880478474256) (lf 1098999263142838352) (lf 64325524299827)) (node (lf 62128917192781) (lf 9298077857433082495048) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 1004423677276291154) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1243022086335799314) (lf 3473761) (lf 93463857627178) (lf 1243022086335799314)) (node (lf 16711622837) (lf 138548935098396) (lf 16711622837) (lf 16711622837)) (node (lf 51133398212635) (lf 1004403881100640264) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130743) (lf 8560090965708674318344) (lf 16712130743) (lf 16712130743))) (node (node (lf 85835946946058649289785356) (lf 1135014318145765392) (lf 101160439021624) (lf 85835946946058649289785356)) (node (lf 56630687948871) (lf 1080973869248479272) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332555800609) (lf 122606687125542) (lf 53332555800609) (lf 53332555800609)) (node (lf 114852675792886373586534460) (lf 8560090967907697573900) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 10134560903) (lf 3178773) (lf 828743700665794580) (lf 10134560903)) (node (lf 129205167022219) (lf 981894683016511560) (lf 111057922768964) (lf 129205167022219)) (node (lf 51132727140421) (lf 7379508373079091216430) (lf 51132727140421) (lf 51132727140421)) (node (lf 136905372803301) (lf 120952655151172) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1140973575) (lf 3211591) (lf 8560118003799113007142) (lf 1140973575)) (node (lf 103915996995733) (lf 8264952072126085890064) (lf 103915996995733) (lf 103915996995733)) (node (lf 12470512453668770955282) (lf 9298167929425630068808) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986896979) (lf 120953527591004) (lf 7986896979) (lf 7986896979))) (node (node (lf 12147990677) (lf 3178861) (lf 828760193340211250) (lf 12147990677)) (node (lf 138001260109995) (lf 9298077833243826683932) (lf 138001260109995) (lf 138001260109995)) (node (lf 8191345281055680184474) (lf 122604674187272) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 113643749955258445950943320) (lf 891787497708224520) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 990895282651873428) (lf 548904) (lf 909828287046959160) (lf 990895282651873428)) (node (lf 8486430125394151096454) (lf 1080987063388209192) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13060808272824844976194) (lf 122606955561002) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 1056863) (lf 9002857861673805905932) (lf 1056863) (lf 1056863)))) (node (node (node (lf 9740205152082650513412) (lf 3178789) (lf 891794094777991188) (lf 9740205152082650513412)) (node (lf 131403384971407) (lf 1080977173353726030) (lf 120953527566404) (lf 131403384971407)) (node (lf 120960038027404) (lf 7600977391653600460852) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040943819) (lf 1044957722384859206) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898509) (lf 3490127) (lf 1098969576328691750) (lf 44531361898509)) (node (lf 93696104730989123407855654) (lf 8043708236831480463376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16376283284) (lf 8855446073854818779212) (lf 16376283284) (lf 16376283284)) (node (lf 68727597867123) (lf 8559919828922833928200) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12416376981) (lf 3195253) (lf 945853783786160178) (lf 12416376981)) (node (lf 12685107381) (lf 12080021544) (lf 12685107381) (lf 12685107381)) (node (lf 12839366271999406604316) (lf 76973062479884) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1153058410315186360) (lf 1098953083654373384) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1826971) (lf 13087703092) (lf 990893080339775544) (lf 1826971)) (node (lf 44535120437257) (lf 117659824472116) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 97862910869554) (lf 1876069) (lf 1876069)) (node (lf 2023663) (lf 909804096448970764) (lf 2023663) (lf 2023663)))))))
set_option maxRecDepth 524288 in
private def p39214 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24dc43353e98da61b4440253e7842605b409682390bda0ab29f2c8db10d3233443453e38bd617b43d152f18c724bc29f0c82707394f7e40d87d4a7bb1a941c980e104dd4f6e2d48813099617129ecc3a108c2182c1d953d78c1200dc9b553d581224dea9e9c6090f5e1a629e8c60d0cee02449b78253260a21fa9e7c8a310bd4f363c8881510094f2e1d485b70b6a0f8a9e4c827263d4f1e3b6877510094f1604b82529147264c45153c3986a1a3c62b53c181de04529dfc247047e434a9dec6110c1a4a129ddd3bb24d2183c96253bb8c12182c93553b9826a13ba180c39106014ede01c83b300f64ed641588d2a76700e41d953b1860a4bc29d7d26308de401a9d6c0a108814eae26584b315e14ea64d18898838316a42e281c1274f24ec9d2c99b10d94e8e0b8818a8f231e4c3c885fc81b315b461940d581aa005406c4237841e08da9d0c0a108854bc610792f0a5433fec934939924a93fee7fd845708aa40327fdd2a108de3fea9cfc6150ee619a29cec1ef0211163e3ca858f0fa94e6e0ca854aa733117422a8fe4a72f1a9436653958d4a0894138449f8b6e03e424f5393814211129c8d39124d211b4806539188d611c47f2538fa0124af423792649283250c4a0535980964d629c6c16f066a062a9c5c78f03360d329c4c79f26e71aa440253698b6216542e553538b661e8440253518df204d415649638bbe4dcc34c48eb8c0e087a448c62500b20f2a420c21d106f01f4418c8811057265442043bd8bca17a42ff83bd23ee18548fc91c323f601144758fcd106e4dac8d99345266e08849b4906305660b0c9a9804b03a6458c46888d5055e20ac418834306a222444b191310cee095434c808f012e1eb48ed91f508ea035a9a2d1f9268a470a41bd1c323f24d14443883711b2470c1d0804526a14d4e8e1935323f1222e415888b045d4e1e26884f88f0303f4145477d8f021fcc3be5385902e1f3a9c1d35b11054e0623091f8a6ff092c10e537d8f5a11c434c537b806611a408080b8a6f32354361883112c61a529bbc8dd11a10ebe1d083aea6eb177c9b9c95f1326251a9b8c7ad0e1d4dbe01e8220a6db011c08980d2a6d3088499b82c326d2418a9b5c2d104414da60949162a6cf0e841db53658cee1a529b1c0cf0396081a9b0c3b326bf1a649aec8d526b7261c4b153578d7a0a2a9a4c2d1268f1ebc38743bda3f24d5c9a483bd238601148fc85ff0bd2179c2f08e1f0442087415982410496436c7a48061268e08e411b913104f24d6c83182c122c60c3c9ae802f0262081a9aec677074217fc2f485e5002e011c1578fcd068611bc048825507664d2e9a58890a6b717a42f3804926b3049c0175349a692470a9a3c5e90bc209049a343bda38601141d091f90bfe4d649ad83b307ca0ef29add1f9011e00748e180450bfe17a42f088d111b220ac41b8891110e087412090db046e09cc135930122614d6622a846f23b602847e65357910e20dc46c91c326a701141d085ff076e4d1623091e4906720cc4c0870e91d700f48fd85ff0bd217941d0846f0c2e4d1447593370442458c83182b305a204a415791b306860d4489880910cee4d3e12a8891105623441db534588de0e842ff8887106e23641db48eb8bfe18548fd82c304410ef61de91db269e2354418884d01423f34022808f268a02e21dec045074217fc2f0808f005200749a988d111aa23644158831106e23ac4a38963110e4d248fb861523f247ec33a8699044210ac38184830bbe0f7c1de91d0a6ab0ff48fb535387424d462ff83b6a69f0e842ff80a11f9a00fc1db534d91d64d2e4c988d0a6930ff48f25347a1b609cc11b5345a3ca03f400e801507fe02347a45343837202f29a0c8eb132621fa99fc03f267b184c10e533b82fa081a99cc6f70f420aba99bc61105aa088299ac74902f6148a999c20b03f2170c43a89a312714cc61d386db0236137a42ac0e30d321a5440584b70f72042c4cc899b10a94cbe110932d82864cae442886592d62192994c1f91252266c43b53278ed21dbc40253258eca22b44d18988a6471e542b05321813e033a98fc5b10b9d4c661d593188d3718bc185806904711a5e34d85d30d2d4c760bf8206a63719d422c8698a6331a1c0558442a62f1e7c1b353158bae1942989c09f04e60992093c127024a081a24fc6b9093d1f662db86b909451f5e3eb87f10fb14bae10982e325d54c4636e829e911f16dc24f483b9076223a987c27305154c363f786cd13424c2e4d1896ca613264c47548dd90562372983c61f045d4c164c9889091db237c476530380064c0633b8252a5ff05c410348bb907622ea488c8331221255630e83c8905f20bc4aa48df905e237a97ec993111522964528893930e224a003c007000a137297dc7070a661d9297cc10d25ef24fc42bc97310ad4bd60ba8179005d05ce0bb8173005d4bce0b6816b005d4bc60368238a5df16cc217849ea5db0b6c09482aca5d704a437782aca5d3067c0d18444a5cb4b948ef846f23794b9622e845723914b86203920ea5bf4b8497292dea5cf3edc1618fdea5cb0b2c15a9178a5c30b1c97052e383420da296fd2df25c30b4415d916aa5bf455c16191b8a5bb32e42658ae4a5b713142578ce8a5b3336c2608aeca5af12e425e84a516014b5625d84bf09523312969c06500d2081a1d8c3a10761) (ReplayFast.packedGroup 6 0x4ede35684a0a767183ca2f539b818a00ba9ccc6ad0da94e461e68524a71f038c085537d92d61b2a9b9c8c512894dc609a86f9055d4d8e0259362a66716a4999536187424d829b5c20f28d54d26107942ea66f083ca1141c184160702989c3a1276d26ae1079454935318249b849a78c224d224d2c60926f9268e9c8938e8b9716c42e549a18b6651224cdc45d27f1266623793f6932b00e4a0149938f264dca4c6c20f2871261e1c99410930305bc9f343b787420eda4bdc3a1276525e633e93c492e716ac9cd4955874625524b8c041266d250e308936a926f113c9cc492d84224c4a137c39304dd17162d485c4878b0e8c1e243cb87460f2a181c391060509c61c9827084db0e4c136442b874a10aa17fc39105fd0d2e1c7834a87670e841d948cf80860ec226ec3a709b90f1e1d183c687930e8c1e444d9874e1362270c3a709c1136e1d384da8a8f16ac2a3454b8b56152a247c5af091d15162d58544907b233c41e48c5919e231245ac8cf1169228646788a090b7233c42d41f9928607e2091c943024521c64a1887091ff250c47f48cd928624b242cc94310b100464668010911323344444851919a2142423c8cd108d20d649b8834926724dc4994923926e248a427c937109d016e4b9805a92d725cc4b848fd92e623f2474c97311d122764b9889c90fb263443e4627931a189a455c98d1155245e4c6891691cf2634473495193362662494c99b125123d64cd88f4917f266c45f48a9933622a24a3c9a3128d20e64d18838924f268c49349159346245247bc9a311ed22f64d188bc915b268c456494f92d62602498c96b126124864b58920919725ac46548b992d622e2483c987120d23be4c388ee9193261c464484d930e213248fc995123d24164ca8904916f265445b4879932621e2414c9931051242e4c9890a8fdf26ac3f7494d934a1fba4a5c9a90fdd25264d387ee928f26843f746e792f61b9a43ec9790dcd189e4a7862690f7254431345df9292177a43cc9470bbd21d64a685de90bb252c2ef41f990f607e2424c87903f120f643e81f8907321d40fc412390ba048a04cc8490131016e41e805a802320e40084835906a0042416c82d002120a6414801090db082c2d485c51276266c4368193038626643c487b91272268c45e82c5069951ce304936a869b0e3c1a6434f871e0d3a2a4c5ab0a9114562d685148a2f16b428b448d8b5e1232248c5af09214b6e25d92da88530e94214442d874a10b2213c3a5084d137e1d384de8b8716a42e1545984225162991c5b32645173e2d885cea8431feca10541f841e507a9fdc5b527f550b6108942ca8e30ceca0953b18c724ec29edc20d27b54fce33e93f2a75b0eac9d653b98df24ee29c9c3ab272551be306936ea673084c99c538b871e4e2a9d0c3ab274122461d18890894716dc251426184220982132c21104c9098e10882628abb16cc2ae44478756111a220c3ab088110fe1d5843ea5db084c976449d8b6e127224dc5b7093512862db84a08473083c11c4235841e08d211dc20f0475099e10882668553084c15442ad84260ab2277c3ad09dd08ce107823287c30ea41f045278b6a149a292c5b50a49148e2da85228563084c15842ab84260aaa157c213055d09a6108826887c70ea41f143df87520f7a1edc3a907b50f761d483dc88870eac22144458756111228fc5b50a3d14862da85208acb16cc2b245618b6615822afc5b30abd158e2d98562a5d30eac97445c98b6217222e6c5b10b99514e1d49452a89f0ce4a27540d8422503299ac5b526694d4610993508d37083c34d546d8c2a1cb2a35d2f1047218bc20c546982aa061a43bc87703f1519e9f283b4a8cb046ca1a54638c2a19a4a30c5ed0e5950be0b8942f030d246e4a1891a915f2634457545da8ba1c32a2fc70d076a517646c8982a8b70464a1a545984ea028c132545790ce260aa2ac06501ea08daa29c06d0c720f8a07ac0f501e200ba1dac3a1076951462f78023046d513e39f944d82de0c5a2e5c5930b954eae25f93aaa86305c4a18544b8326070aa24c1ab01d6081aa23c20b128a070c439c8cf10e551163cb83668b8f16a42e354438c5e19b27d6d02d21d606dc7d654418d561aa42fe543f82de0c4aa1ec93d131726344c5543b8c5e19a2a1cc27304c550de3f987f90f9d50d61d0804302824f941da5433875a13faa18c5b50e8a0f4c292542f8b6a4bc4a0f87450a4950b61d586870bf950ae0259320a85318bc1428668a84f07ec0c254258cee02442ef8253129a225e4668896a8475074a0f54218fea1f52a0fc0610471507631b86331009506e3cb8368a6e7205c9b9541990360e72422c9371089505e0b78318a82b083c3178234a8270e241ce530b81c20e44352881309964e543668899a6162262a08c0e104e1503e3cb836aa81b1a1c0558266a817202438287b8a813181432954078d6e1acc2fe54058a0e14d2a00c09104a9173e41185cea0034004a008feb08aa4072a00d0012802114c7f75403880a18141da540188b24006802900108d63f8a425d30510954ffe3fc87f10efd4ff640587b8a7f705c429153f988b6115c93f53f7807e0eda9fac1fb030d4fce04b8254a7e31bb427d43b78c160eda9a7c46f0c1619dc1d08091007e4d3a46cc93711b14fbe0fd818aa7db046c02082d5266e4fae995814090cf)) (q (ReplayFast.packedGroup 6 0x22144a78708ac1704d437c82b0ac1320cc4425607a6b61a4ab02c96d0d99580e37782aaac03024405e55ff868a57f633b9400abf7213444155f988060ed2995c141265623aaafbc0412beb0504995821eabe70114ad155f18c5a0f82af7c6e502421372af6d5e9043d57ae11095e98e1a579e4a78884abcb0cfcaf1c15b031157860308232abbf1a943654aed871e1e244a34ae795da2b9c66284b715d52b9e26584b315cd2bb65768cc7096a336a637cb4118fa0dd463755dd808a0ebcaedd4e3043953fe37b94feabb31ccc147832105fd1eee3c487baabaf417c16a91ecabab010410c55d3816a08240e255d18e321c9ca0355cf8e6214b43af55cd83f61592a80c0e92a01572e0b88186ab9307bc085555d8ad61e1c406820b29ea0ddcaae55c7814a026c23d556f841a038cab785c69233038c48c891511fa24e424887dd2b5150262009408ab8b00dc12386110596570e03f8831043d5706029803900fe56fe9da83b0ab7b18f420b55bb835a1e842b055b9902a1c7c3bd555f901a557aadbc81f0ef556d607580ed005d56ce2ca95b1903e173240cc087010200ba2cbc8190b2d56be0c98789069956b6406856b0b8956ae40f931eaa37083425a951aab53083426385c6ab4f1cdc0b48302ab4b22fc4a655a38c260ed2437c96b10dd4d6604f821126b14f0e9e18c5296272c4c26284b319915686ad092030eb24b42ad0c7550eba481a628d59f18a215b459f559f8ad615e459b54878c92521aacec17b0a4d566e3c394c0ab331cc43b152ad833a076a92dd0011336496c23792ac825f04cc0978206a5534aa480c845724f1565e3478c5cab2b192c2074b718aea15dc2b48b70ab27138c28f559186760612a92c1a1040d34a607b86ad2a49345e0d0836a962f0574a344b1399c212b468b4b05960a34a458b84b51a2d2c1658284cb096e344a582cb1309662c12ac7c6b92b1b03e425054a781e6529aaaac1692aa9532e3c794caab17129c26084b915cd5626ac48b13162e12fc57d5589ab1213042658d04ab1334a42618d00a6fb07f4a2c836a8ce315ec347880b041612fca7a937d298119be33785e10ce14e76104885910e24e72ac2c0b504121304ac2558781c6082425a9585a9ea560e97b8108ab0305a439b81f911660c02abfc14b02b200baabec047019d55ee2718522aaf3014c118557789d613eaabac68504cd55ce46181c2aae315e42ba8b5caadf123cab6c8fd127d55ae1898743055d55a6147938aaacf0a3c1a6556582520aa2ab1c17b0a4955860b88524aabf170caaed4490f71556e1809559916a1fbaa60c80d2981555e27187f90ac14e6e1d683ab0abd05762cf81fb02da05aca54815d2735555639b8300a9d310bcaa648fba9d223eaaa9c83d120155460d38206aa9f05bc0c28071021555363f887f50ac6552e0fe888eaa9321cc0e248c390e2230a9bec93f0fc64df2aa3c04b019d21b62bc886caa8b05c49c8554383fa158aaa0c4e3266954fe0cb834caa7b02e4a9dc85111b554e641a8894832304ec0c85537905e234a065c0cb0901020e041802eaa6b01249fb802eaa6751242e155318c6a0f82a97c8cd032a1e1c0fc850b0a9154b6978841aaa57209ca50552982aa549e0b78188aa4b0f4425055238f26099aa90c3cd0825547e7bd82411e3d165e2cb85ccaa3b24a449d551b81c60422a8cc59d0901545ea7183b4aa2b107c24f54ef832653baa89c19d033e00baa77c37529dd544649488f8aa1f192c03b947caa1b05540c4550b82aa4fd40ed5509833a05340ef55078fe61fe43ea55058e822012a81c4212a031a9c24754ff8de62012a7ec65329f720bc44054f99282171aa7bc4e30ac21fe429145cb9032172aa7ac57929e720342e254f1927e25ac42b8939275203843529397130e091408554ef8f120d3aa76c8230b994bfe2da92fe91d323a449f54eb82a2051c01754e9922e145a2cdc8190b35539e0aa818ca917522c365415d819a05740ee5455902651549ed54e5905e2582a71c88911b5538697b85c6a9bf4ea442954dd8f1e10842a554db82e60c62a6cc0e90921535e3d08564832306440e154d5927e07bc42b8108a9a714a41dd94d18e6e05a428b54978d46525a4cfc04b01a10a9e3cd81a5054e0db2439c873133d533e0e294790211533638c87cea997066c2a554c98402061aa63c62f298553162178476a987018411b54c1a8aa17129ced39d038952fe3178236a97b1a8c24754bb8c720f822ccc5990b9152e60fe8114a96f06542b994b58f0e152aa59c24b1ef952c62b385c8a95f16542e453c181164f02a56d46f29574e0c34c549984165262a54c15503b9529e21980aca94b10bc24f54a387721052a50c5910b99527e21786cf835a1e842b146c98d9e1f74364549d8f761f8c365459b8b361732a4dc7270f9d52669ed93a70389525e071848ea92b215c08554938c2a19b2a48c0a101ad523e0e293a70b89523635183bb0921522ea4185c6a9134fdc04654878d461b32a42c5c5290725044ba54818d4e09c2a3fc62f283d51f6085947b92ee1b32a3cc85710dd51de48888d6a8eb1e1c2a4546b8402062aa2ac7bb2893254449d5439a7b650be97b810aa847236442e5411912e21d2a01d399088d4fe6055888ea7ef017402f8206a5f3132c97c93daa7cf07e44a553c582121b2c4bbc85b12ed) (q (ReplayFast.packedGroup 6 0x21e26e6cee91cca182c1e18e9908aa19d41d285b50b6e00e41ff897b11a24c2421584851cfe514c6e68053105120ce41988d681cf039c1f48e7e990732145a1856d19055c2eb7684f8ae1304641628140ae0f115c9b34c8f8b6e16d458585071cfe514c6e6890b0db60f0c74c83a509be20a402780532796356c30c818310f2389421187590596323ab79d36729c65a121e1c5b50b6616dcb7d8deb2de63b0c1e18da9025613cc27a8e6509de3b7477585f30c1e111c0508d7d007e5b9c46a935b134a3ba2b82c5b50b6616dc220843f004a5c0e2f984ee87873ba473297031afa00ec2da85b307565bcc76193b91c1604642db83a10786111c01284ef0dda3bac4cc82c52d1f5a3c46d43c38c160e84b7d8deb0cee5c0c6be803b012216d42d983ab2de63b0c9dc8e0b02322c2c2f585f309de007c4cc934f2796234446d8e7f105221a41e18141052a21e2b81c5b50b660eacb798ec32772382c08c85b7275a3ba42248e650c16010c9b3970191b621a4b7fc2c102815bce58585b30b6e5bcc6be80a1088e17acb6fc5b50b6e3b4cb4396deadfb0d0c1c656f789ee1f42b79d6f31b525bdc7208ee90ffa1fdc0ad81552dfa13dc76e87d50f6606f459f56fd9c823ba43fe87f71dd61f4416887af18115bdeb7d96f71bd55bee2d985b72df302ac3438446adef5bcc6d48ee91cca0e9c4cc934f11b60d0c444946f05660e5471282cb056a3bac70581292deb1bbc15756f39dd25bcc01d811b074e04f443288d713323992b79c11b02722c2c10185b50b6616dc0dc81b71dba39049f68eeb0f9a3b4c0c48e651d62141c173860b07f639fca1a96870bc217ac2f684470e5a009419c82c1055a382ab78cb1319b95bbe00e80ce81cf16d42db83e508060f740318d5a81cb03940738828addb16d42d98d70add716d42d985b707b60f742f5801d088d5ba63fe87f70f9d576e02295db26cd5b9e2369366adcb1ff43fb87d4ab8308fcae056e38e521f4aa2bc1190dba1844020814128ae1c3ab70c38703bd5b7e2838e7eadbb082cb6b85c4adb714ccb6ac91f11a52c2eb6a8b0a9a1716c42da85b71a162c2457984a715f9342e2da85b71a1612d42608ce49a1716c42da85b71a1212ac6784b0b9616342c2d885b50b6e5b6c6848cf109523ac2b6dcb0b1a1616d42db8eb1096612fc6724d0b8b6216d42db8d1b1a1633cc2538eb0adb3204c26593db2daf520c36655a58f1e5694ab44b0b840a16d42db8eb12dae5b6cb6e8d0b095a12d466796d916155b7610285b50b6e12cc26584c519825b6457e56db840a16c42da85b71a12346c25784b7199a2c24b6cc08b02295b5e75885b10b6a16dcb6b8d091a3612bc25b8ccd1612022c20e56d79d6211242da85b72dae3b7423a8ee91cca3a6430596db0966132c2628cc115fa022cb6c8416adb716d42db8d0b095a12d42428ccf161639fc04596d9a8a6356c6e6805326255b5e2dd8ed2adab200c3fb86d497ab14b42978bd4ada704ac2774d71875a4ee26b3cd7128a6359ab68c06307b95b3e40687bead9b1e840d6836aad9719d4b38c60b2ce152ee03694baad9350f43b153cf82321b741628141279e0a82b63d5370ca1090e20086050eba090c32956c580b208bab61c62f2d355b064448970ad7f09cc11b566b8126116cb355623812619d4b1156bd8c5a0f7ab5dc5f304cd5ae640e87772d6f1ffc36a56b589ba002c1e55375a6ea5a8ab59c35104cd587630882d12c3a0882b58c7550a615abe3ca855ca65f0b3c0db932ead5b1d5432756ab84e60994b54c5eb046d5a9e3438444ad4b53ec10e56a388d21b0c34a56a18126117405c56398cea1b0cb1c569f86a20abab4ac0930cea5a52b4ec61d07f201541e4569b860a08e2b4cc7970fa155e630f9578ad2f102c3618650ad2b11742155693860a0ab2b48c9132d1f21a40a0568da7d651bab45c46f07655a2605480ab06d556763a4959cad0f0f6c1f1806308395a160228220919308841bd88c911055a0e01e80371ded5a06a3b9366acff228c43f567d82421b9426f567b88aa19d434c5679801a0a82b0bc4752c2d59de00b802501a559d600e80d2ace7005c01280d0ace34d9c9ae8694acdf51dc26e53478db64d1a9e2c68f278959b63ab870c934b19dc4d2566b8a7610b2b34c21b2ccf4e0c34a56638c3a1b0cb315665817a15cc98d566387e21942b30c61d0ca15396300861d07e21b0c32894e50d2923b6476842aacbf57fc44a884f2c01589e3d99626acbb087ca7183b2acb7074c06b56598be609a2b2bd3b50769595601c83b5276a01f2b29c8dd11a20ed2a08c67d28224fcab28c84700fd593e9a583b2ac9b4c1412a564b824220a2b24c1290561591e02a807eac8b010412395c2ac8717cc3965641808a58fea8b821eac7b024405c563baa2e0872b1cc44f0d2958dea7d8650ac6b19dc43c56338cfa10aaa7cd4f9116558be30182c52c5d58c648888e2906320c410e532b82320b04995562f8dba583aac5d58b25ae33142558aeaac5b18e4036823aac570104164932aac5319943bb56278c1a08849c1931aac4b0074068562390fe221c4419309109e4d6c21580b9096e1a52b10c24700fd587e049961d910e213c05e561b8c0e011420095170441586630e83c4ac2f15349c9561580c60f82b09c0970cfa10b2b08d3eb0441583e3aa870cac1b) (ReplayFast.packedGroup 6 0x2bc40187f70b6216cc36a8d9d08f61b0c2d280b719fd33ee2da85b707ca10141ee80631a71122633a8dac823f047c2448502999316d42db861f0c3a3614a298d96994f2d542b68cdc96cb2d943ab87551c3d2d9676d875d1c552a4e2d885b319ae33742b6815516a9254eaa9848e8ca717742eb96b4816f06c425a80b68bbf1814202824b0ca516fe25a80e3041a538408545bd8b6a16dc30f861d0a7f36fca298e4a891701841828273046512266f5811f01ce1fdc2da88010b6e1ddc67d8e4f1cda39743aa8489091636fc2de853b0a7e39641f283f51cca392c2f683da8b7b36fc10185b5100216cc54984f9277237e418d8183194e0bec70a453f8c3e1d5430183a50a7639647328b650dae177c417853d8482194a245ce6d1cba1d5430183a50b6a16cc2db94531c961874245853b1cb20eb49dc8e651bf22d9436b887912fa0b0c386448b840616d440085b3152613e49dc8e650bda060c18b941e8913039c7368e5d0eaa024c1d28d3310021fdc3bb85b10b6a169c2d985b71a8a00cc20689531b7e514c72584191992337466b8cd1091612242df85bd0a7e14f4287850d27cd254e72e840d1cda1d5430185b50b66187c12280530ca6254c4ac92fd1052253cabc84f9075a4ee47328df90dae0a443864cfb9002047c3fb87771bd6039c302803f2dce234446d88dd11123a6467d87570eaa387c73f824111d60b0cb858e049cff039c7618e9103063554b4e84851d5133ee73f8cfa9d8716d42db8dc928a639e274cc0e71d32187c30e8dfc9d33039c76d8401007e1814b7388db108e20043fb877719f61d7471584f91cca17b474c81831ac63ac612596469d3316d42db96871d0d39fe30285d90c3e18746fe803f0b6a16dcb7388d7129e1c1c3d68e419ba2514c7414dfd8b6a16dc6ea94531d0d33ee236803f0c0a0e8405785b31bfa3a84b7388d12612390443c8b6508f233ea5b2c5b10b6e108c689856d02aa2d92732c5b50b665b4a720c5b50b66177436b966b2da63b2a6fec03f0c0a5b9c46b894f1bfa13e2712c129055d37f630285b50b660eb49dc812b09de1b5c383870d0f5a0b0c7064deb823e039c2da85b31dca180c6f58e611bfa3afc1d693b91c123b3c36e84010eaa382e161945e9bfb047c9c34deb807e3982478c5b50b6e187c30e8dcb28a639ea08fc11f1b4e36644788dac9a63181c9b74cef8a7659f2478c09308b6039c30086751b2a00fc9b388d111b62354984885126b637aa42ac6ef02520b8c157411f89ea02bc3fb85b10b6a20042d9847f1a62047c72e8e591c9e398429d899b0cea33bc67b966b0a5623c467d89110efe0ce4b3e92eb1bf1047e0738dfd1d9e100474a8ebf012611bc1d0899911a24c2433a842d0a825a5446a935b11b6214401f86010dfa047caee96a1017a0dbc125820910a937f61d0899911aa4d6c46d885111a24c24237803f01ce18042da85b71bfa3a3474884012bba09046e194531862141c7374dfd812619d46f5c42d01265992698c0af08fe039c3fb85b10b6a20042d98e9d1dc23b5c7638e6908ae14ec302803f19de33dc9b3852b11a233ec485877f067259f49758e0c823f00f430388d111b64c24485885111125a1410e82490482092c6f58457012602f46988e3f1c7214ec08f4deb9c660aec6f5411f8dfa59f408f8deb9b8638646fe8877860a4baa08fd67d08ae024c21480bd085a02e42ee820901c6137c08e811f10ee34c60de8d591153060c71148778b4e34c416b88a910ed373630996849b53236c42880bc9afb5804a9d83b6991f11d49d64b0b80b218941e444d591de5a521e1d43d0ec9039e1e18e991dd219d4732845509aa3b740738ec30a76356c5858eeb0db6137c0068005085a4d341db4b0b81ce3b0c26a8edd07863a6429d8e651dd2356cb3e8e0b161636a41718c8e9ab7115433a890f122223bc46b842d00060eda647cb0b1b52399426a8edd01ce3b0c1e18e990a763ba430584550cea01141db88d111aa4c24485935b085a59f404b8e0b1bd61bbc09482af06a239043d986989617399426a8edd01ce3b0c1e18e990a763ba422a86750086046c1db88d111b64c244858869085a59f426f813d0282025c70586d703760acc6f58e4106a20aac19a82c91c49039e77483c31d32399422a85b50b660eb49dc8e0b01ce36a402181192e020eda073c5b50b660eb49dc8e0b09aa3b747748e650c160f0c74c8455029613d42778eeb1da61b5c3d680e7075e235c4a782c30e1d135626a8ec309e6356c6d444d587863a64b8688d11dd239943058675074a2c2c26a8da909ee3bac36d88790c325b7a26ac4d5001a000cb8688db10d204f40d8813907863a6404b8deb012635f458582030b6a16dc76981870a0e011c73f806307ba022c99044d5ae1a23449848ee907863a6473284550cea10b426a8da91ab6323c7614d5b9cca010cb8688db10d216d42d983ad277213c470597091dd5323e6e68eb089ab0f0c74c8ee90cea399422a970d11a24c24216860b074a2c2c3fb880102b613cc27b8ec31da61ddc77584d509a6141c6478e7f007221e46ad86192797018c9e5570d9dd2399430583c31d321154b874dcd9dd2399430583c31d32115458584d509a637346ad970d11a25c3e1d780e71da55c367748e650c160f0c74c84550cea0e94984842b090a39fc03193cb0c32)))) (q (q (ReplayFast.packedGroup 6 0x570e0228607279616cc2db936708924eb4737844b1ce5567e08d81408bb74f2c6e080610406200414685db2a770c5c11c45dba7963704a0f85db29854be6b078ec28bb7176c30382c11abe09ac6e0806104e6378497c8d672813011c9c1c11301194be60208091044221fc98288a304a617749c14d5f8c7a104a2edc63d030633ea2dec63d0c32187c30e85db1d424f2c97c8cfb0b7a3ae4a9d88f183063a622dec63d0c32187c30e85db1d424f2c97c8cfb0ba24dfc74c9409049237f427b8ec30b7a23c42008d5f08d657729bfd3cb26fd4be630f861d0bb63a8497c86191b824de616082c91d724de474c45db8496176aaa9c4ef09fd54ee15a92f8a9c30c14156801f2d35176e2e880370bb6221c10e45db8bb623644ca85bc9d7316d42db8eb8a8130b2c97cc61d0c3e4be476153878496087a9c1c2f9060a37ec08c829ea6ff37049bcc0612d354dd60208140a5f3586c2de4eef9c62514c6dd4ed3808a1004b1f4eb99bf6514c6db4e758b6a16dc6e394531ce93a862da85b71a8e514c69d4e998b6a16dc70b94531b71359e2da85b71acd39fe97e883e9c83027c1324e338b6a16dcb684dad8406200497581830631359602995c299f736b40738cfb1c66359271bc5b30b6e02842234e338cea19dc6cc96fb1b0d33ee67d8d949b3b0e546c64d6580fa35940738d950c0e16cc2db80451c6636649d684491b3a4de41d94e338c0e011422a83b311aa4d6cb1c8d9c9be30fd41f58e5c9bdf19d443c4de5841a4be26edc6012c69375e17d822c9a4f3bbc77287b31c8d332629d8e1896f3349c5bc46918f5a1c1a14ac401281254dc1d940b78db61c3203ec0b70756039c2da85b30c0e00f434882951b5a33246af807d1d8e4ee4b828e0d1cd213d422483b31dde236c16188891a61357e2da85b70c3e1874720407d999200f46eb8d5f1da6092c7758887108a01f40808eb49baf16cc2db86071bca375c339843f0892332401e8ddb043a221c46c8dee9bb709246ed4def876639a26f2c03d0c0e21fc10e8eeb0492357c6edc1831c51375e1d3930510f2500437286db0686383442a8eee99930f94b758e8307ea3b5a14ac69101ce181c33b8dd719920a546cf8d9d01ce200c3fb86d51bb50a566eb8691016e039c1d585b50b664ee4b828d8908923654664803d0c0e0e8414a83b319f733ec1f58d96852b19dc46888db260a21e444495fd052a51ba6edc3a70b6a16cc3619375188e134c6264dd78d2202dc6eb85b30b6e10fc2f58441003a039c6ed846908de39526edc677007a181c6ed8887110623649ad8e7f2d4639526edc677007a181c10e8eeb049209046ed809112be4c14129826b046e34ec0c18db89bb75a8c6a681831c35375e3488677007a039c30384491bae06c4b008851109e236c4b488872d461a5410e864b076639526ebc4490d2219dc05b803d01ce181c6eb8ddb2c0221444278969110e5a8c10e82491bca38da6edc0b71bb61a42693cd270ada34aa6f2c3951c35376e6eb8677007a039c30388030fee37946ed86d509ee039c3fb8801072a1de45b28c590d863ae470d8e551d520b2cb0d4ddb889219dc3038def2d461a646ed8eac9bdf19dc048803d0c0e1ff410187f71002257c4b49305111257f4129821d28de3bac1a1826b04920904159838d072a1f3c6dc8d3f10aa018474c4de5889238dc71796a326ba39fa6edc5b10b6615ccacf8c4a9baf1124b7d87fd03fe0dbc1b58091007a039c40187f70daa375c59d961d2cbe1b0c75c88551c01375e33b8607037a375cb5193d31d5a13dc75c4dd792be25a498288892bfa0dc4a374691816e5bec07388030ffa1fdc0ff8d871bde1a447198dd706d6376c36a8de50d862cec60e837506e21a5c9c1946e9baf5bec6f78e3301ce181cb7d8ddf1bca0ff4aee8249072a3762348c03d0c0e5bec2d985b70362375c0eb83951bd2376423882490d2208726ebc1b1007a181cb7d87fd03fe0dac6ed8ea1110e51bca3982bb1be221546eb4ea1adf6213c46c8ea1089239fc6ef4ea1adf616cc2db8441011e02f4719c46f1bbd1a464438883109e4d6c05e808f088e19ccb518de48c831214585411f9b524d9a05bc11f016e38cc75088010fee1ddc3488675007a039c30084f30c820e9443f888711b25c1c72c8e6d0b7a1b6c43c464181ce1a44300803d043a0904124845d0cea0e9405788030fee1b549bf847b28e64e1c36d94e10c8218fc68254e18c0221e49ba88d11cfe39529c3c4f31c720e5470e537f8c023ae46fe9639090a257c98496949d43047c27b80b69c6700f434884f71c653a36202897a9c67039c7508e8d26fe38ca746c4f31d1a1b6c30087af28e60b44b04537f89e63a340738601072a3a8436d80e71c3209243ab82cb2bd93b7630f8053048a08ba348c03d01ce3b746af869111b62224775c60726fd3ba6303821c8d23039c73486050d213b7607381831c521fdc400877f1dae1d7475a80e710061fdc2d885b7080e1b54582808b2de13b4e2da85b700aa014c7204e99862e08ca73fc3b31bd710041fe8ea89a7319f443c4691ae0e4d9c2318e8a816f02dc6ca44d79052135c43c40b781ce366422b803f0c0a4d9c05b87a51b5a23549ad84570c0a19d434886c31b39122623d85a4816f36642448dad023e36640738457007e18149b388d12612024c21588db10a2) (q (ReplayFast.packedGroup 6 0x13d42ed89950772104c31e8cfb0bb637c407281830f15200e28386e5024259ba3c5c605008a0ed446888db1216211c7588d511a7a1d4628395ee8ca7176c1dc863d132a015c67d84f50ca64bac1828d5f01cb200431e87f70efe18146f880e51dae387c02282491d522a4c9ec40e590061fdc2d885b50b6e18f436a80e50eba334466e8b130a0e3a92072c8030fee18f436a85b51c3a38a470d85070d86333a02bc9950c0a176c6f8865300860ed446d88691112370c02b96ed0dde039408b811b26fe04ec47582491c3a0c1426ec2dd0559039630281390ca650d415980e483f312cc61040e584064ee202bc5db077218f46b384131b8626546f8860500860ed446b892111b621a446880e5286a039432980610bb60b0402b8e0081cb045c99f938280af34bc48588dd074616f42da85a70b6604f46b48e030a0e50141e283cb0a66332c26e875101ca015c2dd878b03f135a6278933f1c12005c0dc808d022635a26b3c9950c0a176c6f88d671d7238126b3c6531b8626542ed8df10c0a5bb475e811b286a0acc1648d671c3d4ee66b38188a707046c08c8e02a6ff051409e82b3022e046499f8e030dde0ab416483051c391f9e2a487e710714de619a8188a67f16d42d9932f8dda13ba73ac56709f5370e09c8203030d2656101932f0272061c99785b50b66370c72c86ed09de005c32980610bb60ee431e89951cea35bc0898413011939d602081171ce9370e99789951b86046c0208e75ad1a39a26e1c65300c235bc6e18e7527054cbe72e85db1be20ee431e8cfb09ea396428384f71cc24cfc9978418a67f16c42da8ccd0b763952997ce5d0fee16d4400863d03061dfc70a875d04922f5a996c6ef0e594be6020932d043d3bbe0e9942a9b8b4f940a14db5922a26226d6c2c9043d34b643c86731c6d330616082cf1be92a4e469882f2cc5194e3298dc88eb70d441c646539b7e39d42ed83f50b7a1fdc400863d0c0a01143ad8cfb0ca6371c27984f51b961ddc6da8a928ca70e8c28383b511a223744858653079621e402a86db0dca34ec6ea8dad1b6d1d6e02286051cea176c1fa8d2d074616f42d885b50b4e16dc1da88d111b6235c46e890b10d2253c4908eef1b964be46e28dc70a0e137426d8cc1199a0f2c36f878b01ca015c0fcc3f5027a50143ad8195041607e441c894b1272121c2e24dc58b6a16cc1d693b909e2371297cc5b50b66046c08c8dc71ae236da777c0450bb60fd430283b511b621a446888dd1cea16f42d885b50b663bbc6658ccd079615b4005813c9ddf176c1fa86050b6a16cc2838dc7075a4ee46db8eb982320b04a1a4e758bb639be1dc8d5e9ba3009400b80ce800300041da4dc59b6e58bc6ea4dc3808e35ba6dacdd50eaa37226b3c7fd03fe0184182969b046617b415583951309265616482cf1c5e0e5470a498584e60daa478c3951c75176e2ed8ea10496181c2da85b30c7a23c467d89851cea0eb49dc84f51d7237f4761853f05863b4a4c2c3a70a7e176c750824b0c0e16f42da85b7132a234c417898528a63a0cb4b8e72930b176c750824b0c0e16f46e896971b8914fe2da85b70a7d23c676185db1d4200dc12586070b6a16dc206932b1d725bb473a88f102363a641ca95f5059e3bba478c24b0c0e0b24b15800b2c89176e6da8e731b6a370403089850b7a18f499785db1c62181c6e18d67008e044c04683e511e20acc17582e719f63a6402082492c6e087a478cdb50bb638c499788030fee18f436a8b911cde23c26e1cdb50bb638c499788030fee18f403e8dc30daa39be60282c925f1370e6da89851b82176c71880610406200415982e705c20c5c119826b04e637849e88e828bb739bc6b385db0bda18f43038dc29cdf4cbc6da8dc100c2176c2f585bd008e38dc0898e6f011a181c1f28e832c7225a44b08889105e19444788041059e0882997cdb50d863a0a6e1c07d1b8601049974dc38b6a16cc08b811b09de39d26dac5b70b6a514c6df863d1b6a33ec71983e50c0a010c1da88db10d2176c2f785ed0b66370c9dc84ef1d72045cb7f4dc38c7a36d467d8e75023616dc2da94531b7e38cc1f2860500860ed46e288d526b6236c44485db0bd6370c6b3932f1b764cfc12492f9872a3a626e1c6051c6e370cb1c8dd09c170b3c6dd4db58b6e16d4a298dc51b7e176c2f5863d027201f46b38dd11c6e011423086c32d96370a69cc1d32a8d26162ed85f10bde17ac2de85b50b6e18f46fe860325f22614a2980631c663b0c6df83e50eaa36d409c8d391d7201147054db59bfa4be42da85b319f613fc02193b928be0b1475c4d39874201f467d8d67009204a471b8045005e370c1da809f11a234e46da52f98b6a16cc36d86dd1cea4ee475c49859b8237f430185db0bda17ac2de863d25f2261403e8cfb1ace399471b8e751cde0e9c43c867d125a37824c2cdfd05aa180c761960f130a22249bf52f98c0625f49bc82d525f14de64be8dc10c06176c2f6863d19f64de40c1966d1d314dfe6e086030bb617b431e897119f623c410d937985860b2c75c8e99060a4bb2478c63d19f6092447845db8bb63ae49bf8e99279637042de863d0c0e0924ae19379059633ec6fe84f71c9639ec741804508d63b0c3ae8294ab874f2c72585db1d724dfc74c82490c0e5bb473a83a72796011410f888711b2570c6b389991d05) (ReplayFast.packedGroup 6 0x1ac2bd7d7a70bf95eb62748d0eaf57056c60357a9aada12321efc5230a3e05e41ef57a7875a0ea428f57a584260eb437c85fcaf47289c51485fc9443287451085fcaf4305bc19c818aaf3f1e3c0cd8548af3b5e7462a852918915e76297852d18895e6e323864d17215e6637c84feaf2f4bd42925795851a1beabc9c4e527f55e46272851eaf1f03ec103578d8e6602fc147970b1312079c456962aaf1705c4abd578997f219345bf47e1959a12b45644763927a24ec4c589510ec61f84a05578781460992bc2d2b524c60fac9455783a9ba5444a8157818aca07ec293577f81d223ee0b488faaefb1e1c0ca87b910e6070abbdcaed10d523ee1dd873711f55de64578300aee75dccbbc8c3d094a30d2bbcc4b9095a30babbbd1e9239e0fac8df577582364be2bb9cc271842129c60f55a58b565692bb8c8110b8d5dbe05a8b2eaedb009400f80faad9f0ddcba2566f8b721304b375533aa665b3abb5c1690a295da60c1841caecf1fd43ff8776ab4b0e44ad25447a88e1712bb1c4cb2ec55d9619b8778aec712cc566576186fe0ac4179575f9df6402c2028fe4aebb018c24e555987221cdcaac95a6aeb70b0c79f48fb91f61242416c705248520ae415882caeb3204c2e35757808a4d9aba5d74b1ef95d561e686baa5cb12bc2628c3c9f8f4b947e88fc308aa3f1aba9c56708ed5d4601b8eeb07f2015441b417b82f60c62ba7c4c515a15d36022821e9117222c43f5295a4f20fac94a4385870a1f52b03d60711054c0e4af8969260a2224981821cae9749a41f6928e820b4bdc08256c58c4a5b12992d3252b4d5ca64568302abf704c4b94534189662e3a0f2c03d2c7a57ec10e41c9a68210b20e3c1c703ca0722ba4c04104395d1e16a937eae8b15e4a7a93a7039121b6406886cae87323457084b519295d062b38480ae7f2af455b973d89662aeab9dc06904715a7e170969eae730d043375721813a5c82b9bc3812af95cd6408970aae6716343e74cf39a0a14ac6795731835a0db2588c06d046d2c0e5818b11094e2be2b64c7052d915cbe2688500ad935b242e3572d83b2033ab95c1ad03460e32b94c353055d5c9e2c384e309f15c9640487050ec55bbe00996eeae474bc420a5721839e033ab8fc45512f55c769ae83b691d323a42e3571b91a223741e5571998121a3c5fd571782520ab2b8ac1d901a95c4e2ce85a101a95c463ab92ceacab014cb2a570f825e13bab86c15b05ed5c2e29787658786171a05fc7330ec902ee05f800301755af620880632d795c2625a8c3eae0f50f42e353a188ea4e82b82c09f01a55c0609682acadff011c06956f380c60f7ab78d40d08f55b9e36e811905415b1eb6383b2845b0be411656df803a0992b69c0a704c95a362f285e1060a5a6c00f82b0ac1300dcb0442958c0a0a52b34c60d2cd1588e01e968ca823113cb1143a5874a5042ac0c5ad2b01032e2d180caa6c3182c9b0566d8c0659b2348c6090d215b2e02197069da71814769534785a64d1ab5fc4552d95566e2b5959a923312c448c532b80824caaab7c4b52add21b61b9886caaa3082caa85435841a50d24cac56d13294e1e3039386ad6b044cabe56a3807a08726d6c0411b595a8601f97068487187c121567b8c1659eab1cc6012c71540e0749502a9bb066ca6e549b8b3a526aa46c4af29194e561c99394ad2f184c1d74eeb806e3baaabcc2452af15a0e0229682ab5f0dd4ad754f5841653d24ccc3a113315a1607793b6a8e3206ca384e8d8c0a3a329bfc61326fd59be5e284b5179159ae0489300abf3183cafc56658a9a1112b31c4332cbf03cc24e55638e92558ab22c6290c562012b1fc62f2d7d51562bc945495ff162c57f562b8e660c02661c5c52ada124257fc4e31a1d2ba657f8cd515d212d46614ae7ac562b9a687c1a30ac12bfe57f84c70962343a57fcb0d095a2bfab1bc44708ed58d603583dc9edf3dbc1ff83f324993dbe7b783e71ec958aeb159635096213246885635ac562c042578b10ac57131c26284ad16054b5e31883de80cf019c1034af1a5ae2bc457b84b119d12bc626384ad15e1586eb0d84c7098a12e457c561bac362c4425d8af6ac37132425e8cfeac1f0b3c15d904e9ee358ac7b8961b07f2583a7b8d62b1ee23d8c1f88f66ac5758d4b0d962b2c1d58d67b88f5eac57586c2059248ac1f583c933561b87fe586ab0ed61d05820b548ce561da1460b0c825561b880a0fb4946560f88160fcc9274f719ee23dec1f58f6c9ee30ff41f38f70ac1308fc4188078abeb50749698238abdb53fc15755c38b6e03bc10355518ada170a3c5c52b0f150b5e14782d68d631ac42fe545f8ff6223aa1ac0e10996560c9ed53b981c612dc3518490a71702a42aa8444a6ff0114b794eb1813e099a752c7f50ff61f3a700c8150eed26864d08dc310311d9e0c983711022082c2b685c3127a24e449d898b117a4e943b3938b058a070a6e1c5b32aa135a62b493da9acf1c943be4d5f8d465b62697c33f031126560ca899499a3082c0e14b13841a12d4ad64995841607123c5c8112b31194e2d885b319aa2d3c2bc8cd881cb3b842348eac80af176c1d185bd0b6616dc31e8df1132a181402b807d19f613d432980e51aee3b5c75e8e05008a1b943c5887911a20ecc224845515274eb4748478b8ce619d471b8e9081cb194c31e805719f6))) (q (ReplayFast.packedGroup 6 0x4648bf5005875240125b9cd231a5615cc5b958878c961b22c42c1712bc560fe8df840123d15ddebbb983f238e0f9c8e953478c124d1abdec7412f795e463a09790a9b31a9ca6c55f9807257e29c3c037270d610630696a2af5b1e64bd657938e825e4a0bdc74902f52c4631c8b1089af0e9c26b552f8b5654ba4a9c5af12a5543e264950e97ab6104bac4bbb97aa2eeac41d1f70482436a950c249047a4442802c6310bf924de950900508c224dac40d1e90482435ac3fd87f310211842348fc2b1033f2423791beb0ff47ac8e484631fa161f640885c2b0f74d741d75879889e46f28fed0dd048247f2a48c0471fc711d4a484937926e11a47f1525f985e30d42598c36a00b4014228846324bd40167f7844b200961be120900aa5b743c41209240a51b4a3492483f524cd4a3620083e925191296c3792db094a12b46755877a46e0ff490652d780c64b5ac3ac181040d61ce1f4840107f64a32c38c3cd2ac543ae91b824121d561be96d84a519fd344668890e8b0db0f9c1fe92189a23090491344a5a5b612e42528d10b0d718c424996f2b0d30184c295867815215640d7565d8c260114b2e5341a6822e42c32d0e50482483ac31d0290482421ac30d0f70482499a791cf23049608fc88a585f8c6608d2a42d0eb047e3d5a365c813290a1b2a7a6c6750cee44aa0fccc2903f2309a793cf4d048e08f47934f4d9e9a08fc870585d9f02090479053d5a21a08fc7be5341a6822e22425d3d5109659aa7c4d85d222e08fc7c4585d84960904793583597722ef42598bbeac6760d465d4f87812e58ca791cf2304823e1ac2dc23f1f5d6166123823f21c53bc677882411dfd545e6e68613008a545ac2bcdcd29c65a5aa9cc11b2a713d2e30392d09e2f615c78b8249047a3c9278bcf171e95615e123824b047e437ac2ac6070c1a184c94058538c6608dac28c63304f608da78bc2411e2d20de11f8836b09f1b743874f3391a24c242164f159e66090478a52d5a5aa3d641208f18a5ab08fc12590ee88574d342154bd79e9208fc86d4a97a5aa32e2539ca97097213145394a9794de12ec54b4bbb97822ef42958bba97ab2f545eb584bb0963c7e1238f1eb097435c11f8f46aa3f612ca8f4f1f847a3c7a663c4a7198d3416326864b1a096136125823f2179612e125823f22156126c248f591ea20ff47aa5849b092102c202920ab093483c1ff9226906f014c01b8837043d611e979818a9e17010478558458c1a087ac21c05500a64402bdfc7292f7d610640996d6b07f5ddc1fe83f1237560f600c802701ad60eebac86472dad5fd632386cc87bf1ffc31883df2fe94b5696a8cdab07306542b68cd083cb181c0f258378c265772c1ac4b31969520ea4186c8a917204ca45583384020452c18c3a9082960be09a84feaffb1e1c0ca85730a914dcea7a937329dd5ebe0d397fcaeab18c4baa5707af265ebab64c8112d911e2e408852b2e0e1e2ac16c1fb040202b497948c5871e1ccc190828f0fde22d4462982bac5607b41a6548f8b121f3a800c20d291d266e800925b133611c4236925ea91f02d42bb948e917f0a3c4a688bf2b5d60a62b38560b04f016411858258b0617224aec86912b9608e02380d090e70ddc439582189563442c0fc2cf214560768f4875523d9606e8f292b90eae4ad28abd0570582455ac0cc9510f69041608285c48ecb2044398852b0ec95f86ac58af115c90a8e15197e106d1605e4068cc2b02b083440884c72e15604e1ec806e906320c403f58118cea258aaa9c5872aa5603e09584f8b01b4dc442a84fab0170f440375625802658925a5c373169553363fd87f529995e063fd87ff2f0160261f59660b00f0a3cbd848e9a4063f3c23791c6881f23a42075805808a0104842580385764672c00d16f058648aabffc63107c55ff62758564aff71bbc15657f981de12721e1c3c30b8531f61619052908300dc4204c7798fa31e42b58c76a51735c427e4f6f9ede3ddc93183ed25155fde7bb9263080a4ad2bfac63107b55fce8dc9057058a455abcbd7a72f2d5e9637797a4afe355fc0c34a6594ca2976bf897f30a562972532ca6515355fce29797f098cb14bc2958c6494cb2a242948a64afe32a1c2968a62afdf082cba257ed8af615cc67b4ea58e4e3a92bf5c73118d959be04e809b040d2adeb378ab7094e2ad2bf4c13106a60aa2bf3c68104c95f96147955497af2f842948bd69a43029c1034ccf999e34842948ce0999f14bc2958ccead9f082cb6757e38a5605a4bec57e183f60c5abefc4fb0a061bb439657dd875a13e2bd2d7a509fd3bf62028efcafb7161c2ae48738f0e15cc0ca88728ec71c144088762afb315b40ca9332afaf0eb4add8a94afab1a0413157d38aee0702bd6c58b2f590f0e39883c2afa35a1c20955a7844a569abe7c7f50ffe58a2be5c4ad07765f2c2e357cd8c5219aabe5d56d29b15f2626387e0af8f0f8c20a48fb81d212b447d4bed81c22fb235dc5ed0be61aea439c1c310e6502abe2cbfd094e2feabe1c3ad0752567450b57c1862e0c540bb8236ada70d9cb698368af7f16743e757bd89ca148abdbc8092f6d4c8e0fd9322af6f082cbdb57bb841e084c18a57b98ff61fd43e857b786ee15e438287638ec6170a576caed0f120dd44cb87b8af6b24a44a657b38c5219a2bd8d5af06ea064cab946b18d6a) (q (ReplayFast.packedGroup 6 0x1fc11f862708511b1e0ea9546885317fc1d08dcd085221e434587eb0fbe16b42d492fa885317743819360884f0b54002426f8bc61fb42d785ab03ee1f7cb598dd331a204046bf94110d8e10a4213896d0012025c2eb93a91bda09bc4968dcf047e08ba2bec5ff0afa00e44bd96c127b25aca2becd5d008a4f620dfc8d7126206fc6ae8d5708c2146a0dfc5ff00725b0446b89310fda16ac0f881eb0fbe16a46c58d792d663b7c6e998d10afa15fc08087b1037e21bc3634d798072235c49888db1112234498484612922146c7358da51d2603f408094731af238f40508d389b1700e446b893111b622246c584610a3651cc16a8e3d2cba091c1ca8e209b1717fc01c96c10b5616a4b598edf05aa15f4b2e87b1048e390c1ca8e2682573584270812b08c217fc6c588d1075d362e48584d9025611842ff8d8b075e235c49889210b5a16a4299851b1d9a13cc75d4d8f84d60a2a6c5c12b08c20114b4b88db111251ccb4b88db111237344b882cb1b1e0e546c5412b8bfe0114b6096b32d2e234446d93091112237476298e9025625c46d5412b8bd2179c2d785ab0b4e0124095802f011e10a474d80a9014a4ceac74c5af0b5a013c03183c71d015ace22f846308965acab60c3b528ee1362b59c5e328233b7c6bf8e9b2c2e3b12735c5af0b52133c483c907075d13862708e6b27270ff41fd8ed09cd713846e1ce63080e396a6d0d393092a155410344e187ca17a42f385e30bc2368473384e1089211a4232844f1ada397c72680a127424e4c72d840907de350c7248047092a018cb0a802f25ea370a6fbc1d503b2364c9a38e2c89b31b6c2d585ad09b113866d084e11c920fbc72d4dbd80c258fa28dc5ab0b5263a2270cda10a36395c2708d931d92243eb60891289c3368428d8e5709c2350c2048e5a91df37dc9d88dbc89c31b6c73385e90bce16ac2d385ad2d7a018c0248e6b1ada5044017811709c2243c47794911c9a12540935411ad7a169c079809d26753a3e050802e9cd71b6c2d585ad1d1e21fc48584d88a37368473383e50bd2179c2ff85e10b4e146c72d84091a86018c7358d93009204ac017808f2cde35b401e8e8f2822221c4418e4d109e4d6c05580b91bba52b626493649d1f51bc16581831c2539ae4b88da11cce16ac2d488871cd624ccc748e5e9cd7368402082d507ca399c72d85e10812350cb0a96bd0bca178c2ff887f110e22144419309109e253c9ad94911c9a1254b0b8d6d1cd61ebc7168e8f2ae61d64b118e13023237dc16c95fb25fd3a3e6d08e670bc617fc2ee86dd0d2a37dc264963d0172377404796b29cd71c3c2ee94ac9b430f942ff83ff07f60f9c7358ed51aa639dcb5e80451dda3aec9b385e10a36018c2f485e70b4e234446d930911125244747849512e23684024812b005e63ae05482069ddb16ac2d686db1dda0edac74c7ad0af93bb6a3b84d89cd7118476a4d619ac23bb473558e792162472b0cc09b0142223a6b0cd611cd552462d785ab0cea109a76cc5af0b5a58626b0cd611db13b8e1248dac9ac33b8c6b08db10b5a16a4b6d88ce9dc763ac7354ec98b5616b408d84da9ac335847354e9f825600ba742c62d2c2a19b46c1c73d27f535862d785ad0c263b8c6b098e71b063a1402a83c711ba2344776897a9ba716bc2d494909b073bb47718d6131d2374c03683a9041e639c2d785ab0b525a5c46888d32612242c48284cf0202360c0258ec9005e023c05084291d3d3b262d585ad022e04ac26d8ec89ddb11847764ee3b1d663b42318ee31b0563b62d685a92d2e235c49085331db15246b4b8907099d3b8e22f844b1dc63a7c0ea9490b1a316bc2d498d0b1d70fec76c58e9b1ce08fc30998e901fa04046c195dd0892117c06a81d51dc563a630998e72cab08fcb2a58e788123b6214fc6e5053d6396040818a885b19d421658e390261712349c7af0c121a4a0a2c0e902895f8626584b71915562ebf0958b197212d465a58e18e7e2012b53c0ab2d4d637e32f86590bf94b4e969823ab1bb0b541619046b1b730b45fc8705185563663a28524aaeb0d64aba58d78bd6178c33655eba9fe0aaaab9c6112bd553be0c9957329dd635637a86f11009634e3a088050dea149ac68d697120e1332c67c62f0471241e48388d4b19b1bac3748804b197199436a57f1950e2a1403897f0a90303a4a404e1f9c3e081ac64c6a7044a261ac63c73b0e7217f2c62c3b92b1d630e19f866eb1830ce4a0b58bf879a4e4410084a0b17b0e1c1ce58bb8cba62eac5ac813316962ee3318790b17320543e75395879a563a44cc649101e03849cb889927291d7e40784cb316a24f449f898b12d61d7cc5bc7e90d9962d610684cb0b8d62ce0138444b163458c16191fa8a37146c03583e0b15f1cf42924d7d88de35f2c56c635100962aeb228666b15305440a380f5040e067ca7558a78c8e2e92c52c20f05015fd6a068280a65f140c99784faaa031a9440797f4828b1a9ca80814504e1628e0b78184b1432364b4b589f875611dac4ec15503bd626e37782b0b133023402e80630941625e031808cb12b1a0c21f5893870e0cec1ce58918ff61fc436a588f8cb619843c8583b901e1314c1d489f8cbe19643c8414591fe227a09fc05701cd00160a28005027d623631684110cd55b7640996dcb11707bc2475297a59a0fe494b58898236) (ReplayFast.packedGroup 6 0x13fc44d879909f2161c6788049087a12849db87ff1a361bec261812901062c2221ec5ad0b522a14543843c91371ac424d84a1087610f607b957e8247053c1ec895900e6169c2d685a9075a048c20a84e3150a13ac27486b1093610ec2ac854d2a6a140a091c3ad029e0f644ac812300e616b42d483cd07a20f3c542887b09d21ac42fe8439111e07f410080f30ac6161c678889b08225fc46a4844b1a85069e1e695450ffe126a0b0c1a7005d053e49785ad0b5216bc68483d912b201cc6b0841d082a18b41ea85a90b5e29ec53e887b0b5a34240f5954109c613e427f8aff1946159c2c4813916c234540a789030aca5ebc65881ab005e5ec40b0828f1915053e2d785a90b12345453d8a7d10f616b46848aff16c204e42c385672a82328c27181eb2632155421e84430be6053c00b816119160ab41b698071961053e2d785a914fa29ec2d68d0925ea00bc291814f0e7a322c3828d12887b16a42d78a7b14fa16b4684843d198b5e4c2fe492f8b5e16a453e8a7b0b5a34241ec8959024601cc27184f909fe161c0248ce9125e104473184611dcd24be27197912b2614843fc874503f64bd42fe843d0ac90f662d785a907b233146a985a90b5e0f64662892f0b5216bc1ec8cc52de623ca2bec4352fb50f664ac83d909c615f26b6c6b10936128421c82011abb63642fe4d539aa6396c1f38e769aa70fbc1fd8e4891df1ab4be6457d92b216b42d48ccd0afa10bc6ae88ee921318b46a948ef8b5a16a4484457d8b5a16a42be8ccc87b325642d685a907b23334477842f0afb15f46aecd53125f18b44974d53ac2a23ce4798e5b07fe354a479c40907f6350a477c5ad0b520f64666895900e623bc2b281fd11e6223a477c9590abe16b42d483d9199a1fec44780ef161212f44774d5783f60804a2f856487b3256469b83d90ffe199e3fd84932b9a148a1ecc9591aae080444783d90aa613e21ecc9591aae0804447843b02ea34dc1ec83a9024635843338ec109b2244446b81231ac216a44978e6314c2183c1da8031005d199e69b8d570a3a0f5c2d38805104201cc41286669aaf34dc1eb83a912b201cc2d485230ff21d046a7888f087217f4530892f1a6e0f5c03985230e7a19b26a7c1fd092a159269bc5210a3e08043ff84a0989716ac2d485ad1a321ffc9fd4a73b16617f2497c123125d25669e48924925f3b441fd8e62924b16ac2d48c4a921b63649c887ff0e82126c21885fc9213126cbfc86ad1612132468d4907893612743fd95428abf15742af87fb2a95240e0d694d691e716b42d48a850b5e34242d58d19150e1fec35686b11a3613a425d855d11df161c678489b9d2e112c7314897af02126a43dc7990f3a17f2437c6ad111d1fb672f84611dbd1fae58484c31a351f7e73e83e71cc5189e07784a08afb16bc2d685a919e2342466684bb097a346cb428b088a631ffc249852689c329cc53044298c561d042fe412b84e62c42092c3f1080e39da091cd610246049421485ad0b52396c72b84070eaa04ac29844299ac2048c36185af0b5215f420384e1024615f42038d61024a119472f84f30852364a2becd610246396c092c60307fa0492095d8e709b1048e2be8e671ac2180c09180452d81048e301812b1d8a180c76f84f31b56010c0918ed48bff247c4bf44298c06010416a8429123a249448f88dd111225fc76c8ee3043e58bc7248e13048223ba2bec3fd1ccd13862668909124210a2267c81d0da909be050936c83ef24844ac40738bc6358403981f704de399c234844f1ada3934b0b8e5709b2244c485888912fa37dc4b88d9300963f8a137c1f700e6358427085af0b52399c137857d10fe240c4af84cf099a03f435e85ff08ea393433a93d31c5a0764a4888f3112e25c46c9942b1bba363c4bc45ff81fa15f44be895f0bfe393433a971527a638b22ffc0fd0bc6585c72b8df701a915f62f193091216524472696170af909be039826f1ad915f626c8e56885316b42d496b084df01cc7338d61007a09bca379473059638b41ca8e1284df396c27085ad0b52221c491853283ef35840398e5f1cce119427085ad0b52396c28d892f123e14ca0dfc4651ccd026605080d280e7358427085ff00e602640df812b88be09bc09541bf8bfe3b7c092c461120e16bc2d484610d861332091c5ad0b521d540fb83b4813301cc6b084e10bfe16bc2d4809908c600fc1378123076502660398d6109c217a42f385e30bfe169c04c81bf2d82136401880390086243448888df11ae3b641d7844908c2112c6d58e811aba3a6cc7480a1274200bc0928da0837f358427080730ace178c0df8461089650420dfc5ff037e09be2d685a90eaa0ebc0fbd6d50a6106fe2ff812b8b5e16a41d7812391a6241426686c31da902662ff85af0b5235fc23086c3120e1332039cd6109c204ac2be88db037e22240398d5d08c201147768d4f09e625c469b40738ace234c48288d126124bf42ff85af0b5200e4b60826f08c2133c26681010bfe026403995dc8133236c444897111a200e446b8921129e236c42386272b8a01fc11f888901320b0c6e64099913607dc3f68271118216b446e85af078e2224a399309292217fcb60930507421f940f881f5069a10a40918011013219dc12844298fda1fac4c8887b0851189e4c585ad11ba16bc1e380391112211c3f687eb2b8a))))) (q (q (q (ReplayFast.packedGroup 6 0x125e6bd80e51ab2398401e84390332125c27085270cd618547708ee508de4dfc16a82cb1152369a293cd7b007a10e40cc8e61092e138433785ed0c5e372c11e8e230ee607d4772951705aa369c28cce6509f1138607e8d7b0d7a3b8423789992d7e236c74a88512df658f46f444979cc216c42db8ead03ea1204ac5443988723982249c4cb17a110e66bd803d0c26087444388d913323b82215d53d12f503966bd80e51af610e474a96fb1bd2024421544399af6024c215ce61007a184c17f897b11b6214405c81011d590d2e22584852d2e234446e93091616372c3178061046e3e1c1398de885ff0f942da85b7080a0fb407381611cf507d62db8ead1bd60f9c1ff80e71cf65af46ac41f1889610acb4b419981ce092412582411c46356409f8ee5033207c416a95730eaa3b3a0f8c1831b4d066636e86db1c125bb475f4197901a54ca0b2c88b0439016e190828f0e661e2440487050872229c4c4899705ae5c943b087b90f6e0104300856702ca2304ad7834d069607bc0f681f1032e066433b962b118a22c445a86bf0c3607d4326824b048204f442f886310c24d6c48f86950aea14cc17f887910521b9c283805a85ff172450f41f580820874443886702790596382878910120a3c1908439132e1edc3dc85670e6626243b086010c7a229c16b9725008222bc17f962b0482187c0fa8165118a1a7435f84970b92124a24bc5790a5e04f44ae865089272f7c21ec8250da910e645688bd30550f6e2bc820b2abd0f661ca87d0872f0e0ca0d41eb867a504a0dfc7210e2a17f20b0c62d07b501ce9e48072829f06ac0b04125808e3a3a039c0730b5e16a461e4083aa921ee2039c083092e04943f9807302460f6421e85a9029e10bc65c87990a9a4fea0a7c083092e0f640928073024616a421e954d029e1462041c1250fe601ccbd3812307b210f41cb87f50b52020c0df849309c217f421c888f01de586c2ab41bf824a149c21e4073887a049429381bf072e04941ec85ad0b5233c40398a85150e10f4aa684390bfa241c2498d1a80e706fc2d683d90b522a14543843d072e04943fa87f100e613c40f584390bfa14c444d8ccc8a630f6409287f50b5a16a41e784a1082603bc32d87ea837f0f6421e812500e61f940f885ad0b52185424b8ccd083a149c6788799037e1f1c68f87210e56162c68e8c9116ce0ddca05899d10e2022cae98b088a4f161ca744493904a049221ec92507b3209c0924397824a209c1cb80730dda04943f985ab0b5a16a49fd8d18872f01cc37681250fea1fc40f5842f07b256ec2b08d0f03f6172403987190e361bbc3f985ad0b525ef468f8cf116ce3244659857b06ee381c71e828f194a0e5c18b43d98b065e4c4ac41eb8936353c447412580e64f245b081250dda1ba40f583d91aae148a1ecc0730dda169c62598cc83d701cc09286ed16c2169cc6684931a6d04960f5812516c24f2403985a907b2185424b843d029e548428cc587197110f61ec85e90bc617840f5812516c24f242d3854d0aaa154c2178d37087a353c1e685310a3a081a1eccb6103d6146409293c90b4e16a41ec84e30b0e34dc1e684e114c24e6474288f28a330eb41d583a9112d0f6635880831ada21ec2fe8439111e146440241eb824a2d849e480730b56169c2d48a8f151a13c469b83cd07ae33541ec84970d6217f40f5873d31ad07ae2918201111e1a0c402412596c24f2403985ab0b4e16a40f58a8f151a149c09283cd07ae124c66a98cd092e17f4341843119ee12ec6919399264e635a24bc49700e504965b08073024a1bb469b4125a7922d840f585ab0b5204942938a8d151e1ac4250820101de2c342af8cd5097a33dc2188d5c8abf16ac9e485a903d62a3c5468b61024a1ac42508201121a1e6467b412580e616ac2d48615024a104c66a4527a79207ac2d585a9029e11dc67b41eb96c207ac271855e892f18541ec41eb96c24f2421781eb03fa125caab852683d710bc21c8b61279201cc2d4866703d61fe43fd86eb09420f3429886fb14dd14c61d580730b5217f430a86fb196107ae2178b61279201cc2d484e30ac207ec29884a1079a07ac30a879919630f6465c41eb96c21e640f549078b5616a42d68d190d6a241c2178cf10976130c6668b09079e189a483c5ab0b5216b468c89070c5a0f3c1ec8ccc99470cdc1ce4c45abaa010408c93ea96c34f244acc5a90b5a3112497c1ad0f420da2484c3410739226e6a9890907b11fb631696148fbf1cf49c8455799722bac2618cda8a331fe428c8d4e8a4f03bc10085a7100a149c1d483d7092a0f3403985a90fbe21ec30a814f0daa586c65c45278a4e155c24d47df94de298425e89ba8f3306fc3f646fb8b4e06fc40285530fd906fe22f81be8ccf1ad41eb84a0824b04943ef43d9a726370a0f5c4a107ae223c21783ab0b4e07ac2d483d8829f053c74d844b1ccd10f63ff86671a6d0f6698f8a6e83d721ec402888f0e8210e42fe414f889e118472641238fea1fccc5f40838bda17c41eb8d6c80e74f240a783d912b201cc2d685a90246020c1d483cd07a20f3c542887b09f213fc6a785670b12162c09c8d1f16ce07ac21d85a90b5a2a14abf41eb8b5a16a454281eb1206223c65987ff0d625e54bd840838246053c4ac80830876597a041c95900e60f640a784150b5216b469b8a87150a) (ReplayFast.packedGroup 6 0x92ca4a49598d1e283a3c7c80f01c612dc351864928f91b7e18682388c8b083436541e983d226bc0d880290036033c1d586df016a191236fc4a31426038c516820907560a1451284b70d462564322c47b141d07a675689af0ace164c14281e9094617e42f385f50bde284c5128a2113c2357c324834114510e3e125985a83d30a142c9881b135e128c1ce81b10052006c06787a50ace0eac1c18ecf03d2163449b8a0e83d329fc51285a904120e7c40993db1426286c50389e11272038c3518d5f032a1e3c1c789470d9607a4322863f1d3e2c2436f98109d9f17e42f385f50bde2882766cf891e461ecc96a4ead8052006c756989f01a53b161c594189d8315ac5364ebf9d7e2a7253fc4b5099629fa75fc56d15293aee1d583ad2d5d3ab61d5847f1336283a4eac9d50ae615e454749d593ae15ac4ea4e9fa97a54444b94e9b8a5e60ea74bc3a9075a3a560b885209d271c7cbee4919816a37922afc3a90abe104a251c6b909450eee1dd94d30a522462251c3a9075603e42514e8f83f6077a742c1830ef93a061d5925b1cfb11fc5384e7b8d5a126a73bc1a327351f6607c87d89cd70cdc39f8317062a080c0bb98511009399e19c95269cc712fc34786ca9cc311249bf419b833652d272fd37f237d396e8f682c7245534be0b88d2e9caf41ec16a92449c9b0b446254e49ae560d6c9f14e43866a50fa0f3c73303cd38fe19a817a881f204c323852f081d2ece5d9805b178538f6105856d288d38b631a873d2c29389e2568c949c471ab496b4e21acde5e3a6d5c6131b55384e85782c3209d382616582c72475381e39f95b89bef1c8c30b4ded95a65c246294de98bc6590a5e9cbd3096a2f7a6eec8f729b1374e27384fa9b9f11548eb4dcba6e206a499d4dc38592353a38ec7ff0fea1dfa389c7130e3a17f26d5c0452c75369eb8892ca904f20844134da5b15206226d0c0f131d5364e27384fe9b17206cb4c4d7f905e0d2a6bdc463007e0eca6bcc4691f4d35b6376901f0dda35b48054d5d88c235726b6c6ed08c23fb26b0c3e30bd6111a6aec44f24b933162d2854d09fd0f4e1d483d3198935669c091e49aaf488c225921e9aa70d14b3c82549a9f184cb204d498d5a5ffa6a1c73d0efd34de0718529291a55b4c5a4d35a8a61052691c20b0ada1712690c62f1a29347e1238f549a3b0ef433491f68b47168c24048e7898a5d6449e88e7098a565268dc20d2ee134560b7973a9a27519c00248f38c8e23ca687c46f08d245f2685d76f159134263418553088932ce32f98c6996302ac3438264994b154cc4a4ca385860b4416a90449897312c16082cf22f1312e83e82bb20a92f46100808902b2061a5b3c73f31812d8625f96dc838b064c1ba81c4921320844844b09841615b4c71951d0a912bf61259750951b4fc43964a85abfe0aec982887f28dd08ae45186dd023221e4414822b262129be2f685e50cd929862da9504943f53fc158495da5be301a4acc80b278907a6210878f0336537445a892b03d223f424749258a06599427f490d84f208da483c0491d3d043613996a91259041e08381e9021923ce2978813098a5e32462c569084222d62e2951d0a9522c640897e291531e5c9ef48a78982400244dc235046617acb6f48978996520c9ed405b86e6016a445c8211945218e13080a31a412186a6f810a904f0cdc39f877e8fd7204cc5a84cb2dad1bee37d90211fe2118480747e588ce11947f7429f82420a7a3dbc1212cfe0a7a3ccc60704351bee37d846308de4b1237dd28508d249aa376c6ed08c611bc96046eda50211a493346e78ffe61a418c46c5a41e482c1f8920885ff118417f46c1b1ba461c16090888cf7184c30391c68cf34ebc23484611fd1199eacb8c588c3717ac2f186688abf17bc2f386688aaf17c42f486688a8b0844c5245318e7e505a293d51303b51386120932a892f00ec0db80bc88731834b3398408697187c32842ff9346118c22f901c83eb1a9cbbf41e78a5e20443268323044a02fcb85898903ce5ca20f8c6770d310666048882881ff12fc61e40e59cc2039430980ff1ab20bfc0cc86bd03e225ecaee88d5047e4d6c6e58ee126ca1a546f4867312590666072819903e307c4756419981fe356417f8613008a25ecaee88db033208fc12388891b96388c6e6862f273e3b9416883951c7d07c62d985b70892112c9d68e9481ff184c02280e50b6616dc07f80e70332087444388d903e20ecc22493ad1d5a112c74a41f187ca0fac7198e7a81ff039408981f51d5a16dcb5e8e7b00e2184c02280e51a6a16c42da85a70b6603fc74a96fb1c6e4eb46f486730bd6178c2248ee126c20ecc46888d511ba4d6c9b286bd0d8a1b043348ecf03e20d2c2598b09161a141c28687872f6a15121a5c5b72d7a39ec2da8b0b15fa372c283947f1d7e5bb4a2741f181ca02bc2d885b71bca040e25b8c3c81ff07d475685b72d7a0d2c73d40e59a6a16c42d385b30b6e35ec01e80e51ab210e40cc96bd1cf63984309849707ca0ed47568ecf11b6118c42884e101fa040c07f85271d2a11e404984851a1602f40f88ce719d2143428786790cf606542e093e68a4f35ec01e84971d5a3984231861307ca0ed446d885109c223549ad96fb1bd203f47308d7b1d5a118c2d885b71dc212049b293ab096e33a2270c0b92c7a024c6f496fb1d29)) (q (ReplayFast.packedGroup 6 0xaba1edc3a9075a0f6c164850fa2b6141c8b043db87520eb482685072091070e4f089c903ae159c0e1815b1d2e29020e1c36f0bf200b41d583ad13fe0b7c4e682ad055e240c52181c30a5a14a46038a4506721cfcadb41c38fce06542d6813907520eb451d9831011626c410483db038621ac28788390a16545c92547e7872607a4517450f924e16b4283850f0fcd27fe505951713fd282e4ff83a907560eb429683e9231246347dd91930c261b6ca2e96a093ff0ea41d6917f0a0e45ea4f0d433139313dc4ff82e1075a27247dc90473112588c8c249c993c227241d483ab231245ec8248fbb008a184cb6593e52b3d27861d483ad22fe46344e4c3e92a2d2296143808c903f07fc40246e1808a184c229968119dd0c56309974c85431cfc18a412182420d1415088a527e516361f384851af64d34b4a454382b613fa2a0c1a106c9144ebc283e707fa4a4a0cbc6132d4106460c883e51416008c00d83ab011a044c23d8197141d134e1638dcc873f184caed419187560644269839f0a2649d4953844b2565144e73b85f90bce17d42f78a1b295e15a4510439f94260e7c4ff43db81c6278451f84a3145d0e7e1cf84d303aa06441d583db059e421484b845521590f6e1cf84d303b20f6c0c8439f873e064226fc2d1059e42ba269c191089200a400d80d7073d0f6e1d58d5724190e7e1d58197a5523ffc92c845d1fd10646507839f03220eac1d6859f09f6074c23c4191873e284c5058029075606442ce96b508fd06462fc85e7075a134c27d84f902721bf4396881f0a2628b42fc85e70bea17bc510836f1392082c1d583ad0af220341ed819724ea4b1c953977d0b861b846ad84df12764e940c84513939a4dfc5248a450af249d2269c36f141617e42f383ad0b0e1644289872d09fe04e40c184d3139a29245218a45101a60e49d3955089a717e401683ab09a60b2c15a91a5255649ec157969706860d4446890f922a5134e2fc802d075662c48e182af2d2e0d0c1a888d1260a134a289c5910b0e159c1b785f9005a0eac1d6851324b249b42a186fd09ee42142a082c10592460421191c28a8327345248a43148a15041ed4543875a49b41d592590e9a282c93d84ff0db6060c8e1877d059628ec4e68a43148a55cc04586650a8600f44d89499148d144e50585f9005a0eb4c1b969726fe2344982851309fe060c2c682ad16ce07a4a28458d804617bca278239316208f416591128a27282c2f784f70a26163415a82c120c61dcc19c90ab283e0904816458d941617bc82782c922c61dcc19c91a1283e090486445138bf200b41d582af055a0d0c1a8833909a60b2484b93f32079134e8ed93f322610e7e50985f90046179c2f7839f241a60dcb4b88d111b6242c4448dcd09a6144c51c858d0e5a207c76084f720ee0b04164917123665a6c3b990ea9d830eb491683ab243e00b491a8cef13aa45c499c855c8b1b0eb491683ab243e16342ce91f5246928e61d6859f10bb055427d45138a2648ea269d20d2d2e236c4448dcd11aa4d6c4348045141628e442e84d3247521762fc85e710ba29e439695b314e2429473b8ec1246942960d883ad245a13dc83b811b027928e69068dcd0bf200b42f38513247621743968a79147213dc83b82c1059245c421191b29473274491a85792b6229c242ec3ab243e48343d2967b2471144e9068dcd1416134e16589712366060c83b439f94260e7c42e8513058e0b3c2699837147216745074a3985a20b1c5058a3909ee060c8fd4a39859e0b1c01185e70bde583ca199063265a5a6c3b9902d048242aa289ca3d0b3a27341d483ab075a29241ba8a3903d2240c5178a43072627849e48a45211e4dfc926851324d9423e40697d893c3038407489b1194628fa289c3a9075a058c28985211481217650989ff073e17e42f380290bea17bc1d582c7059e283c269969711a24c144e489e106e216340f48a1b04ca1724510856d254e4fcc8a844d39416470c0c1908488470ce4156439f94160eac211839f24b25a5c46d88891b9a0b1c16791db0306425a211ca0b075a49b4b4b88db1112373416382cf23de060c852439f942642a41cf859f14790e7e2fc802d073e0ea41d583ad058e0b3c2cf8155210a583c831908f0c265a5c15782ad11a22364481959d060a23745368a6b205a134c3128b0b08462172854ce77215247d629d8a1aa153282c93a969711b622246e682c7059e47d40c190a89427284c92dc2b32a2d3ffe22a8ffe94270eac92c83a9249a498c2428a130946328c503828aa41300dc306966704393ffe2378ffea22319d422a869494170ea47b78a0aa1f34c149f9501d875611ea800c23f22213fc611f90f89fdf13fc3e684fa941760c45054f3389ee11fa773c2cb1a9d3b96305971e9dc30b0c9d94edf8d4a1a8c76cca31094629a276ac60b0d2a4d744bd4ed18ff21fc43bd4ebf8a76584a75dc625304d3ab604b867d1e653a7e3fc87d08b1b163475d4ca387520eacbfc4c4b81c2152610681088a1314242a44b098cca104a53fc0e112970834ac185c48a23252c28485112652152240fc81f2941281e1d483ab1cf527564ea8ebf13b527861bb8a2c935f167423b41e985063ab40f48285139227842ca89af0ace128c5034a259946312a503c5f90bce17d42f78a13144a288407186a3096e08349ed96d9127e) (q (ReplayFast.packedGroup 6 0x285c2d685f9005a0eac1d683db10161424481855d14ae0abc3c1944f149e1cdc45f450983d2008c1d495b110e22a7440583db032e275c2c18a4506ee0eb427c86fd0946285c2d689d5151e06543c393fd133a265c4668509128d0ea61d48023075a056c27d43a983d20ea442e8a448753179c0f48023075a13ec42e8a6513e60c942af81e90046299450b819700520ea41d5850f137a1054503818314fa254c25596b51cf9179e0f4885d153507a650b85f90bce17d42f7852b03d25e8a3f3c31f2b4d07a60cb80230bf200b41d583ad0fce160c4e189cd03d2272ca28834116ce273c156831f044a437485f90d521b21b8486947e78a22285c2948023075a1f9c43884f909f61bf409c895914ce1f9c01183ad09f21bf427d813912b215b40ca8cd1274a24ec438820b075226cc5848a9e9367638c9ed84b3137e328c54049598ada082c406977c90e3008c74947e7832e008c43885830fce2034484871f2fae0e32438c0232fb91f9e2c1871f142e008c1d583ad09f604e43f38903273615744388855031e1e0c2bc944f14922964528828f02d21cdc4fb834d063e5de446047e78416285c29480230756297c54a89592e8a02bc23f87e714d925661d48413082a19940458a91099626e2438c1390dfa0eac1d689032736157442a818f0f06513c668886b10e222f44ce87b914922964ab38a5090bb0eb401184fb02b613e42fc85e72b62172c396419780460eb442e402380464f2474b895914ca065c014801b12120a24b9640239d2e4f244ac8a65142e065c01185290bce00a42f781e912120d044f3866b28a20764b5a8f1680474f244ac81970046179c2f7801b0752298c33589b3011a3dc24d9c3a902263dc24acc1970a1e00a400d80d30052006c2cf80ce92a70ea41d691cf0a0e478a47cc3391c0d048637281208b2b076c2c9c1fb03111646b6a83b0832f23e43f381968b070eb44e44543880e493a288c36f1211128e1c981e914690f6e35186a514fa128c51a4197a03a144447c85ad0a0a065c1468567075a29c4295852914ee296ca278a4b0e6e150c3d2871f0b12276c27f8a6d041604e40ca85830c7a199453a8edf2db226cc6518a6907b612cc1b78813288d160e1d48e850831150e1d48543161229d22a1ca7114f22034146944f14960e442b38edf0a8629b42d2878702aa251ca1989970dfa25643da45438ace0eac1d689030b16294c4e8828f15da28f437e85428a2323e480e87e713b2164c47c8591203a173c3f38a790a1e26cc53a8edf1016160c536878712a616b42b3859513a208240ca952f0a21254e07180e11db11f9e1d483ad12a6274c3f3845d13da3f9a4a9c3a9075a278450584572022141c7fb459191f2254c507852d0b2256ac53b4a0f8b22296a4f6c5071fc11f9e1d483ab075a1f9a4e9c46f08aa274a4f0c3a9075a49c4283925093b30e4c0f48a3093a70ea41d583ad1fe6141c7fe48f99d2e285a445c15b06760bb20cbc5f90bce065c74b88f913b2274c2d08a1b0b3e29ac51085f9005a008c2f783ab03d228cc4458a4d055a08ec4f682252186431422b8fa093b7276c2cf85a114f1276e4e8859d13b527660cb88f913c2276450785f90bce286c0cb89089443057c3929432943705540ed943303f61cb4509c33b0311283e0cb88f913c216844ecc9d70a5624244ec4a0b87520eac1d68a0a93c316442ca89e094174a8c283928693c3254c4e849c98e4a150a4dbc33b27c123e69e488f892a70eac49b48f992a623e42958ece91f3254c74b89c914ba2a1c40888f9203a29aa47cca87041606c42b383ab075a11244db8a8b0b4a240c52a97b106ea56bc3c488f8936f278428789b693c3162454181950ace229c05a84c1038204e4a198729059e29024e4c3ab0b2224dc5354953832e242451448f9917a04e44cb94330dfa1ee23f3d2570a0e491a287c08b3061142e05a943487b70f6c4848a7687b7082c0ca84a70a1624241ed8a888a1707a44848a3687b710841c995030d4e03a447c89531252142c2a341979d2e065a0e1c73f0ef5065e0e182b30bf2179c1ed874d032e50cc3e6872c832f070c27b83db004617bc0f4850f04760e542fc82b3005a0ab41d483ab075a1f9c3ac90bf22b23ed48ae915b22c2016431283e9032e141cb8d47e78bf20acc01682ad22d627241908a4c8a1f0cd43f3850f2f851f9e19a81e928a250fa1edc39503860acc2fc802d07560eb43f383db055a0abc481850f1512381c39f8e67075613dcadb84888a1f17e4159802d055e0d441a183a913c213dc2878a0b141e284c4ff8fc505923e5a509c3a90756422c16491cc941f44a4164903694170ea48dd82c920fd143e283850f07560eb41648f9b210642544ff903a93c317e4159802d055e0d441a183ab075a27845058507254a404c8a789ff24e5282e1d483ab25123fe4929914513ff024c22b803d0c2619f44ff936693c30ea41d589e10c220b2c8e68fc5225246ec04996a10cfa27feb2688d093c3141c165850f87560eb48ec8fcb225e470404984570cfa09541f4934b2d2d0f6e0e183a9075a285c1ed84f713920b2c28749c987520eb48cf8507232526c610497b08fcf070c159836f0ace17e42f381d70b2a162c2d094330e5a1bf43f383db15162a1c541880d1cce1e1c52687b9132e22f4ab4838114a91f9e2fc802d0702) (ReplayFast.packedGroup 6 0x83c1918fa3016a4dfc86941eb805626b40d680cb136a09ac1c389c504120dfc5028193071228ac070839507320a2c50b81e10726272450a85ad02d220e44248939113a261c34e85cf143a53d426389bb141100ae0d68a1703c2032c1b789b5072629c45028a2f063a0c8c51389cb03d60e6414489c51456288c3c486a5101600ac4e48a150b5a1cdc3f788a12902284498f85e9143a1ffc3388a0d085e03ba2f4c0cb0bd217c43bf877b0cd60bac045818c93931cf469782eb0ef500ae5158a23101626d435289c5140a09ac2fd802b004e17dc50c87a3035e272450a85b50e7a05c44f388050316570cbaa92d6939315cc2d5873715da1bf44e44a2f83c206b45388a05142e26d4065839907120e541448a2b144629cc3c486a5101628bc50a873d13f71c943bd41ad942e27ec18f81e10196084c1078211072a42fc160828f0586409450290e3035a0f6c1c18a19138a28ac27b857321b929ce51381e10196083c51185570c920e5486f4a7186fe032a4e7c81d139d29b61fe8d7a94d7182c9894a69b09a3c52533cfa304823f3a51ac5e514691636305858c8a131ccc2844a6586de3932531c8211cd5297e3ca948e94bb2bc4ac545f98a5217e24e5c33b1395296e022933c94b300f44a14a57866a628a52ac6071dc5294e0b698e483d720840f5407380e6366a528c0731ca5293e0398d4a949b01cc7574a4b80e63aaa524c0731bc5291e0398d72948b01cc7594a4380e63a22520c0731d4528fe0398eb6947b01cc7384a3b80e63a9a07ac01b04d626d407a4a39aaa6140a51bc20b288d28d62f697a49467129454b4a3187ca5f221d5c529075528be2d69558941f183498149f3872256024f6c0f730150dce85d823f1e61078651889b48197285c51780cb136a084c10789dd044a430414789f313f5032e0f080cb141907864f6837303c2166c50e8a33097e283a065c9ed06e6032c51941e1946627b41b980cb141a084c1088373288a281451980fd004e083c0f08345218e466c3068d0f1f7a4db479d80532c11078650685f713da0dcc0f08211041e42ec013936d1e6208fc4ee41e18b4211240f092e9133503be077888e946727744f683731466205c5178a17136a0894109820f312627ec14782cf02aa408a517c21304220dcca228a0493db4f244f64a078576408a500c0731bfd27b64f6801b143a27141b985fb0bd217dc10785f11402281c8768a2f0b3a60f45068a731f4a43c422e90e6945f16241b94a0786e6159c2b68a2f143125ce2b68972940326d45058a07140128ce6c789b49463089450b49ed842608441b9944528e227b2517c79527bd28b616186dd2ae528a60398e349443068c2c594a88b0b161422148239046528250dc03f2c01281e11289dc86e7084c10889dd06e60d9c3f88a0686e726d450b89dd044a084c1078a0513e60dcc4fd828f2181285e5058a008543084c10782a0941f0a2451142a1866e0a82505c213041e390a503c9b50bf6084c2f4820f145624244f9839d144e1cb44fd83350e0a280411290cf057643ca4fcc26b26ad27de950988293e7084c44549ed93f628141b889c486e727ec51583731409279e0b898ae93c31c7c3be49db90261a8ca3d951a936b27744fc828513692766c378faa93af205c36a49bb903a632a4dac9d7144626d44dd89d913b624242ab49db8426083ca8f818306760d044ed86492332427c16089fa93b717ec2f485f70be25e8a4ecc5fb042617a42fb820f0be22424a1f866931025e8c1918a009377275c51189b5072a27624dad3c913f215144ed89b51375276e9e489f90a8a132c25b8a7a93b34f244fc85450042083c00c984b00e202344d68a11143a038c3518813041a042c429885911ee25d49dc8e6f0d9926d625989b493af0a0c4fc49d5a1c2090490145858b0a111a1c7c38f1de1274e7d1823f1de5151607c86b90a8927461208fda939f19949cc49cda47e0b0c8b949cb8426054c1c382ec9393084c4e1c15b05e51a9e879823f1eb906b60d686a6937f1acc14047bf8e7a55840b8828906824e8c0c48049312d1ef63df87db0f7926f63f9837f073902fe40880be93732afc55c852b15750a7611885d9053926ce00d871f0ff262ec700499786d20d943428e4092a70754050899e91f7337c5a8857319a9233635786e68a7b187c303853c9183132c25f8aca91571cec31d48719ede22ac43883fb07d23db245fc5a5265d22de00d879b0f3e637a455c8711ebe0fbc7b1487187ee1024201924890bb11d427c482b9fae48940dc90728d4f084c10887a106d906462718d82820b082c2bb84c1016a0412091c1232731006e00d81908bf31a9c47d45f5903a58a22f7c8b71101179e39f83188b8720342e1458387020e722afc3350a2b206c1c1839c83db14540f694748a1f20ac03f45098c9a0c8cc0a44a38d4a5b721edc3810a810eb61ca907c87571a9cbe543a9904a62f216bc8ff119a12a4210988b296907a61ba944a832f1094414402d870e0bda014c7f10739008ec0c893a80373a5c01180290036065c0f483a92b6221c41ed8a99005a275414480cf1d0100b60f48023075256c44388a9d032e275c2c18a4506ee0eb427d813909f21bf42fc802d0756240c52b82af289e293c14795af118222ac16b831f13e50f6e0f48023075256c44388a9d0b062914251819713ae)))) (q (q (ReplayFast.packedGroup 6 0x50cae08d3a8a7706d4759805701ce14f46e080d90892184c1d788db10d214ec0c195c11a8d14ee2b385b50b6613ec9978d972dda045c29d9374836b3acc02b80e70a7a06d44aa83e907f639ca4aac53d07bb0f74725453d8b6a16dc0b043dd87de39520dac1b507b914ee6cb82c11bf506d620f8e8b1d6603642248dc91cba184cbab804511b622240a1853b036a08720a1c0d90892184cbab88db10d20114b7684f5267e38146d181170582050c0dd88f087bb3acc1ee447d9d4e39541f68d4c87bb397474896eb1cf20f9c75441b581b2159c2d885b30b6e08fc6aa847d1d52044c57441b3880e0fd42068d4d1c6639ca09ecea908160fc466b40e9811e00ba02bc53d02723a2c02b8eb3063a159c2da85b30b6e329c27d932f2dda045c00f83dd1d6e0104303824101b211241d78d4f11a2236c16088dd25fa21a46fd813d00b23aecb628955112206cc0da80e913e5329e29e8e8b00ae090475981390c0e0364224856709f6329cb768aa7080237fa29eceb30a7a37c465384050802335e7428d54994f37c42da85b71cba392c20696d11a8914f6745863d19f60ba475980d90ace1ff43fb853d0e9a3abc4abd74101b114f631e8cfb00fa015c06c84490b6216cc29e895712b62364b4b8d6f03a6194c38f8ca719ad255e07380d90892181c29e895b12ae23649ad96971c5e39a406c84490f664c6c0f88e969a27010c6894eb789c237e2759c0d90ace11dc75980d90ace16d42d985b70902107420980a100c63582759ceb31d6e0e5474587730ace3acc30a96e515193ade2da85670b664cbc08b8e8b05660b9c75b8d951c5e01040dd814310ca2214110860d1cd13ade73080d89a77355469d8d511d6b141c4484eb381b2159c24080d91d160ba43b985670ffa1fdc757c4771c6e37a41ca87d49cfb159c28c86d701b2112476d8e7d1cb9194e2d885b311f6194c2b6856b16ad3ab616182d11be910ae080842a9bc7378c6004eab8b6216dcba14ea787ce0fcc6a24de3980615ac6044da58b6616d46d28d711bc6367a745c0d90ace3a2c7494aab81b2159cb768d891d26399455584809d471844161984e90670b0c4194e979c9e5bec6ef4cd38a5e14ac6694e93aea60362745c4810a322aae2f98e36954f5d5ca718314954b2aac552856b154d2c8e323864b16453a2601296369d0b38cc73c4e81862a184ca7197569cfb183ca2e97569c8b380c2838dfa9c031eb43d88e44889b1ff43fb96e281b3113406c8e009c87390c76d4e7789ea14ee748853b1d7939be0af96e081b339bc06c4e718226011cb3a808c9cdf159c0ff81552952159c10185b50b66061c0899677265d39ae5e7856b178d398e00e808c81b303642268b309ca718f436a40d98b66113406c4e4d8ace5ba2721c2c31c0938d672e8e051d7a1b847484b5f868256e25acccfd16be15ac5ac4e018b6230d267ec56d0af233f26e2ced71cba60146e283b69bff0b047024de385aa3b2a6d2cda51b660b0c6c44da585aa0b047074d9b837638e228cc5190a05363e42280349aeb004cb3a4d738db61b74233ce592dda37e2226c467089a119422c8e8a889b3a742268eb488cf16cc2db93ad1ae636042338eb49ae711942388d749aaf167438f94369a971c5c3bd49bd8e6e5daa151c32f137a00a41514c7d85aa31f2391c0a730e91c5e39187170a9d34be41298d499ab1b7430487af0cee1c3c4be93051146354a668c0f301ee26b2419c60f08d61eb441983b69967115475696968e831d040ba8520994711d4b8a4b179fa60b0c7da4b0985aa410a578c7952e652bb639e877a91e70c844794ab9a95205542c94a9f90261b324a6c0e1129924068af82c120bd216e10680e110261a9448088f71142216c49c896d27ba09c40858109316a1714aef86cd00a600cc23886770c021034122869912ce211403f450b8aee142a54ec4e30a41277600c89dc80cf01ac0334a9b8cc619742a74a99816a4e7254bca2b03b92a56111941d0c5e04fa2c7c81b0716163a548c0f7005d2a3e1989526951716743eb4a8983f6076c543c0c1018e17c2541c58b1503068cc4e4a7d89c655ec2c4932294f7065410588b4929b132c1069438925312dcb9e47418a3e558c3a082ac8c431e1c1e583c70c4212144a68929296929e630882cb049259b4af3821a94ef3e0c93c83ff256d29d632f88b710f606ba539d5bb2742240a538c7ff0fea1de232bc0c3022919562ba8e628ba3195c2e88654806b00d403f46318c6262b200dc01b1b491c4e00d8712945f006c65949078036241a0dfc01b037d049600d812490f7006c43d4429803610a20a7c01b029d149e00d85269457006ca89489f8036227a513c01b318d288e00d98a8943b006ca6d4a198036623a50bc01b31bd285600d98469423006cc1646b180361ac24d0c01b1341283600d95d09033006c40c4a09803656d2502c01b162d272e00d94ea935b006cabf49ab80364d6244ec01b280d057600d815c9093006ca9a4791803626aa37ac01b288119c600d93cc8bfb006c3c84173803605ca2f8c01b25e517a600d92f4805f006c017454f803617f216bc56f0d461a3c405878705ae26743da41eb8dea153c27741e180364c9c34281be835b0104b08402b88ba11bc87a4019803207ac5134019805626b40d680cb070e27140138019019e0e541598a1703c2) (q (ReplayFast.packedGroup 6 0x57c1f284fd00ae11242b38203100216cc2db84fb09f2001c1d78dc91cba083c317969711a2236c984888909a6194c2a784470dde0074a9d4653841e0364224843726fe60dc15a82471c0a35540948061009200ba269ce5d0ace13e427d80d9089238d47488e7710aa584c6f3835109a638ea1d7c4fd02be159c27d84f90b76001c02b83af041e18bc10188010ca60c5c377854f02520ee420a820f01b2159c0308049005e10dc23b465382be159c27d84f90b76001c1d783e525d651fc06c84490ca639647018d51056a091cb2e46538ca637e46a2875100aa091c01b96511225194e06c8449008a5a5c46888db1216211c3a88d3d00aa58821d7c0d907ca015c224820310020c646e38dbf25d65a5c4018db6800f159c06c84f909f60ee41f280570892080c400822306324bac00388910ca63ad47228e5905f608f475d888d11b20ebc3058ec68ca7159c06c84fb09f2015c400820304460c6497583e50892397470282fb10760ebc46892fd0ca520ee41d8e5c800f159c27c84fb01b2112446e88d1000e39741d7883b8c163b5a003c8dd11a2238c48880571002080c111831925d60ee406c8449107639146fc8e03075e0ec42ea80069077239441d82fb0ca708f475d45bb82be0f9402b8205040607fc70f86530b7637cc54a8db9154e255470e4aa780ae2a546dc8653154e03640af8e1507ca11242b384f51cca38ac2f9860f075e234446e8e1b0c82386471b8480952b015c2dd820310020c5c32983b902be51fc20a45bb8ca60ee4553805702be07fc10282031c3e13f42b385b5100216cc1098d71025213e470e92eb0dde141c18c862f0a9e015c0ff82050406387c06c85b10b6a16cc20a8e1b00c201242dd802f1a3210dc66448339ae24bac27c465380ae057c1f28e151d32385c2db96bd1a7e036422495c08a3318b41f1415f80ae080c0c480570a7a146470b81ff040a080c70f815f1b72200418c87f71066194c3bd84f525d638746f989558a0e3ad4b1895ee8ca720cc02b853d0a32385c0ff82050406387c329866f0d7a2aaa419c0570a7a146470b81ff040a080c70f83ef1c35146602b88010406057c18c87f7152a2a9c28c8ae912aa1dec392883292ab2a5428c8ae9154e015c400820302be0c642b3815b10662552574caa700ae200410180d90ace194cadc815902aa062c3378289011a120400e95468ca705543294519954e2a5402b88010406057c18c853d0fee16c42d98dc1047a2ba43bd87250a324bac6fd82b52b7231da574c5b10b6a2eea28cc0571002080c18c87f70ef61c9427a8518954f015c1018188952b057c29e8e791b922a5476b8da30592010411e85b50b66611443f888725fa219c75d82fb1c0a35c4acf8ebc952b057c6e480571002080c18c80d9089208f454a8edb059618445538e5c906713d497588329557015c71480d908921e9434b89671c2a236402283e907612a5697586908a334bac02b880104060c6406c84491066392c28c8dfa906716d41f48dbf1bf2396417d82b50a0e31b2348c0d90892397470285198c260ad4553415f8c5e13f4335815f00ae159c10185b5100216cc030941f29860c5c4528d71009213ea27ec61516d5057e02b81438406062a02bc1430b6a16dc02b94531d063acc1728e4b008a159c28184f90a323a1c09c8aab0dae20ca0a1c5b50b6e015ca2982230ffa1fdc0a1815f152a04fc30a87732876105414294c282bf015c2da85b728a6050c0af8414889b3ab472382bb1c1d057e2b381830a05050e02b85670ffa080c3fb84fd03060b940af80e7194e51a40a1415f80ae0b947268ae90e9a13f40c180d90ace13e428c96ed0dae057c721844d0ca61a4470782bb1c8e074c240469181b2112430882c31bf20ebc46b894f0d2238320afc05705ca3934574874d09fa060c0af85b10b6631dc2268e7c96d7159c2f2851895d3015c172856712ab29bc28c42e584460b9409f44fd82be015c11185670ffa1fdc2d885b312aa04fc27e8ae909a236943e78c7695d3159c02b89551be2039a4aac50305cb18543b9944282bf057c2da80570ace1ff43fb85b305ca140c9978a95003e0cc411c42e585d20b944aa49f38c5e19aa0afc15f05ca159c1738502889b0fdc1f78d4c82bf0acc06c84490ace16c42da81ff0b661134574815f027206ec0ef89f316d62dd43928b7b0a564cbc08b8dc482bf0acc06c844902be4dfc6ca415f8ace1134159805705d2057c28c85ed0bca332c2da85b728a60cf4197941f046a50a420c4ccb81b21124329818326fe39741fb8d44994f0fd41fc8d5495d303642248ae905d20b6c7238df50c223a8c4c188d92eae38ba574c5b50b6e015ca29822301b2159c0ff85b303be27cc09f872b0e4a510c99784150902044c012957c93e7159c2da85b325160bd24aac5671c02349a434c5bd2d5914ee2da85b30b6e007400f81b5ae06111a0a1c7cf0ca5015e02b81431cb9015e0a181b51d66015c073853d1d161dcc43482030b6216d42d9818728d213d472c8e4b0a0e332c666856d1699050e0da8e8b00ae039c3b986151d66036422482030c260ebc46888dd0a76050c434818709ea34ec02a95c11b8e19b42838619079521a606c85670b6a16cc2db818331ae3a2499741439d16159c4348143030613ea434c53b01b2112430981b5075e234446e8e8b1b92) (ReplayFast.packedGroup 6 0x15c3294691882a18b43344653aa2e36fa307c5e50cd1177e02b95168b7b14fc0a1834100ae080c2d885b5030e056c63a8c790b7714ac603453f87ca10341fb840901ce14f473944fd806e08fc6b242958c1e13f212bc6091cd108161d083a31c9507de6fc96c31b7d06ce7368d6301b237f20afc3e502be039c29e8d470806392a06cc03701b2568a0afc3e5036503669da83a480fb11bcc1b405780fa0e5402b407d800e03940af807d01b20b3c0fb40d982be01f409f80e7048238ec71784011b5501f6102829501b216dc12b96bd00fa01041678e391c6238bc1f48eb50c26594a14ac05704ae0364660844d1c1503660af800701ca13dc2db82572d7a015c03e80d91b46365c6cf8d891b2a0fa40228613076a234446e8eb5089a361212bc15f000e039410184f7030d08160af800701ca13dc71d82cf1b4507fe2018daa82bf0a54723853f1db60364707820500ae16dc736804502be07fc6b196bd1d0e0fa4ad188d111ba3ad42268dd483ff0a54723853f059e36cc06c8e0f00ae0acc3fe81ff047e095c6ea453f859e3b6c6d9805701ce060c7368d630a77100c1258daa852b0b4471d82d105aa364402b81830529113603096c2852b0b4471782d105aa364414a8d41080657e446d884701b237d402b82b30ffa07fc1d282571b750e9601b8053047e01fa14ac2d51b22015c07385bd030638ec7178d410eaa57e4a9b85de84af0c14a0a89852ac9081603e8ecb05a238e203ec00701ca134427884f31b49015e02b82431c5601f41688e1080fb015c7148057048638ac16a8d8d000e0394159880101b237cc1018205063255941a181d71c2a16cc2da8d711c3a36e414a8dd90c2201f436d85b7269e35ac0258fe303163864b5e83a50c4a385a102c05704463a6403e82951bb2090c71582d51b1a03646f981290c22084c1598205040607fc22683431c3e38a40c586771c2a018412b804507d24d2c1da444d8c5e11343fb88011c4a1794142877b2875113610194c303150a5602b82431c560b546c680d91be60acc101880106a2559471283190be6263203ec44d00ae090c71580e70c0616f42d985b501b237cc6b88e1d0db60e9c00380e50b620b546c6807d03ae35ac70a85a5089211d47149757052a3862226c057048638ac07386030b7a16cc2da80d91be635c470e86db074e001c07285b70f4a38a416a807d1ad616745b293ad0e0e38646f7897c875f009413342959bde234206cc2bb01b107de27b8cfa81b30b0406c40e987ea255206cc28d00ae03646ce800701ca13dc02b8395058638aa06cc44d01b2364202bc31d0406062406c80e9064a0c743fb85b510021dec62481f701d2001c072805709e60b2c11e8ecb0a0e37f2074c29501d20b2c6fe80571cda0fa46d54295863a090e10180d9031103a618e82b3000e0394101880104460c6407481f709e20b2415a8cfb1b46367c6c486ef055a007c6ca84d30c2601146cb83e92ca63ad20fbc2c9059636ca074c0d900ae036407482cb02bf39b46d583e507d214f474340e9863a200410182230632036415a800701ca13cc15980e70eba0b2c7658e0f02520ab40c585ed1cda4f2c20082431d0e07dca0240d9800e13dc072405785963b6a003c05701d2001c0738e8b027e090406c932b1be604e42d985b51ae239d206cc0e900ae200410180071d1604fc111831901ce181c2de80d9089233ec03e84f525d635ac70a8e1d1be60e84bab86e10dca23446968e1881d3015c4008203000e3a2c09f82230632039c12085bd01b211240748cfb075e4bac348875d02b6301c15a8df9008a0a52074c0571002080c0038e8b027e088c18c80e70482181c6d682c92bee221c08b8867267e4e0c07486ef02bd13f6162945a875f001c02b87f710021dfa0afd375022e4e0c17082ac81d34dd4002811b1b35001e02b80d90892080c2da88010b6e057c1f285bb000e0ebc07494532d7a134c18c804f09fa14ec27a88030a7e0114b4b88d1114658846a88d3d0ca63a82419c2fb053d14fe29f8d45047a00dc03f4803907e211c45188db2d2e14fc6fc8e590ca70bec15a829e8a7703a4269856709f214ec74944fd8ace16d42d9883281d30ebc00385bb01b2057c1f280570892159c10185b5100216cc72580e9009e13f46b884f925d60c64022969700c2236c6a388472c4113f600380d902be392c2dd83e500ae11241018801062e200a074c0070b7603a427e82b51bf513f6074800701b2057c725883b075e16ec1f284fd00ae11242b382030b6a20042d982131ae213e497588550dde0c641a19697058e18bc4688e310a9e4c141a886731bc2062c12bc62f009208dc017826b011e095a074c00701b2057c725883b075e16ec1f284fd00ae11242b382030b6a20042d986531bf6084c6b884f925d62154377831906865a5cb2e862f11a2091c2a79305046e351cb1f867304d601246f080e904ad194e00380d902be392c2dd83e500ae11241018801051a0c5c329483b875e001c2dd80d902be0f9402b84490406200400f812909a60c5c72588039bf60ad4329d65d047a091c6e0947f1a8d0ebe00385bb01b2057c1f284490ace16d42d9932f09f6045c00f96ed09a6392c6cb8dfb056e0eba269c5b50b6e1462003c0570406001c0c443af80865a3c46740079d26001c73285f31c6e255a003c5bb01b2))) (q (ReplayFast.packedGroup 6 0x1482636c6750871319e1018c0698cb06fc02b41c98cea0722624c0a9014a16ca4c2c7331309308e16a907296f741dc16a923a955714f41564a75a82e2d9c315866c8043007c010801d0cb229d2257caab16f612bc7134b7b955632342628c8a96e31b44be6498d8d06111a1b1c98d158509a61b1826896d71e540d74b658b4e19b25acc87b016d22de45b813c969f4dc43678d708407080c297852d19212c1e1a08aa6960b384c16a82c12349240648082c9056a412a574cae9205a08f48314ae985820b248b14add9f5608f47e44aab98f631cc2598c78954f20843bd4a95af3a30ac611852b184d2a4e2bc856b169d288e0d481a5005d287e3bd87390559147628e953091e3012c0be85df11e20344509c1cb08f926ae054844493274a34bc2498d98062fd42848bf8930b0894191932492ff05bc073497d804a06ac99c856492cf05240ab80f48c4f189cc4c495788525e5a151c37f05452556a16847a8afb138c2be491f89c6161cadd491386a24dc2478c9dd0bbe012c4e580d091d705c40c448e58c265d5a471c0f5050123861398cb090670ae441948cf80d201940734869826a1be4b49442b8072118c21548658c263ae207fc4a901fd114e2298ebe8fa71e5c1c187d290c703e49db4849814e039a41dc73f2ec920de07186a32a1d20a60d0838103b520166148c1f0d1e30b2401c2d52a2d2006306821a800f001c6974067800e019a318c0070c611c8e003872283c3001c0f047fd800e57aa3fbc0071b411dde0038dca8e1f001c7104707800e549200dc007003519c600388628ca7001c50f4623800e634a310c0072bd917fe00398aa8beb001c51145df800e59ba2edc00731a9170600398cc8b7b001c96945b7800e52222dac00731c116ce003933a8b63001cafa45a7800e591229fc00727d114f600394fe89ab001c4d5412f800e04ba269c007109111f600393f687bb001c9b143bf800e264a1d8c00728390a1e0039336840f001c9e34205800e19c20fbc007264d050e0039388827f001c98e4127800e049a09ec0071009039e003820681cb064c3c48082816f001cc6a970e80af289c3bd403b96e22d62003c03b040a001c231805726fd001e01d813d00ae001c07283bf0286184c02283b109e607dc0738deb050e353cad1813f0492235c4a781831c3a38ac5b280b683ef081401d813d0b6e5af40fb83e707f639e21d8c03b0c260ec4102813d0b6e33ec6cc96bd0896365cbab83e7090a234446e93090c823e1c6c28dbd1b0d0efe6c0803b040a015c230937e876300ec02b83b107ba4dfa1d8c03b040a0ec4230844b1d390ec602b803b00860efc1d888db11123732233c6c326c90f7601d820508c611840a18d80878318141da43bf8076081409e85b50b6e0f941f383fb2da239e212bc6ef2d3d0816754820504ae039c2ed803b08020a1e01d80570482353a12bc13d0b6e5af47394243844a0512102c03b07d207de2ef803b807639720d9c1d92d6900ee01d85b70b6a04f41f296d107b902ee2f685e50cd500ee05d803b1cda015c2d885b503661d6470a81f70662080e63c852b18e907de01d8e6d03661d6470a813d0eaa039c05d818309fe16cc2da874d14de13bc00b801f011a16c45dd866f28fe36fc14381f71936089463341f78a5631941128c98836700ec02b82030fee20040d9877b2f5606220d9c0570676065e1a08c06817700ec7368d73027a015c05d8085032e392c26980e70c061d5438685ff0a6d065e0d980bb007639b46b9805703ee14dc48f897f032d07de01d8e6d027a015c3ac8e15030613fc6ca8e5509a212142338e4f0232050c73496231add06ce05d8057040616c42db81b31915050619e877a817700ec09e87f7100216dc0a0877b0eee17d4b5e82051c9639542e080ba832f095c38640bb827a015c2d885b7067e022c05d8eab2fc22b720a0c13d00ae080c2db81412d7a08147258e550b82022c05d81970a56301c0d9c15b1425065e01d8e6d00ae16d42db8d0d19121d6419d8e14817700ec7368d731a66015c00385b50b4e16cc25984a7096a121472796fb0286377c7348d6f0c1219dc34a895f12ce259498288dd10f2213c4a795fd0c460f041df80bb0e1e064c3108b068283039c01d8e6d0c061d546b980570e1a25fc41788690d7a04f42d885b701162c1472a403b8486001c07284f11cb204f402b81831b2a046c020937510ca221423e813d1cba060c6ca8057000e03942788e5902364dd442f890b008200ec6b781431c9e0e9c2da85b72d7a392c283875109b637e416e8c8903ee065a01dc00701ca13c472c84f71b2a046c01d81b3074e015c10181890282217c432890b110a20a40fb847d81ce04fc12088ea83ef013c72e800701ca13c472c813d0b6e5af4725875100b207da0d9c09301223a5a0afc641090a13544704143800e03942d985b7191d04f60a1815f03663974754813d1aaa015c309841507723b0c11f88372cba040423e8d76862b2204172c82f2cc106ce6aa81b3110e397402b8315047e37241728ed71db64f5c478447d8b6616dc224844b152506ce6aa813d006e2364ad18e5c827b0f940d9813d01cd06ce1f2853d08fa39e20afc1b31a8a177c1f4815e8367194c2de853f000e0394101818709ee528c0d946e590221b860ca8e3c8ca714fc2de80570b6a184427e85b71a6a) (q (ReplayFast.packedGroup 6 0x112469f46798cf249e480c8463256d373e72284611b9d39168ef844b23d532a62308e44976b32a45da4ea9ad9a35c2683c9dd1a0d1c8e05187229d4f028c05385b286630cc4a0b458581561612752c4ff0a06162c2774ea19bfa575a708ce1108f5398e23d84471c6f161c2404d4b802a398a654cca908be11948e44cbf8bd6007411b4a1daf762872654d1eb237e11ac8f34bcf8bb6148a5dad1ff238a11848f349e39bbe4e8c4f189b48b1b470c8e88fcd23f247942c691da945f196440e8a2f1a950fbe1f78bb5056a465a5dac2b5231e0f9c8c043ef87de0ad48be83e923150fbe1fd83ef056a45ea5d5ce37237e27ae1f491ce93d32e745e78bab176a016c5e649e582920622311c1710c45278e4f889e513c627a42fc89ea992f31c465e8ca9197e016c64b4e9dac1e41dc16091709d33202438287609937326c66f4dff8e4e1bd26f9c5f30d0a380409e45e98bd2148a683c6f51be532be44f8dfe96bb2d74683886d195d3a5e74b8ef908aa3c0274bc46f08ae3dd2749c4fb025e4cba0f5c1eb0a05008e40680230b893a464f381712d7a062a530ca6102793a2e874823f1ea93a26025965a9d0f1abcc2f444181521102742c8cf046d3a0ebe28c029cff0d5416c86209cfb08945fa4e798f2e37fa73bc795027939d6c2e824b200139cec4887d09a93352436a4e6d848e08f478c4e69a4523f5c237920a9ccb399412482471eb139968da824b1e85387e70f8249047a43ba72ecf09047e409a6e3c7f91b8d055e0ab8149005d206623084691fa906960d288189cb31b5435486ab037d39569d18a949c9f25fcafd943e9c9b207438e86d49c9714ac5c54e47926e11ec5c34e458c1661ec34a4e43a77e3d1271ec1752f2200bc21b854e9c7747dc1258f489c73581c1104e3787f60fbc8dd4e35848e08f47904e319d4a38c2719c3b1046916ee60185bb17fd38c6a6686f49c5f03ac07689ac828717ac2f9874b028536563188db699b322ac0df48b7903a1b443b688b695271aac6ca48fb91f62a4c5ab856d19b138ae5e18bbd0af22c7270fd0d1048246d2289c5750a253836b0c8dde963f0d8409882b086cf0dac0d28aab06cd26ae0a789aa9327112c8014543a7462eea289c57b163d0fc64c985430a2649341f892768a8761cc1f7854298c72edc7068c62996f32dc70f8cbc8c47188cc6c854e9bd70fec9aa417582ea37aa714d0d30482471a713c6af30d138861b6838c9c3f14ac65c4e1d944e22da035c06b02e20f8a70dc7f32d6d3866093812f09fd385e1b381ae9c2b011430f824119f5384e170932c93a327447d24e11888e15542404ddf9bbe2852707c3d5005d23b633e8097090a23b43204e0d844a325a705c5f1005e049c0c44e05807256fc03d4dbf8a9e361429e97c097431a1409e4b9f848e3df25ccc35d1b7d2e5e5d08b99172e2e8c2fc8b9e852b4914908907b052a45da701c1710e9507ae0f584fe9c0318ac3a54dff902e1f426fec2c90596428a6fdc5df1a7137e66c2944c9beb08040c4431b9b0a0c6a2ded38d27de16f26f9c6890a9d37c62d3866a9bdf029c1334deb89ce1482274c4e90b49379e3cf879b153537862d3939e9bbf012c0c64d2b9022202469545ff8c2a1f0c2ff4d9186da1e6c6c84dd98c2a170439645bd8c5e16f25bcc5c10bb613fa5accb5902792dbe5bc85790ad62dba6eac7ff0fea1dea6e5c62d31b1372609e8d9b8286366a6e3c689085129de53b8dc71ed20fec7be4dc7880610249344d519aa219c26e2d1bf0eae49aa6e0d29525950d6634283589b7f039c6ddc12d15551e863d097309b730c5c2da4d439042350a06bc5df01ad365635481bf2f9d0d661ac8262995710cc4474c9b9956326c6ca8c789077208441d4db780ce0f826d9c1712b96177c4d64da7919e08ca6d2c7f906aa0c6a3e5c7c50f95368ebc385eb0b79368630392f8862f1fe41aa831699b7336c8344d9f902a16d26cec3b104711d069a887409b371e6c2a74a6194c21d142a7410583de04126ccc3212d91365e73f807e9b2b016c66e4a718e2629c26c8c79f0a9d3636ad08da69b131534b7c47cb8f9604f223fc59d08fd361e7e687551f9d36163a387430a9d360613589b504b20d5c2f880e69aef053c2b14d6ba75635aa35bc26b136a1adc3598d73837e5d9a6b7c683027935ae2608b0299b70b048b44771901e204466d476b8ed61dc409e4d6585863ef26b1c13d06da14f43a54d558a7a4bb26a8c35701cd1476035851c9a9b028c07d4d419a82351c9218759246d351e3ab875d24751b16362986d244e0fac90a4d45a02e3bf47f44d41a37246d43aa91b29a7f4c6449b4d3d813e265c1304d3b813a033a69ac0cb102e28643e846df8c6e1b7a699c8150fa134be0fe81de9a5b07440734a73813e1a1ca068a73088d349e35e96609a330b24afb4d0da3720b5482b471b8e360bda611cc232455081651382048e0f17c43834cfb8c0a5b1a66bc1810bbd33360c080e69997177c0694cc99456039a660c129005d329e08780e6810706543c3808299330174bae4c918c0e183480f4c8f8bfa1f3a3f0c5f1031112c625887e0991b02a40734c8b829e1582518d56115291ec63d987b1258912c62588c8b184112c651884b118791f863f08ad0991712d46134c89971e2e045c28b89171617e45be4c778c1a184485b4c738bd2) (ReplayFast.packedGroup 6 0x4e349d1818b02c62e3c00381551631001e5c98b8b0a560a24556828516fa03841c988111702198432d89dd0da21b4c4588b8d10f6358c29f8b831c02064c0039829266514767008d6e80d701ac53786d3271a4e8c142839d1c020d6429f406b8cc2196c14489dd0da21b4c0c6801902724fbc9c693a3050a0e746f990e706b232c4bc38e4106de153c1c0888f000e159423d8b8f17262c645c68ab70dc900662de93ef271a208400c93ff0b623c5a00cc18d02aa01ac0c5816d271a633c2de82010a3a0a244e9801902292f5e3168db6803300646ef80c32c325dccc25451d80d616f40c6938d031605b4c67820127464fbc654828b13a60a04100890902b605646c0838d16be14745eb4ca98da219646db984b094212c25ebd84b2b1e2b9a4e9cdd50c2a5f322dec5bd00d6395471d45bd80d619bc14285bd1caa2f5a035d38d031605b40358e3b319e2f5a035c18b02da01ac41089d30e3a4ffc6ce8f1693a7062c0b6938d319e01ac332801901de274cc19828a93a706340c588210caf1974331865681df198c0c5816d271a633c32e866510424e8c0c68ddf0cae0a2c07785f318c903be05080ef2f8d195e0b6820118ca26b435980b984ba0a02035c18b02da4e34035936b1e2d01ae0c693a302b64e342dd90e9031605b4c6789dd135a01ac793808f0402390c32b89d308de266401f88db10a202e407e8fcb0515195e0c693a3271a062c0b689dd135a633c10080a11f960a2c32b8dcf1c8901ae0c586bd050a196c368984b1e4e023c10083e5082a390c654806b0c1619dc44796191962274c2158f2aa1d30c9418f8c149f97105431683e31f96127c0558280a1cf37cc13150e18d721f6407c97f4a1bf10c423d50ddb0ae470a84bcc55212e2b5286cc4a101ee52fa654cf27309632a47214e358b4e153a5ebce3517ad40de0e980d4997f1ae465f4f81afee40dc7c083fd1ec940de20583ff24ed38ee71d8249206d32fe07c8280854709cc3a582a304c632fc130489b924a1a223a5c273113518c609e86310e95434600e81af119d4336b1f82732dbd16462c88534954f289c55350c9ab1e0a2a862c03900f542ee30a8668a15b2a6c854c6810d0a07da852cd050561427658884148e23028423b470b847e43422eac7110baa1c2a84bc4b51881361e6c38fd29e8f47a41258f46a12b0a14588508b85a246c2842c59d0a05420e04f907f84ee5f9a826c2c323d9410e3fe8225051e42fa077c6b101dd40f646794bea07722cc4a093db0ace62e2586c573161940de1238f808a431314b6e451fa66a4bc428f85210c6e5cea816c13106d5408e412839ca03b46cc16891fa9fcf34141574d119a220b3c7f350198d62126a80bc4ff0a9a140a809c4632421400e8019084a0230b048b6500385824602492ca391249154e240847b0aa62632800c28705013ffe20383fb24f93f867f083e09ffb61dc1fd92e09ff342b416091a2934745bc16090728fcb0b44c0f42ff93460bfc3f24feb898660823f2c7e524fe11a47f54ff7a57609048844ff38df6118463e49b39c3228e240ac815136604f27f4c5eb283e26fa7f3d02b0482427a7f1c2d10576461a4c9c463132504868c0926d24b204848a04ed59daa08827f0d3e30c613f561408fcb8d725ffa7e2d6a7093d151e0ca85469f770f3c7dcc4310a9d12b662984ad187d1546281855109fd3ed611e98369f4b1c942814fa3859e37327cdc1cf01cd2f062f094609767129c61f4aff8ff22bfa5d4cba917662f027cbc1a30b1607727cacb85185619246144f83a0ce0b048b34f758c0e53f410e4f6f9ade10fa492c4ff0a0624942a697029edb5fec682c131025a039a65ecc07197a2e6c3248c7a997b1934c534bcd997a34145e58647179915462a884ee9ebf35bc2224f458cfe1a0c103861a8ef320543bc4f21849260da73bc81b1ced35be33f8d6e9e2b161cabb4ecf9d9e4eac57c84b519d532e62528cb89cbf3a8472f4f018c0e5a92771d2671dc64a7a373c89d0dcd3bf6b6896150d6a03ba6cec5b51b393be6094982e89d313a427f476b8d0a1a043b54ed5808a3b52779cfa11a1e4332778d225201206dc84e4ee388ae402a76fcb1108253b6e1ae9659056125562f585e30be625523a3c74729853b662f585e30cd53b5ebcc8a389dab00f40208f949d9f2bdc67484b719fd230661b88c118693b2e84d9007036e488a6c4d377161532e6b198cb897a711ec6c484808c1f17b43074b23b0ae4832590cb2316ee19345904929b0ae498a249d73f17a65cfc49484929d8f1ac42504cbd976e32f43248cba9d873b0c16782bb20a13b0e8ba82c120f121b661d8c3517f62cc44368c1a9d832ca4604837517ed3ade168985696df16e45b745bda98e16f2215c3ff0855119e300846694f715b453d4cd5857e33524edc4b313b5272619f89c89b4711bc75b45278196149a13ec27d1b453afe26495009d7b18340f84cfd8aee33f242dc4cb10b52a260658a888caf03ac32b4d7d807e35f251ac5f31469161634385849a57203c695457d8f3a15f226ec6ef09b91f4e40d87d292a711d44a94eb9896e525a58fc6f7163d1fb620887ec9d6f19dc76a48c5894e2312759c80f290d103e262840e91630e444584b618aee2d82757c37529dd3ab616782d120d53aaeae380fa9c97392c5c94e45987230d42958c309a7f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43aa5a5cc6f195a2d2c5ab4cad86ee0dc465650eb85a23fae7c5823f22313c0e671837716a92efe1688bbd849609047944b03aa2e483a580c2411e052ace5598bbf09962ef255ec4c7098a2af2254cfeb160212a45814a9181e62a42874d0e5047e3d42717d61b25ba32ea08ad833022a38bc0c34ea99d524dc2591cd050ca518ee3fa863a82432c8cc2b812094c33ddc96a452394c2148a7b3cad9099631e2722ce453001102620483fb080e3d9a861c2cf05a2422279bcf37047e430a873cf1b04823d9a868d0f7047e3d8a826c23f1e5d4116308960d0441114692e84511fd940761d083a724c13fc68b682c324250d8607383611fcd3f2e0db901a9eef0aec1688f41049646aa7b5c24b1ea93d963f98a609e5719243644f278c924e5a786cf6b047e43fa77fcff11ec9390e97682ad02d6061a4e6ce4313993abe11a8da7163e0ec2742c13330cd39ce05a81069cb3396435dc2ab0d761ff272cc36b06ce07f435d81e89c2f149454e87f91c2d392e27f93511449391616898029c870b4415d91a69c7738ec16882bb234938ee91d82c322e129863fc87ff14c13836ac792f1197d308e65f92f10fb11f963f28c229c1351fc978841299e305540c2470f83a2233c0e8870e956f2adc34a4abf846a0ec43cb8abe96d717842f585ed1c4a37e255fc2350466369c1d8801d003e2daa0e6c1cd284d2ac61bf8908875f1a141af83af0ca5159643d8564955f205c739452d957e2ac41908aae859b34042968cf08573382416682b92089382683e82b722f137ce2fe87d09b0b3614a0b4dcfae3a1a5a424c0a3109112e625c84bd15a1155e2ab90e9180e0c8c5fa4dcb819a03142f84d998bbe551a6a3c1290c4135166a28d471dfe100477b4d47880610347f64d1d87ce3c32654c9dd1cb129c64ee86a90d5629c25f6c88f203203dc1f044d586be13525e7cb39154212d4599417982f22f3a458c67711612ede2378bb6950f2a1c5c74be183aa267a5e7c0f730252e865d08eb097732e145c784c715592ede01f9670974719dcb384b61814a111255bd35d07652a1e25a8b8893eb4d2c6bd49f18156398a4f7cc35185e12d456549e38a92546c5f649d38e321c9c2a749c1814a03ea4accdcb0a9e10a45e748b18c1a599c11047a9a2b20b0c8e546e585de592417b44e589ca13fa32bd607043917ee6e791c930f246fa2f7c01f21a116f68ee875523c116c63258c588a872e445ca868f170d146619685ef043d135634287a288370ec47424007a792001a0f4cd050559058e826915e80d72ebc5f083211745001ea7380068033382480e400780d6063400380190efa5e849758a5327fe4fbc484882105d61dfc39d81e906da058a0f4c9090e3e0bac1c68211037e097c4d6406b80d60a2c00380190efa1c7c00380190e3a51ac9f7938d27fe20842d88281031a13544844019883601ac0038019031a04e49c693a3171e2e4c5c88b1917022e2c10581e9155a0a0c5be86a51d3610745c241e98a5662d4265893d127622bc9d281e9172a51c41c18b7f17060c84bf241e98e66082c2bc81e917060dfc6cc8b7e89ab056c0ac8d810719106e20d806b000e00649f7839d28321fc41b584d50a862e4c58c8b85172a2e0cbcd8375246d135620d93ef073a1fc41b587f528321354065806b0032063409c8e0d27822ab45c78b9116322e545c1820d099615e40f493a729e9135620d806b0032063409c93ef271a0e74a0c88070fe20dac5c78b9317222e2458c8b81172a2e0c2d486a304161ccc2bc977b03d1106e0c5816d073a1fd420d946b031a032c9fc89ac8837093c0358019031a04e49f7938d27460e74a0c88070fe22e3c5c98b9117124d0458c8b8117162e542d486a304160e44399852b0af23abca7a948b2dba2e0c49e893906d222bc4a3828d25d61ea46a3955482c71c7c1c6406b80d6001c077c825273101ae0c5816d104a4e8c9c68289000e00646a4841b09a9001e0b1806b28d614642de811500d6058c28c85bd031605c4003946b031a4fbc32b80ef13a62f5c25040ef800e17ecc1e80ee8bf7006403581630a3216f40618ddf138227c40c5817102d6001c0c6946b01960dbc2fd81390dca11d421789ef09de13e437e871f12b227d2372c477111e13dc6ea45bda8d60a2c35c818b1a420a0228cc5bd28d604542de818b031a146432bc1d301962a1a28cc5bd14a6062c0b88519000e5e84035863d0032195c4f180c310e22ee45de8bbf163a2edc3518b608caf16f4529818b02e21b922dec16300d6001ca3589dd05164e340c5816d319e26fc1408dd50c5206fa0b1c1630b79078610881e08b7b4e8c00c93ef0b7a2f5c4388b848b7b01ac0c58007051609cc41082110cae0632035d38d003251ac003866527de4e8c03544d5971e2e045c58aad170a0eec5c4406b8da20a14035416394a60634a3584d50229001e003818d0c7a00649c693a302c618a42de8d1d02b6155e5c98b8106422dfa0b1c007271a062c0b698cf02c651ac140828b274619bc2ab81151bbe5864372c519082916f67258b8e89fb0e641ac813c82c706340c5816d28d613549c698cf000e4e8c33783e50c7a006408a8b8f17262ab45c08b8b172214ac265875f220e47947bb92b70c120c8427e40078da251ac00c93ef271a4e8c142800700d72f5c2508c88800f01ac00c818d27de) (ReplayFast.packedGroup 6 0x3a142288bfb032e12bc655869d18062fe460285211651065e0cb92b483cf2c9c58c8b2f16722cf40f38b2a822b0e5408a4b9797d630dc5988c39181e306c61986a510261ccc1b895a48aab0dc496a44418aaa110208ac0cb02292de62d28d02946b1fcc3fc96f72a0d158e0c3816f146a390a0dac5631d2504ce09981b496eb08d455f8bc08ab307f468284dc83eb2fe45fe8bff17ea07d45f341b5815215640da4b5b8be226b40c44acf897e333a1f1c3e323f92736b6896f30e8a4fea1fac3f513992a261ca852687ef0e5454443f587ea2c141fb8ace939b3e144e682c31e7a0fe48c744b585120cd4141839b09692c966808eb319d1065e6018bf90a5e065a58fc2070cdd099eadd940d04ce1e742ae4b05aeb63e2a567d299058646421fac3f5081a3ce41618f72939b0b0c8d044b5896a2c7c72c49c1972e2e6a436ce2f1c851b065c9979b1709148e2278f8681ff497c07f8bb318a512d60738d051cfd111e5828cbd259a42aca2b91a087c708f488a41e5997a319c8fb41a9a5763fdc80481e5229106960d481a487b3101c7ca4121927a24fc4c5896b316e1d82033cb950af22e3a01dceab072a0f6419d976900763be441283350da22aaa01dc3d92ed2198432d86c10676277441293c90da205540bf8183066a366420a806709f2120417f8121007627345fd412189c621ec592406787b2060c20a833b0d825da4142815502fe366419a814b02b21b449e488250cc2196c1f289dd09e6019c2d2847b229e048429183d5086e26b2090c3e3003a111c4c685f316b5019e27983b902aa05fc6cc86d10c7a0c744ee8587125e21ec338853f00ce371c0908ace80cf27742aa813f00ce33444e0412182aa43ac49b8121187230d425a886c8deb298457b44e5a2822c621ecc9dd09ca205c1ec46c18cca5ae230bd4c7213913b63608ff32c39139627f850313ba0a1441293c9072a185c1a0833516ea364c27284e3286205c4ae586f5010a022436a802f08221c8c2ef95610a4e371c27685a496eb27745ba865b0da22de4700854f0a7e2d646b7879d299202dc2088e7a8c2f198430b4eab902e27741ecc3d91d072864c484e3d9d062d126c0c2751b0102de05b976d09dd331e9a98309125d2ede33b8bb696eb107420980631a912db640685c6903320645b644eda02e13fc4ee8415010a022471e8b75192a10c4276854e96eb3aac05b4b6da0263f722f4cf691ec2117477b44e7804a139c2f44741aac61d0226fce3b25da137a5b5cfe31fe12d6e09e8e0108392d1e80782d51f3104de4ee802f026e033a5a2cbfd17f62f9c600978317ed13868be90f724ce13848404acf958a2b445678cc715a92c962ed863095ef2e0c5ca8b8100b62e4a1e8c013003e0f42228c4511dc5041608288a695e7530c5b595e08c772bdc2958af285cf0b9c3b99462879f196c1e742bd83760af45a28b468ae31fcc31d45138a263d1c592403b8ae200ec5ad8b750ade2db2074d23522e648bc90b923d01d243b27a3c57717c53a9e75389ac9b533c241259078932735ec2318da892cf08044b38188896b12d42958ce488a3264c2284edb9e8e091c1248f7a9c3b289c3bf865d18c904de515813699fb197c70e4a339eca5c1a252c4a514650496b1281248ae333f42b842d389760b4a73fc0a71db5362e3f88e7e88cf11a423340b981e202e2340c3831b1509f60fe827c84ff1a0413f4cc184263302115c2c50455456e10494ce9b8f1ffc6e34e1d903a38722ffc7c90bfd020e2b980829cff1fec73f4d8d863a36328a9c69f0d4221e28a8c6b9229f0f4465541219c7604821e8c3d1192937b66f68103aec6040c56851459df6092c805514186ee2e5288cc3711705444e6048b290af2300a816d07f02793bc6156902d055520ae4158ef09f8b615c8df4ead816a2e1a1d7c3af027934367e28cbe9183230468684c1097e2b4a098c2ad055604c4a07427f84fe5e1a686cad10986314a476d127237a23b48dd4c8399063ab4686508b811241f6042802e9b5300fc6d44e5ba0fa0b2c72d4f67b0363d9cc0e49198aee246283ed08b1cb53d9e3ac875d25851a46348841c9b8b545c8d74c8385920b1c165907c98f7371493342b9980e0ae4bf945bd8b7a476a5bdcd050551137e26f8b7a8ae35fb42b84b45990615a42bb8b448d6b223c24e86b507c12b7e56f8f6718f543fe012813709d6111287cc1fd1356127207bc49f162203da87aca911b6b1ac444741ddabf60772575d61b15d520ae6da882aa1d733444474f85a52e3e1276bcef91dad413eb4985ed2d353e06099802e992b2a442504ae1a0da0b549094adf95be2b842638c9495bf13242628ade8acb053c2b24cab805e2a446554ecfac1a086a092c9dd2ce60492692c7332fd517be2f782369a0713e46b584ee885310a4ab045719a0615c46924e2f85521bdc1b54c938a56324a6dac1bb037a3e626b5d80f0a0533fe6798cfe998f1ccc29581690a2e36d405f49a393460b3c15d904a8d971f8c3654cb989f24dc471d43cf879e105a575ce2f25b20b4e26184bf15d50afe15f82d3058a45c215fd04f057e41da384c7550e1128ce5198cb9097e331a656c24b306d03de24e849b01ee614a254cecf1ad612a2637c1fd03b510267c0840918de10042068f6298df102493384031ef52efe183830906c2207c0734b57977e)) (q (ReplayFast.packedGroup 6 0x1a14132456390263162290c7e92e6913b659784c51675138618281e881870c1c06180e689ab2fe46168c0d00b6306225ac53d09aa04f2259c61f046112be19a823482d705ac4f244a586261d1ca2642698c1a52acc2040eb9d2e17a2054c0a901d6207a053c0a7103e1a141344489812610b2223cb21163a2d543248b5288774d7c4cc43f79c8234f42f981e887db31f48d682c1216d0f66bb082f6857b184c9de4295ad224cc20dacc1706463172036c20f00da00ba088cb7f22322c62075c55b0889030e053835d2d763f9a045cbfd180612cc60240878dde04c2040c0eb02262774061829502aa3e5c55c859f0b4206240b7816b01d652bc0888081010e149c475808b051220a41c3828307322decaf08fe1036a19bc05d8ed91d4a1e8c2d381be836b61541f88805057a13c40da871d192a129448084e12142519495841b5836a325c64d8901159e3fe215ec77d036a13b464b429581d6021c04080c302aa044c54440eb81860554a3483f70319030e07581130185097e7b5922683cb3b0c58140c3a71a030a0d4c335287e505c3f986f31c9e0e72061c0eb0226030a0c2c2cf2a2d04fe1ae8b7a821f0fb484640d7859e57da061c0070352032c075828901fa043c0f283e5083a1054978862d273e030c0ad817f02b204fc2ef80d7135a1124a95804f13da0f541a084b5030a097c5bf95170b763bfa12fcb6b1c0a090e15d82d11e81061615e85bb16d6061470282c31eb906165b58e051e69030e075810f03ca107414484150c5a4e7c70c92f107ca06a406595cb030e4fd40f580c306760d049e482830736158c72589970fa23b0414a93c32e322e940c2948483cb03ac08781a901960a24121815b02fe05640a580d70bbe04fca9589ad06825ce4141839b0812097c0f2979325da10ec0bc8b8503f2547a0f2c289036a2e140f28b751d5e3dda0dacc07197a31a463a8b9b18be319c0da425f85125ce42048341048606a4065817f01d6177c4d6804f02b2035ca958449021e04fc0a580fd04be0af454a979325da0f6421dd2f10e96385a1ecd2d502f260d215ecf571c0a483212fd20b1c0a3d52121d5cb030e05b4064828906824f24b9c8283046607965c28a951ce9032620495f110e1030e06180c90be106d63b88984835303ac08981a5872a001a0c2cc93180d04567bf82c31e7503b686280392cad03ae08a81b50196069410080eb01da26b40888184834b1b040da80cb022a06a40b7897f031206940ad80cb073a0a0c3f98af3282d06a63608115036a032c144890927c20e7414187f303ca05c497f93fb2af606240d284f302b606a20f2c11514a61b0404381b50196382c01282832bc20e743f882890116242433781e502b61c6c176970d0e56062415881fb2d120dac12f8efd0ae2153a0f2c11514a61b0404381b50196382c01282832bc20e743f8941927c22424045828903ca090c0be85b31342069405484890351090e3378e4b1bd25fecb6982bc83cb19bc2ab81e4836b4f24360808707b204540da816f141625fc2d88188836b0a0c360808b010e02041ec81150512044407385b325fe05ac21d8243036a1ad465889dd088e02ec3f68ec7094218546ea41b581ce05ac97f8399046658d425284af04220d646588d3f036a159c2b2863d1db2169c13181bf15623a846428c711686321c63086a50a4115963be871d0e3e1c8427888ab0aca22fa257c16b13ba28442238ed9087e405c392871f2ff61e841c644478efa4ffc392871f2ff63882121c3d90d8204440738283010e11ec65889ab050611ec658841f0d82020404383d9022216cc97f80e702d6546421d82330116045414496350bee009c21b8447017628e439297fb071a0d0c25781f9170a30345f48243184112be3b38bab07de12bc4e08bf517fa090c5f347678ece4d0457484ae8ecf451c95b9263269e401a223c77d0e3a336221dc3d90d820444073816b25fe16cc1cc80810116021c144866f14121d9c35a89dd0be210ec74988bf0f9a1e943e28fef28e236546b883f1088e319c2768cb69413044407392ff0506022c043828908f632c43b389aba94e27742f847678cde58d41f884a3152a07e495a45f78be217dc73146c1822a001a2d8c14b14110f669e483d88947128c3604451847a43ea1ecc45107b1128e7ca979b0b61114608a819687b352e44ee81a5071a0e0c0fe81fb050652e41ec808b010e020408a82891342114433780bb1db22d7c38f95fb13561ffc7169437126e223c2b384a5168a058c1f78c1e88a304544f094b903f607f44d0838305060f640458081022a0a2422887cd0b2626b405489371872307c61b8c35098a3d9a228c2ff179a2fec5c38c391866306c60f8b31186e2fac61a83250ada1d9c7ff84a287b352e4a8c838d13ba06920cbc1fb2bc504be6ab95b8822b4f241ca80cb08a2045404582892e720d0419a833b010e06040c181110506268407395e1034a1564338812f057a32f45fc8ec11ffa065a15ece9d15ee34441ec8ec283530bfc24081a917f504be14487190e4e04bc2ce82bd197a35b45fd42bd9d3a06a46b683d9134506a65cb8c34825f032c14480fd09f604bc7428479133643d42528bcd0352427c8cc82bd244d11469e481150676022c1a08289066a060c1ca8e4b197a032c281856709fe5ce40438081030204440738e19034a) (q (ReplayFast.packedGroup 6 0x2c645958b29063e205c127834112120a141c18b27157e410c596419b869a1e940cd8b3d01022a841069759127e25ac4e38b191e5619245ea875f024251c434f86a10c12258c3808b28869b066c59e808115422cfc1a68b290e0a2c64324875e869b0acc59f819b167a0204550820d2eb224fc4b589c716323cac324875f17aa1a3437f915310be056c002909a83370204550820d2eb224e445e893f10ae0d34595893d115e093c484836f033651c41c18b29165a55a459b8e770e7a2cd4bf2831f1631066e0408aa1041a5d6449c88bd127e215c1a68b2b072224f448b8b3f09221cbc39e8b35137a534426883b909762cb43c4819a897702044e08b3111ee2a8425d8787166e240c20f842f1d722cca25dc8130b52093c4a386a50d462c9cac68b3289232cfc410834101022a841069759127222f449f8857069a2cac49e8917049e04f43c1819b26a62cdc62887b90dfa3b420cdc081167e2704598882112120e4449388130b522cb41c689c9166a1cdca68894707721a943518b2716661f6420f842f166e31440cd434d81022a84106824f02de0ce4a27828d11f22424410836f0b6a1e0c18b8b2d071a0d3416f81ef2a9d123e197800688b7093c4dd43cf9b3e227c41d436786ce2cec1448823154212f45984367897609b6a958b30849f093c1368b3c854f01dc58c424f854e0d9c12795ab16710d9e1b383aba7922ce21b3c2a7165e27140408aa1041a0d9c2b383cf16761ab435486af0d562ccc593845b167e20341d58d73166a5e4c50b445b8d561aa43fd871331710f3e3ff83412b720d9c34e80811542083459f8655166231441538b2f138a1c746ea863d0c522f540df85290afa2cd21b3c08115420a9c597869d06ce2cecb6c864b16310d9e1b38b3f06821b44538436781022a843568b3301c61abc593820d054e2cbc34e880d302e0eac1dc89e716690a9e4e282a7167609b45498b3c84db0d9c04082a71676173c5e78b39166609b455042a78fea0a9c98f8b38854f1af41e783671666020455084b704db038c10682a704da04221e7cb3d16761fd40408aa106ce2ccc25b931f01022a840718b391676204c34e83cf0ace124431e86cd13b625d405788ff091e107c22d84791661124604086b705150f3e58c8b3910260204550820d0d3a638cb6c94f10c7a1adc59343678d5a1ae43c08081154109b610680af01c60d9c408869d2ade02bc13683c382422cc21b3c8110ff61fd434e87ff138a14ac59a93fb2ac25e4c27183b9166e330c2b48c511662526c23f867f20090a9e071869d0ffe214c42b88f7127e124468d83b90a56558459a426d883e11ea127cb2f09da131c4d041e79542132c59d812396720a2455084c7165e2f3c3568289154208344d58b31024609b431e8665167a079c20896630936107c2178431049e2cda136cd2908260f344128d48849f1ab41448aa1041a271431e86650cb6198459e854f03ce02242088c9512ae12844318b352f0e14ac153987d165a1d9c49c41e79022105400383cd063a2cd429583c282471ab414489c50ace048cb0c95472afa53241e7841d25de21bc3308c510862153c40b85c1191d048e2b38123085e11e2091d51918a1048658c88110e9a26ac2dc8081154208341278b3b104a048459f8575142217141ce893d127224fc142831d066a0cec457898b2752215c59381e716562ca43f398c901c21ccc59a8b3302163a641e680712b7904861278b3b104a51c409085670ad22cdc091828504d9048e0908569166e093c59d80811542083440889ab2a820cd459a94190a56048c2e3426d964e2ca40408aa1041a2c6440889ab16562afc112826d166a14aca7c87e684db2cac594844901020354bc984e32b762cb4155828f1de5093e0408aa1041a2c644d5864913822cfca3881211652159c2b48325166e1d943ca8b3509c6550453e95bb0ac2157428f8b2b0ffe07f4a06930b05022c9a090c1211631048e49f885701022a8410689ab14110486a388b29064a20444d58081154208342e28939275224f4457881b138a1fa4a0c833516561424597812116760a1459380e10fce63241128b35166609b4aec81230d5a093c5968a1906cd048649f896b01022a8410688110c923acc090876516661bf459a8e9f2a891fa6a388b29064a20444d58081154208342e2893f12d624e445e881b06de0e0c5058b2d1676192475981210d9a1d9459986fd0fd22cd4c0a8a5f165e2cdcc3895691655282e4088a0a942320442ba8aa1141708344d585c5127e215c504c39513db0a1459380e113cb042c3dec071000d1eee1b787bd0f7627924e0c64513812796596870506fe2ca24e0caa10aea20344d5820d0b8a24fc4b5868f16323cac4848b3c8c8b1a3c2ba89ab01022a84106836f29821f8c32249ab897e130459d89a185122a823dcc787101a02044848aa106de08343dc94492b592616408880d18b922fe2b2813c91572f9c73e8b7e906343dc6bc90fc903f55d481647c58cee09523d1cdd52f651dc61ca8ec48ecf249ca65474b8c223b3a3a3c6110c26472a1d6c3ad20d51cae97b81068d8318543b9866c8d6b00dc41842c5858a5b9a342ccbb15ca12dc65a45f798522b242658c268bd3005c00f808c8b63017407d43d787ae1492186c30d0469115e22b90fc8ac720442b1457184ca098434292e28acb) (ReplayFast.packedGroup 6 0xfe61ba81f1235601a413d82070eea1db4107862f235a102c7e08273224a19dc135854f10f6176c1fc889512f2094c8ca808f10ba3d7a1bac3751e8246b48b58247006e183410e888707f3236401b919d230e0ffc9ec437587f23f0403080470ece46b404683e5230e0dd4c2b43f9a2d601a4139912504d6102c7a08061230e46b41fc966b1a1e023444a83e53141102e0f884af235507c60f88f41049601a4139912504d63bac43f93050816181c8d6867704a6002435a440b881646720f8c06904e6449413c826b235a123c09b81f11f8104de030820f008e044c0c1818119ae04dc7c080e6891f46b40348273224a09e4135916b07f207c47e08767091e0bbc39b82f28ecf45ac034827925be0b2482a873782265c842d9448fa2d618f48d2877d091d0fe602380491f82415416493d083e359ac982895f03e10c56303824b1dd60fe418a470f80aa1ad2034c20f00d23d04a6195e10bc217ac19a8df880d301a48d58b1123263bac57e888101fa1c3a397c39505e51c3e41780692356092c3038b1123260a2c1fc8d26891f1d7460341478102051c6e840698c5e531c11a848f00d21b3a380ca252a2d1b3e040828a8d6f0e5435b40698d9e3f04a5f806500d2007c00e80131622083c144869f2dde0f743878f9b29da289481e91a70fae068c6f146cfa98e3d04257d1ad0c1a1b3ca5f8b11095e013c8c9916b048e467408083f310811b3e8d6826b04e64494425919c895f18bc25746b7944a615a34fc6d119290236040808c8caf182c23083ff156d0dd6224845526da02848ca41f188ce467205ec091112621349ad95fd017a0dd40f84645808e5c842db462982fe36622fac8cf319d010e021803f1f3d171e57591e889db32142768c868ac35e5c273c4e71c1d15763f98e9e89db357c56d44eb8f8e1f042e08e34897b430c57044bb80a608fc35a447f8c1a195a0eec1dd2cee0aba1c2c797070907760ee81e288b700f4b0f96a2886f19245bf44158d5a0f34209849b2f22198432d8fb887c72b0c5fc807716fd07a619a81e8878743cc16190c0875701240c44367a3fa09241f1435b86fe06ba1a6c17d0be90cfe5df81e885af17942f094e0849f1b0c1fe8ab683cf0a2401d419b867e1c9476841759a2a0622090c9cd1d2902fe1d5824f017e2cf40ba8b2912120d040408aa1163204845af871f1c0e0e0c3fc873d16560d345968b35063e2cec81d97e48243079c0408aa1041a093c05f8b3d02ea2424410819b167e20341c6812116760a1459380e10216215c49f85c50ace3144add93530d9e13ac39f8cb115561e82090c0bf167a24241278175071a0d04003882101021af414581210d462ccc07c82d70b660d4c1ab835b289e400216bc0bf167a0d04127817503ce2ca441081891cce36ec480417590420d04558872502b605ac54781238ca6270a090c121167e02fc59e89090c8a2cc4040880d03ce2a84106819b2db21b342b38c5112ea21649c78b33293e0e340ad8fa4824302fc59e80810d7a0a2c1a080071632208412789c50c7a192c3be882727fe2cbc39082870112021470e80b916b502fe58c80bf165e048459c85cb0b926094a958367167e159c59b8b3110121e1c2e78b3b0d1e621c4b789510f6a1eec38289b7165104860f384ba817f2c640cd80811542093c4e28123167e172c59c820d03ce048405f8b31166a0b5c59d878f16660f34250817517a22a4216bc1710b3a206c04089d708ee19844ac9519086e5bbcabe8db28247066c0408aa1049e271416b85cf0246209459c80bf041a048459a8b3102e20a1436a8b270cc22564070857d02162cdc42b893f2b590b5e58c819b01022a8459d82d7166254ac59c820d03ce1e3c05f8b33166a61c49ca8b2b11322c9a16bc1210755066e1d5807105ae06340cd83c316690b5e0cd8b350f7a0b5c59c83c383ce02fc1e142d78b962cfc3de815b16520204a958b3101aa172416b870507870d0459e42d789ee1bea0f3c5b90102079a153c4f70b9102fe29580be84db05c40388186833705c4038818700e2001c0ad82a7165e09b459d85cf1672066c59e81712f2601c404081211b322cc420e866100765464396426d83362cf41538b2f00e20204550826d0fe6572c16b8b33096e0f0c1dc93b911ee25b47598b1887870a9c597807108290b5e0ac814b049e271498f914f07862ce2136c17100e2061cab083b901022a841538b2f02e24e4459993b911ee24e41ea957b166e066c59e8071138a056c4d68b2904da2cfc2e58b3910b635a45938b312ac20f540b88db30fee11fa136c08115421c1458982d704da2ce20cdc2a7165e05c40388081154262bc0cd873d1b061f7c1dc8b3f2af62ccc59b845b16764ee447b893916262ce4ad884f3030d116e153845b165d0a9e04082a7154112ee29780be89230b7ca1f419b8e7a093c4e28814817f0204550820d03362cec05f8b3f16da24e449f93a910ae124425d808115422c9c0708b2b16320894c64810b166601dc5978d290466441a25dc19b050a2cea248c0811542083405f8b3f16da24fc42b819b16760cd44f640bf83362cec0408aa1041a093c4e28817017e0cd41ce8285164e03841e78b3d1a3624fc42b89e4879f205c2da87c3079d02fea388b2b1632066c59d881701022a841278b29063e0d3459e8d1b127a262c72980be869b)))) (q (q (ReplayFast.packedGroup 6 0x11c24190a3090a13fc35b9098878b422422590b507d60eb4b4b88d30d7a181c85783c521450eb622590b5048240c40309089075a02341f9c0471f3e118c85143ad889642d412481e720d507ae1d6828503d50eb685b83950c5e08d41828b112126112c78990a307e6289401b860d0442221c46c93d9211107ae0f58343063a09cc13d9041099a01a41a283ac83d742dc335862f046a0c140f587fb14c6422463b844b1e2600dc18e88de83d731dc2258f13006e18bc11a8305297e007c588869b063a42240f588df8cde258c46d8889075a29946e641eb840e62bc0f5466b88963c4c135827304f6237c8208677006e31dc128930510fe0884159895b0c5e083c334866b1bce081a46fc27b099a0e5417a8a2517ed133618296c32d1a007c32987750da650ea1e2c61d11be20bc48283c50c9e14ac266496387ca0ed4844470f84961c3a4adc2d7095d2566030808c92af3c4c22590b49293081c00344698c0e1b0c2349315087100ee01d9088928f0a1419a95e0807700ec85b48ff92b621f646c95f28077112c85a887d049200ec835487d81020f94c1b807d0892115443e403b81020f9422590b5113a60dcc2b8241206200ec159828b04f209ec1ca839b11ef0cfc512489d88c2428a243c28504c9010e33b8043156d112e84490a30102121c2248463089621f67cf80992131121e8448613214642dc243848f008e3e7c43e9031298e04ac13590412cd62254982884f11b2257c40494ad2d2d21f684490a310fa224e1fd90ae90fb121c208887d216e42243098045076660dc46a823d26b641ac44982852e71224eb9c86bd26ca2272243c4870906422430980452146424cac783e7298e0ecc6c4903090fb42dc2438c99093e426424190890c260114040867526ae444455b895f07ca4c240469695008e3e7a243d0890c26011485196bd21260f9c2439099089612141d988d111ba4c243208f87206236f48204487a112428c44984868d6f42dc844861321463e7c286904126ca12dc404450d97a64c62243d0a321125af484983e730ae23dc85780450c260ecc46888dd216e1adc81888910a1a2c2c2438eb50c4a23549ad83a110fa410480b96f890fb36c46d786771d7a4d9443c880b0f0a25241ca887d051a289235bd089089a1ada47bd08921465af484983e711ee40c4317817491ef3ed4835489d9962410204cc04701312266139826b2cd64102449c461216d218e15a806880df01bc511485f986a2b2c2638c1e90bb2dbc5b943138af22c320bbc1770625135626a8c2a90b720743bd4859873a408c3fa88e305151e36405837885331e3414c953e823f00fc08f44ab831206342558594909b27740ed92ad21164fd2425c341050d1cee4ee81df03c64fd404e819d008e41f2143c84b1cce02044ee8189031a1c743be93ff011217c414588210efe0a1c39d80b9037d212e04089dd10961dcc0c4818d011217c432e8e672e76198c14587150f69212e425884d0cba198c733947f10b202044ee80850112382c58387390f6a0a2a42cc9dd011202145158ccc909b0d046fa484b868206322b7c0890cd512ae04089dd008e372cb8244a793de12ac56884a7159912ae25584c1187915962b28be30ade2f222b2c5691cd5028e051827f0aca081a420c9dd09a6285241dd2eb143d209e24d827f0939208e1248e2885e307ec6a842b985e20ae240cd04d217120567b68e9c867f14f419f4809807a58f23fbc6c31c291d6e159875b19051fa61448b908f775bd464147b9847217b485247b58a9e227405c478f903239a23c1c009009e094c1358236861b1fe43f983b106191e063f983091555070e410833703851d9e811828a8e6f131c408852f00ee50bcad446b5a7fe1c746ce46518c1a00f416380bd110608822e6c201075515ae167922284b3009400a825911c5156e0db80be88bf0c74003421f8c2200dc1658247043d102e160829e81b32224775406981b246ac8ce8069080e4692034c069008a461a034c069219e03648d5861f0482181c8ce91ad0d863c0432840d981b203f48c38069219e467422f8f4107fe184cb2a40d980d2433c22f8f41047e03648ce918707fe102cc1b445fa30e036403490cf08be08f40c1916a88bf0364040840b08be60da247c0810822625a22fd19d07f64692205d19d08be112c23191a7232a254c7e040d98816415403490cf0ab6112406c8f4101021044c4b9187008e184c4728fc111b62224247916b235a12bca37455b8ab63d0406cd18700d2433c8ce83ff01b1156e205919d01021044c4b9187008e3f0423191a507f6307a205d193230e46741f3840a895f0e54512448f847a36b2205c069219e36aca8b823d144a0e548b54375813616ca0f8c061281101a60348273224a09e41358375235a18340f88f41026e46748c391a51f820fec1fcc9f52cd507c603481f123560dd434d827908163f041fc848f0cde461c1f2828301ce02741ca83dd0e01123e142806887f301a413981f123560fe41448665233a513cad58e0d09610fe603481f123560dd48d68273224a09ac1fc8f451db246541f28979112a2364772918687f301a413c81f123560dd434d827b235a102c7e080e7234a081c3ba876d006e09cc892867704d60fe433191870806123c8ca897926963b92247c0a90ab6112423a8c2526c217348d3856b184d) (q (ReplayFast.packedGroup 6 0x12d473341cd90422d9c19c85b5076209eca6181cd08350c5e410816f16ce513c19c8353062e039c1d88064896b36e46a343af82de5792183c4011b8509fe3fc8d9a840f335cc1140a382520b6c3c0827f0eea028c45f83af040e351c25a83071b49028e13f8277014512d63ba82db040e351c3cb82db02521e046aa8d47198e12d213fc2db02521e0413f839b104d09fe18380c31092516413a827f0da6186a051c2db0422028c19b808116f622dc1454827a5da3554368860e8fef37843e182e68a433a6c32384c50a411c0e4248e0a8e0305bc00d45d388ea13ea10dcfbb1b69086646388cb260a221410d82190ba6000c12a46c1859e0104464464f85764dba312c4f724c90fe62f98a2f14dd0e96ac78cb1104d08de356958f21b105d683680cfa0f641cc0ba907907f23e4c4f288d526b6119c81a88d3105e236c44486c307fa11841d28f09019e0184305807d28de1a5434b8249056609cc2eb87a520ae08dcaf0864f0bc217b4182874d0e5a28921fcc17520f241ec83986c307fa11841d28f09019e0184305969711aa4d6c9b2810d20690f2e30584552c9e25e20bad073141241ec8398461074a3c2406780612c7e40d433b804530ae1c249b082b30d7a1e940ba9463190611343804175874a3c24067862f28fe0ce40ba43618c160fe2099c4610fed033e813836120de1894505907b0c160e8404095f311a2235446e935b1616120c83984610c8241c483b80cf1d6a4c6483a90350cee4d9475e887930ae1af438184a9007613c42e440cf86c241bc8138a0b2be6234446e862500b20f2c28280cf1dae1c02067ca0b06c241bc813862500b257cc46888dd07961414839864120e241dc75a90751616120c09984f109020d848379027141657cc46888dd074a3c24839864120e20284023808103be033a1b0d07314160114813907b08c24f641b087f720f10d8646d888911a24c245059027074a3c24040907b0fda18b420896bd0bd2625c0b88483008e3e4c03e969528de08f483882b320ae61ac24a83610d821c021b0c3610f0214fc58f4a0ba0e628261fd907689c35a74b0243a5874a41e420280711b5241ec5049836874b01c4040907708060e943de828b073607fc72e862f00ca09ec9cf87012a2e14f415984e0874b41dc201803900e241ec30586bd0da21b4c839800708c24f6446d88d5108e4d6c9b29035117e0e9481348bfac7e09cc00e830d117d2826230907286b317dcba78ad285e309cc1ac839905e2106a4facfc913df0e547eb427f84fe22fa4f6ca55110a253c16487570f5a17524f2c60514d9276e11f839e939b1d642ea49c98c26011410e888711b226624e3c2df2bf527163a08ea893872a4424e4035881a00d24e0c52b30f926f64de81bb03723f6a4decfcb24790a5608d829493773f940db920a936f48643aa921c8d0b020434285cf14b926c666b936c8d8b0f94c4b86c493570f94087d89707e1040608083ff021d040668e8f0e80f70404019884710a201ec004937a925f5a9c497940c87470e8c30e8dda86170c2c6d349a18b3a1aca35dc71f1a6513f6bea84fc82e705cc653412d85120aa4bf486bb025a570a4bbc6a504e125be3a685d492db4d3c6be89b12c791f5616c904e8bfb17f43ea4963929e269a4adc30509b9119680d84652015129e07f8289094d255e0528a910885241617096f4889f241422a844f24cd243e16482472bed1c363ac870c921b0be411d49059aba4a7a3dac90f2661009e01387b4874f0e9cb2540438c1a010a178c1fd05e123fe305911091531814c0441e9867607a220ac9dd08291e063ff878080cb019448646b3870622a21ebc74507ad02e635980b891bf0acc72548a58d622fb2384c60b156d180e301870886c31bdc1b0489d819637ca44cc0811559224e0f788a68d6f0554475469b90920992335c1550fc115ae1cf90028a772ea45cd44cd817e3ab455642b99a820ae2256d2e509590d6e1c3835a83f30a240fc444b821625dc54f43f38e42198c3be43c58ad6426a1d6c6070c26499a127c59f1a5d07ae55e8ab283934ffc38e86888077093c85b908900763e7c03e81eb216a112c0e48f1283d7093c85b908900763e7c03e846f30ae092c12482411e2641ac81881eb2bc20c1425741eba112093c0f590b70c1600ec7cf846f076623449828898849f42bc84484030802255a01dd0af211200ec2258f1308060724c1b9089113a42da01dd0b5211242bc20081eb216e182c01d83ad1e26044c1e2824120624c3c82086772146118412743c59b5642221d6d0af0a7642220f5c0452111072611f8247206207ac8354137ab5619ba021c45d012661040e4867508ba116c2b982688077428c01d8f13211200e485b889327b2236c444860b043a00ec7898043048e41aa021c043216a00ec78981eb047e40c2021c03b04963c4a01dc03b00c6010a01dc03b00870eb4849403b80760fcc8448043089642d409b8f9f008e0f14022844b216a1af467d8e150c3240c401d88a5298504de02190a3112601f485b4043889642d430386bd04920904835903121124ec431c812b121a00ec820813707e642dc1e2804287e70a2484483ad21260fccc4b43c587fa428a1d6d089089642d430386bd07d60eb447f9808875b112c85a908907d609048188061075a5a5c46d88d510a24d6c01d808d078a) (ReplayFast.packedGroup 6 0xfac31794c72c7e09ac81983cb0182417485d876f14010ff68348467206610ec7c88461008a0ff478383ff0cae60dc339823f125a40921fec43b1f22119c81983fd20ce0114230809f0422011c089957d091e416c1f387090ce651643838eb088cf011483484610cee1a64384442b8122184c215443b800e41a4305843b20ce118c01f80af08ce409434c8d7b0e1223442eb86750cee237482e90330eb61044831905b00b20f2475a84830a1a41823adccb1050a30a234cc3fb20c5119e8348061298e58fc135903320c60fec1b0443b93ca23549ad800720d2119c21d903300c258e482e80ab2d5510ee82c813320490ff6834905908c20ff4361860102665a5c81288d526b64d9481988e12c724172099c3fd026504b6575905e818300ec82c804511920a3447288db11aa21449ad8ebd0f5a41944b68f91025a030482e412d9906076405096b5000d030601d9059087640cc33b80451192084c64182b3012e2e8c47286bd11a22354982935b0f8a094c75e834304d61e943d6828b071a41941cc80c1025910ee64188c905660982049d0590076184464188c908de10ec8198351281a41744cc80930cea235408f935b03621a643d2875a88774164237803b0c22320c33b843b05661e946be934f03625bf2130c3511d62027c2f982611fcd28ee27e8bc0898b1314bac4a338dba01147704a29846a369c7248e3294031da46b78072895b12b409249fb8096049c03647c7a57a1ebc95f4779847a441a0b9c0c70aba1de2063c9dd195d03060e880c7018205ca3e0c7c10f8e04f24c1c15b12611f7e0b883410fbe3a446a1496593ba28cc3168428926b01240898d392e420dd2499d0bf0482459a1b4c7f107320da2498c16f26f10d3e49c893f117a215cae4834e923b2f945d88321174d241e04089dd02e24e8c9fd818900c6352c48347ff8fea1ffc4fd472b8e56346a488c57517b520f63229022907313f454642cd996e0b34294852f19e9034602580d08fdf00dc785427f93ba09fc6b147c99efe1eb47be4313954a0c4c587856d16290c5e16483168f6f0ad43db88008dd31bac374853e8b031604310802504c234123dac09f2af91a7e870828a8c131a7c4c645f785ba030c7b645af85c21f341c1980c8b5b18546f845ab871616aa130c27504c116ae2d086ef10360e7435982dd2a120aba2d4d2f73169160613b97d4870b05fc0be800685270e145d0400180020a4a2bfc0012619153e00088388a67000441e451b80021fba27ec7c90f8604f21acc3590bee131c2648c5289b7233c11c44d989963caa238c16f199111b690082c322c90f1e05a80be83f315f47b2412583f212c2039c6150b82153a000ca3b0002293c5288403024900060008a51149a10040924001800201cc023848e8003000451e41258b5a16a4b6d95f281b3036446d400194a228ec522860b000101ce092847100e613dc5228a51149611b42388073148e04944cc88d712620f1c51484d909ea290226cca51148e2664468890b024a16ac2d684db2cfa045c500890504ae0d0c9a78a4888e3049426c8a4109e2291c52885ab0b5211b452581b908e215fa26cca4714a23b2448888d713322912213c2cf1a610f1e2d585a9037a1ecc2c043c188020f02068c0d102fe177a000c5af0b5a16a41f48533123a248446e88d700010496528851b147e291430483c7148e16ac2d4804509b22904092936711a24c2427e8a4308ea15349e48cf6824b136452084f300e6200c4b8888710ce04940d88426824b049452784031475136602285ab09b23bb46ad84490f6a290c03980a101022f82092c44908aa290c08981248a3728fc5228a4b14a211ac28d84719262235c47243c7947e29145448a4b08e229041e38935126224cc4448965130651bc52c89a514da0acc5148a4912262802544ca3f148a294401f860908de4d9c46d888908e229044b884f300e511c6528803f08de3bb21e3c4710a35000600083c688db291c525846d14a11e16a5780d48a6300fc305968a89fb1154a48429d85f60ad414e429385261e14aad41cf8102073c2988a89051619843328771070e13f447881d92fbd073e0e7847d281213f20e7ca89039e13f654484fd047a20c641188308a630c743679023063a13f43ba8451096a11ac0ec836689fb0c741c38bfb063e0c9460785311871098e13184fd0ce217ac2f9816f1c05272e044808513961f82544c6cf063a408a538c1550b291fdeb8c8c0485cf0b9c3e487f694db1eb47514a67b1224e12532c1a10702077a426c1550e75076e0408187010a02246658526833f076c0cf884c94c7011c0e885b6896b12d42284a538412020a42dc0bb0e72216a50fc0471bbd0eae0b88cc907564e8a50bcc49120d2846382920494170b046224a098ee619ba4bcc60d29560872464c8c900760b0403448c985862c2245bc827310111462288e289047208c231846f2219208e7d884611f5511464118450904f08f4124910a8eeb08f41249116896b12d44ea846f14cd12d611e82491f5e11bc88b441b9f1e09047ce43eb84f661a21d8c8170f2a169a1d7c06328110d4e10890ac838b15e410594f5274e071219cc2b50592414482383eb20910c5e165803a83d72acc0f58abb09922f7a098c1312889073648483af06721cfc18b8353039a56e41c64353904205bca2783390ff6))) (q (ReplayFast.packedGroup 6 0x49a1a9d0f71d7649220f0d43f0e8638920a9c71506a5015e1a0808102a6164c6fa8d4b0bd2197c32c881d13ba0734a3f8b712b560fbc55581e10502364438396150942015c50081f700e611ec3ce932f0ece159c4808e3c80af2774768805710b6226a0f0c081039a197c5b885e9103a0fbc55595ab02a619644ee81e10f72015c5768e2d0d0e255423389370ece24046388c7f190a320456d83bb18d50fbe4ee83f907dd10ee32982f287df02040e681530bd21c941ec415382fa57940c183ef10b6020440e815300920234c4b817d315e11f46a585e902aa2424ad5843b14be1a040d7443bae562de21f7c049011a11f432f8659103a1da41f785f3215235bc683815500410fbe32c881d13ba058e368807282a7054c0c180c882a7054c04081830092023423e847b2b5601845b3805d312e05f4c57865f0cb220744ee97e918ca10c4343867f1fd2280464484b10876058c18f83ef181910ee21d8bf882a702042f48d4b03060124046847d08f627740a98a2f086a2ac40d749e58b0a058a4e1c045007a3f924aecd610825055e624815692232a440178c8d111d0f464ee83d111ca43aa236c58508d9228614486450349225ea498773000d222eae38c8c8feb09d46a647b9827a4ffc0f0877a8ecf2bac73d8a5c8d5f1abc356976c8e37004c089972108f9165657f978a8a770d649ca8dec888f064cab3436981963a0c9ef41eb81021d9a0cbd69524410526182814882db02140a588e51385049e065942b013e072c660802f1a7a09d409341518c3a3dd20a4c085046609e466687bd0f71043e0a4812912b903a60ba82c922ad03261ce87f50fe6408c9f089090196043c0a880c903d603a2064c0c90196043c0cb80e902a2007423e81cb0fc103a60649409021d03260c5816d031a4e8c0aa80c901d1054600a8a1e821f408c9f0890906d205449f08909021e3954087950b032d043e1b4902312120204337810e82a3004c0a88197088e01249d180c8888f37d42c9866f25fe2eec1f894bb116e0fec228415182a216521b4ca7101d107ae040801d142a19bc03082b91776626457388b6832f24248118007024a03a41ce87f327c2020415c8d4b2afa19bc1b498972976012495081eb032d0da633783f0832f3b2c59092b481d303a42239023121219bc251923681d3111c1ce87f327c2242415c8bbb032e319c0038447073a1fcc074853b00920da445089108a771efc64141979212408c337816b02b606344988e1f11161c6caf08273032e0ac2223c9092046111c9f09419010230b405f8c2b1592309c61484a312da15e444b87af0ebd065e1ce87f1032e0daa223c9092832111c29d496db10a2a52223c39d0fe6408c9f0890928322fe404082b9088d0da648490230cde04e41ce87f3100e4f84a0c80810092625c2db88a12ac2063c1b4853b088e2e6c56c8c6918ea2d0456f8c79197a0824362c3230ec9111e362870506ee2d445518b4d088e2d4c295875e8d8b2f0c66f832519a6049229dcf03180d0da66a08368857305c4483852481d30ae40aa839d20462424337808105720124c4b808d00c2032c6a585e909a6063c09c880727c250641b48d4109ea13dc36280e886d3338c5778cdd16aa33842bc84cb146d0ae61ce87f3289a408c484866f283202040c685931a960da44b68b4b0a76387ca0f8bc1057125b60c680cb0b2a011c3f0491181024bacbfd85e9031923fe6688df491ef020447848ef8c220b2c3ac95e9043d0b5e16b943a8e1739b43858f428ea30fa43a894772be5239662489ac8d8b020404680610cde387c3628e2a91434e344ac941690c705bcb8047bf926237d47b647bd810a022451146f193ba3344437458d82fe1a6a203c125307e37ac20391c6824b479409291f70b1a470a302c3eb087916363de8f490de218146ac91f90d865a5c09988d521b64d6c0309365226204ac470810d0b191bc68f281251bd50ef64ee8b5a824b470c3de8f49010247941de8125311a0a2cac793c91bd90496022934523f2479435e81251f9a218c36886d30d7a011430589dd0f7e35ec38490dd11aa19cc33a82b326b6476c34b940d0f4a33f46ec801906a262c2092c6d10da61af43de8f49008a47e4305934501024794023848f23a20f9c9ec88d526b64d9489897050f6a0e942cc93d911aa4d6c35e89dd077a1c2447f81250ce6476c32d8eb1285a29cc3788dc890c72e8c89847bf8f7a3d241de83e507ce474431687ed0cda0784576475bab562b9a383c7df0f7d1a660b894f68caf432425445658aca2f1c4888bdc8c433dfc948870f25850d5609e83550c4117e615988f71905175e16782d1007511a6c2094fb08d1161616588628a470cec0c6451ba4521eb491244859ba24c84471446791de126a22dc8650075112e106844a88772f9c5fa88ab17fe300c41885f917f6437c5fe43ff9f32420423790a087fb183422d400babee221c0058d8e86c3228428d4103a6ca27e4b3540c191b22392049d05f20b241a400383fd0d86419c23086bd01021a64145969711a2237498480931f22011c247905b2b1e030482e8641090a409429182732065030604c84750b92040a049c69908c20ff436190672d2e236c44488d111ba1af4040828b04d60d84a3780c12066024c8128615311a416c1d286411bda41742c285c88183615c02289dd00c2) (q (ReplayFast.packedGroup 6 0x76e02d89dd0ace050405f85770ada30dc626978b0afa5c9c3a289d2828305c40aa86cf03120cd49a481e280b7316c0a0805a83870c8c5c8405b817e016c62c80e58e7a279c3ef8341120d016e2dc805b0e92558c99a833512624e34483841109ea03947b3405b97225e4c62d808115a6083460985091852070c47593a30272056cb8b8085180a210402d8873183a1e8462641c381022b4c6098c5b0b720cec60287050602016c61b8c1d123e3134aae853b0d9d05060408ad302e2055435b834106760cd45c88c59180a304c02d8509183a30a453283810b3e076a082c73d0e4a20840a040e5810254846f640838a56073462c4075810616242ce8c4d186e01d41b789951186070a03ac0830b3a01d461b408398b620341bb820d0b72159c07e808318b21c14529892b01ca31346238c1d123e230461b96cf020a04e4136408398b6203410685b901fa020cb6794f5027224fc1a08857031a01c4083408398b60ddc0d882b313ba23046f683590b0e313404186fd12120d0406f838d1da23754145843104b61a2203ac5670602316c2238371183a1e5c35d830118b613041068567056631642b185c5127a24fc2af88571722304c08385492a361ccc03a81ef03e60912223c4c1041a24242b185c529aa229a0e1c7cd070630740c988a70fb6158c22381c318250c0e192831f18b20734609430186ee0422126c3c7186d09164c588af00ee01c410685670b4230141268b5316c6001c9c6831d072a0d045a48b77048a20443b2876116d21bf42ae9544849b262c4578071271a001c609831d068209141808c590ac60a3c3b093cf038109161268245060510962ce8bfa882b19645fd42b791920b2c15b42838cce30e20eeca270efd068eaf087d10949059e2b3816703460e2c540859b171a15a45c741a784d626d450684fc8347159c2e481a702ce52bc0408ac102ce11242b3856517c65eb40d184c11cde2e9c0aa8a8314ca07741ca8900834f15d45c7416782ce52c4289416782ce172c5c7418b9036297a0b3c577017d04760c58189010a239206fc8210682217206ecb8f0166037c06e80f3898212fc3f48aac81bf02cc2c480df155a02cc05f8b8f172a03cc5bf837701ba042640688932b0903ce05f8b8f172a53d449f8857101a037c55680b30b0e2e1c26695851ce607bc03897d30272148a06fc0b3017e2e3c1058289172216245ca828316fa1a9432a80dd8b0e2e1a059c89901fa02cc05f8b8d171e159c2ce8b87099a035426080dd1022204c5c98b91032a037c288915a81bf03840b340dd971e16745c384c1171a065410589df0ace07042e28939127624fc49388f510ae0424083951b01be038406e803717122df4686849f11c2107c7d9854708e6532c33b953904a102ce5c680bf171e082c2b38b950b4a20343c380b31716226408e80f314f652dc2658a87124e2e4449c89c1139e2e4a079c0bf172a047444c80fd01662e2c5c7880d0416159c20f81a709962a1c5c8886f01e61054003957d08f5105618e81e7139e1bf44958b92834f107c44c8b8f101a082c2b385c5127e215c0d381092b0e03845c4849f16f9069e20f80af08f5047644c80b317161e1c5c7880d032a082c2b38b85098e14a42e288b5127a24fc20f891710ae047408580710b864e345c04167850a2df208ec1f301c2038c5be8b890fb20ee428b94d10e622e040e68b928167159c44c8787171e203405980e101c62df45c49395093e2e1420f84c714f502ce5c7873f016653d49ed8a87082a2e42059c3e5032a2e3c10589df127224fc49388572ffa52dc268841f266a2e041c8854f023a059c0d38b89150e1094ac3938f0166143a39fc80d04162e1426385c5127e52540388939124e5ff4268820b1b062e4cae5813902b621cc5bf45c382d20e4410585c3211e24f407080e3122e2df45c498c529a10cce39f8725066656da314c0810c5121663328858942b1c7c9c2889f14cd26de7d082411f7d1c3e4db87550e1e3d7228dc51b2455216640e8ca92d7111660b58081070e12ac42c442d88b210b2495c52b2b3250f44e048fda8da1ba4a3148c5b0c60b3cc3247ddaad6505a0f0c1e1063114762f9851c886710cc23d454bab423634092448da5fe5f42210c421032a2854462854b0fba24ac47e848c942b1f6c3f197a91a45284e0718a01841a1cda31dc0cb0c75111e1b8844687fb11741fe49f98996312a4eac60d26c923ee4078f26860f092418342078226081a185c1fb061502a66b780a880af199402b489b8b5e384a3f7c0450fdd04fe0fe813e8d5f0a2435745db856632e205bc5db016d137e0c18af28033137c00c477597322c8a275c77513a90f3e30a84ea85430a841e7434d93ba0d32252c16f094921761f98e1c90b7044c322484184223a9a2a2c54522a11f46555831106a90ade01d8069056e23223cec05728850c4e8f69747237d08e618988fb09922172107c20f0bda08e42f986ef1bf11db6a628ae68e870e542c28b168e0f0e547e7436d93ba1ef40448d8106d919661e38ac288cb119480f463baf721c646ff44a980e20692233c81b0d02548c3e841dd9c4a07721fcc76d000d0fbe71889d6877718ec57d429388ee12a20f1c81b0716541ca1081e31a5e0a4c14041cb82260352067c2c9058e033a0a3c0c50fc2072c0a38840824f011c3da8eef1426) (ReplayFast.packedGroup 6 0x207c9bf82cf236109b6024826d141218546fa97cd050109b6b9c8312825b19bc024808128fe27cc19b8615062604b2122c25b043609140098049008e08f484d9007220e0b24b1f94c7228e09ac9e892b684b70204126caeb0822195a10dc21b0112498c1f289dd0ef258fc317947f298e451c032847104d6072cb4b900711a24c14b3592b6848b0204575808d043701843bc41f38e864b9a0f1c4e516fd069e0d387fc83b7055414341c782aa16841c5873a8387610477592c0835b216c48441ab85fe110449b41a785521abc5bd4199962208da05cccd72af9009e0038089034e001c0428089039a2774a3f80271baa0662013c65d000e07344ee802712ce3fa438b40278cca0644331865d000e0734a3f89dd0356009405c80272ff61c4c375890906da0e320d5c007010a02241de41a7800e073441080850326277438e819991c600945ad4193a8fe1ad20c8c1551095062e13589b50e060a0209dc4a52bc1048e02e805f003a044c1ee405980b2048c09d8049011a018488d823d0306481a09dd285057a048c96780590076010404085e90316004c031805d00c204ec94d911b076a116c11e88d100d2481c46e8ccd11223ad428292c90df215420c5c0590246062c96880810bd200ec94282bd259e502481092c507f635ec22d88db00d222240c8911b047a481c0c982b3059e1e049228d8b0a7e19bc05d842283270af476a4191857a4b3c942805903164b44a0492c507f640846bd88db1112116c034844d240e0c5c76a418b807601049428123259e0164120840104920f0488d920711b607c4030888920420234213801708b649143ea806882774b3c20083e925a2123c94d4123a50a4b3c02c92c507f62e1202cc3e50276481c0c18123250a016422d911b089a01a2091c13b240e060c01d89dd25a20164091911a827704ec18b83e52a2e4a1209dc31d02764b442a5877d029309245c9413ba59e02141f2841125364a1409d969711ae24840248fb5306e545c88d82b3064a1614a639405198209e43bb92c88277112447b86fa80b327741f281810306021404492cf00764a1422d95f300d2234446e813b25a2104402c929b0bbe3ad40178135259104ee1f281830482353c16783951cad048e0a4806907da04640c18123007501661f28411057a4a1494d92cf00b2446c0c1844d07da545a02cc3e50df64a14b4b88db1112214446888dd07424b14810803d00b22c2c3208eb509064abc964850d22aa0664b0082210276060c01d41418c1a3d2a091c6070359037e0aa8a6480eb15ec54c405ba792037c602833b00b631640e6882115621ffc392816b0245016e03a805b1262304a02dcc5300b6311c29580df180a0cec0e1812481bf01d4629808115a6016c62380df18b2158c295873102820c7419a8b911826062c45988ad1282262468d95992e4a230437e908518b5062e629805b188e14ac56987e717e2062c4c889411236346ca6898c51bd9062e18e9555051a56641ca82be8283314c02d8c4701be316429582b300ea24c42ab812481bf01d404089dd039a0d046fa818d0312050406f808905163fa412e85f08283314c02d8c47185214a40d3408384363b1a03acc5301022b4c02d8c4702aa056c05f8c0501060dbc1bb83711212316c60e8c592832157c29585570c52268403a408382b630140aa80bf029604e40408ad318a6083402d8c4713ba05040c5819118b615e40c981a7010614ac6098c59300e2084484883b01be30743cf800706da0a2a0c9c08115a6083402d8c47063a0d0462c852b0ec506460ad8c0502aa02fc0408ad3041a016c6238191063a18a40c1834118b214ac03a859d03261bf479983950d661e2ca06920d1eae3f64215913880eb02fc61b824d0aee01d480a41938b3a1f4c1ca85da83230204569805b188e50641c18c1d0326229c61b819118b214ac0d3c12506062e420c8cd5716bd062e0ad8c050296314c04088070ac620340e683411076316cadc8d570e3e23044f2414182b630140a58c5300b6311c61485290282201c2b1880d039a0d0441d8c5b024a1c7c2c2414198a6016c6238c290a5202041ac8155017e04e456995a90dc224ec62693a50282159c2c3824d038d05060408ad318a6016c6238c290a5256a449e898b02720d640aa80bf0dc231340a08c5b03161bf438f8c592f36573a0a0cc5300b6311c614852906b215e4959405b80b64f24629405b80b606442d081408323016c2dc808115a602fc0c885890b3a313461b88c1049a06540d3873d0ac65f4c6918139127e215c1368e72834f02fc0408ad300b606442ce824d01aa16e44608c370b1231340ed820d02e214941dc8421187e551461490070a5e2d7c62c4191817e076c02d8191189a06ac0f193fb09a2069c84281390fae0dbcc1c886b124e5e7c1c18c1c834f05c429283b927f6076cbc9805b010213d40d381f30f264f7a0f9c05b0e3e316439385b9010227741e98c2906b214bc95941a78e3e158c394872715a608342dc89dd1072069c34e86b117e230fc6f680e11985078e02d87f30ff21d2439e949b18263164bdf95070f9e301444d83210d663074147839522c906ae0ed85b901022b4c46080d5049a40220c8c08115a605c44ee869903225e2c2718a9d03fa06ac3a296af09f213ec1ee89d3135a10d451a83d500c609342ff8d451851))))) (q (q (q (ReplayFast.packedGroup 6 0x21e1a0825b04662a5404083350676086c0fa8285072a209412680871d3908ce040825b03ea004c1ca95cb13ba352cc4b979718e613c4a8341f58b9e0cec12d8395066a0d0404082328027096c1ca882506760cd41a080810026060c0fa931f0467237c10dcc0706c62dfa0fac01304b602040238183050a0e54412833b066a0d0410d98d70da2376430a85cf2a3225940fa421b872a05641a08335067620941ca801304b60a1400b84dd009a1b543fd8e232da60fc426a41598c76275a026c6a90da900566038b7f17f222ac1f1864d1e49004e0268015019a112414381592b960a1419a80130466005c12d839506760d0418e808127ea53241fb886d132e086c5dd81111d3a3a04906421b952a39d474e863d04d9005602681592b960a1419a8013002e005412d8395104a0cec1a0808101aa2a0c14784dd0ae20f6c10d8fe11782225c7b884d4851f0e54040804d01aa0a1c0ac95cb050a0cd40098233002e096c19d834111be3a945bf8c6714de39d2143c0812a561e120fac017002a004cc6b8a6f16ca1b44af882ad0f2a2a5422287670936268c0fa426d980e34945618c03302a2fe212dc25b04da0224026c159009909b60f3833b06820cd41ca826d083a079c19d8341050e2f0419a839504da03bc12d85cf0306021429380bf08265a1c70d93fb09e21204253882a850f0e544128341066a0cec0f3826d0c761b52136c82513ba196c36880730b8237641df83691c0228d427895cb1d2a0224247425b872a209419d834113ba079c12d826d178237a40b180ef083a104c70d97d10112335c273426d8b3a0da212dc1e7072a209419d8341010226c406a841d04361b446ec424d8ce2050c34d421b8b4251a40aa8e8e840f0a144128335128e0c2ca348abe83bb58549f78db682db20840ee40bb85ba21a201dc1130f69002e306800b3089006e9e4801b008e0204b8280d5136239c4b3b8d7519960a2c762834d02de05c4013947f0c1e1164a368ea4803700ec040893705fe02ec00d802502da186c864844282db00ec49b82ff0176006c012801f002e0d041de40bb810210443f68ed90cde352cb328d82803700ec04089dd126e0bfc00d80bb1db219bc6a5938b1a12279c41084d30b5a249200dc01b00760bfc49b85f32716183c2f289dd0112021410381db12ae61fc2d9816d047a20c4a3f820f11f213a20b6c03b01ba0bfa00dc25b138600ec49b89dd003651fc418816d0e9a2a6c7a286830cfe61fc0fb823d27761bec10e82cb110a22e4196416d807619e412d861b05fe24dc9c583e513ba0224103895730fe16cc11e83ff1726370c16495d50eb249ac924887f09e2237475a92608037096c4e1803b07ca0bfc49b816d0c5e531cac781ab194a0fac13c801b0c3642ec221843f0df6312429c854d199a3a841ff82951006498200dd4c700c20bfc49b89dd066e367c0fb816f003616cc662416d96ce00ec17f893713ba186c9c5816d040f02244ab8ccc82db186c01d88310cf22774c3f823d17261d646c286150df504b67de8d0f233500ee040824d025a0a1c01d90bb0c561854bd9943b0c3627740b7831906620c6c0c182e728c616ac1e780bf040e20aa01dc12d050e42ec315866f010a1854bd9861b0c1e00ec24789dd04363b1c80c816d07a2325487c820116c243fc1cd833b26a6580a10dc12d0c2a02044ee803b091e0a1c30d84290cde0f9437e80710c7a09b4180828f0436060c17383c512510a3e67f83bb057e0c8c40787330ec2263c4b58eb3164a083414742bf9a020914676421b84360492147cce50d8a33b2143c12d0c2a00ec247808113ba01c431e874d0ee61c9438a828702da0afc147830197922f2c55a824517890afe38a871f0e4a1da43b787730c2a2774a27816f06321b9c3178061298e09e46ce81bf08e21e7c43d85a530190a3e136831f237e04948e7804507d2164428391e309ea4d44480426d84da2b8a0b6c8ff1d8d04b6096815b02d909b66508c9f048a32720b6c12d067637d409682f705e60e64682893105ee0dfc17983d90ca617943d1412d8076123c04080710c7a04b40b6828f2b1e0e540c187e5190a321c56d8c610d4a09b2147c18318fe066e1ca87e482db04b401d848f010218f40c1850309fe159c276961d0fca244c1ca89c4825b00ec247808113ba01c431e828713ca3a8472d8ef902720dbc096819b011a239405f816d051e30d410582bf15f233e4675983928f24e3a15fc8130dc2339c1228af4851f330499c8d7709e625f2143c9dd00e232146438adb048a31fcac788ff0942318434e826d81c2112a122c0e30d46112a0cdc03b13ba04b43358155011a28ac0128df525fe076c3078ea4825b0214030805f003e00ec2478081017619bc4f38dd50bce626415689e5190a321c56d8c71190234dc63f403b825a022401d80491bea164c0cd8dfd04da2e746428c71048a14a497f8c8084db04b4044866f03363b446ea80490176005c41085b507b1066e044866f0ede16b40cd89dd025a022476c86152f9a19bc3b7988d0c4627cc53a803b0176012400b82ad12022e746428c8118e214a4122412d863a022401dc12d0cde2d9c3a680bb009200c400b826d0126630c50482ad007628b4825426d8cde2d9c1439739237e435c189861504da0494c4689eb18c50a1e33780152e7246fc189876f0ed2) (ReplayFast.packedGroup 6 0x408c1ce80c90fe2021408e8c8b1e66266c46080bf18762fec61a955d186501ce2fd80a130fd008604089dd017201cc0598021031a011c6a587e0804302cc0398021035a050a010c0730cde02cc02580730102277405c86150da61b4401098d70cda001c0638b650c5a23c42f48d4b079e0ec43048476804305540fb8143281205f402e802101cd02ce05c8615016601cc316866d02a606343b4876f13ba06fc38a84f51ade360c452816082a718b424780570add02ce03980b90c2a02cc0c681530f3a27ca0a9c073017202cc0c9815321ee441c7d5910121ae40ac30983e90592344c0dc9465221213c488240b3828601cc0c980b90c2a02cc024808d00c220c453a90f7220e440486b92eb07d2615c15a90c6832702e40038073010202e430a8b711a9606ac0c9805703ee154c00d4193817201cc30a8b71035602046a5815313ba635c33784290b9e064a0d5c0813132173425041938c2a19b4315853f0d7a635c05c8553088624dc1668125200e4a7495b823d18d9054e04080b90c2a050c5b88d4b016637d425081530cda19bc31585cf0a7e154cbb940b38102352c2f4861516e22774024808d192a16dc02e815331ae19b433780c70c561b4c1d8806f016638447b741538102015c3ad41438172001a059c47b093a24dc3424073816601cc4ee80b90c2a031ca0c881b000e0e143e18085023a1c642d388411a0e42ea063c61502b6518c374872c816702e432e86650ede1da4040828b004e09dc3dc40738172063404280730ede02cc0e68192816702e403986650cba37d404089dd02a606fc4df828a80e702e40c68089082202141f280c70cb6173c368808113ba1b4c03985c10d7a02e42c98df50c2a0a144989023207a4bfc70581430a3a098c7008d07015a0efc5ac887b28da13ec15984592e2a11240599857035640a485c90fd008222c20d5d857047a23b47e240c78172063404480851bea02044ee86152876006cbd981891c160574145848505020964b7840b98676004c3b986152f661dcc009946301721dcc00989dd0c360f3a05cc773002619bc30a80130ee6031c3b986150026020419d9463038e1a4405c848081ef183471c40c780361a42054c6a5101e1b32037c3e5018e18bc03789dd040a524c354824c80df031c31780a900ca345403740a9818e27741f2889f01521b444a440a983e2015a037c06f051202a406a8a8b01520f9445040a9aa32039c40b80c707ca1b440378289035639e41ab80a9263e03da0d5c817018e0f9436898d700de0a246f780a90b9603da054c199046e127c70694bb0e9202a207bc1ab017e2b2c6178c39170e30d410480e30e6d01be063862f05120f94037859b31ae524c0328d21050e039c14785a325d203dc5658c2f18722e1c5098c34851f11249748936850f3e6c69687d682c7166c2cb80d4818f1b4406381218026001a063c121102e0f9406398d7051227746a5804731320a1c30a8163079e2d941d8898d08ee4db2143d40900ba0a246a589dd008e17c432287d71a5a2a2cc1140c782420a241f2828f049a0a1c32280c6851f0f9432f8b70850f277444f8948824327743688121113e015c4a4412187ca1b4413680132a320a3c14480071a96635c14389dd03be205c52f84f909fe11143e586f1135a056c090805d1c9e3802147c01307ca1b4414489dd03be09b414380070bd2205c52f84ef051e1fe415c428f89de05c43e784f303110a1e40b8615049a1f0c5b2426d8026408a126c9dd113e07da102c7132925077e2f685f30bca0814537419f82aa067a0cec0cd01f21ae42a2888f033a11d40ef42398fb61f8c366423582aa149a119cd65201d081e93390f71dba3d8a0dec1550c5105fe3b6823882c71b4c0b141799efe0b5408a97171e1d01be4ee85a1142901363e48f78803301cc3b79492802b09e44bf84da8027021c0aa808102fe36640c1833b04b60e544128335068201340098019002a1b446ec94932a3213dc31682ff10e2307a00ad2eb017e0a1435e801500de51140bc8b850aaa30620bccd453092044415d8f8914d22edc79b406f817e13dc0378d45309206f479181e280df2e147668c2c80330a1419d8335068208d41038bc08027021c0aa833b072a02fc0c1825b050a209419a834100320934303801325e23abc103806f2f12301a037c3f51c7630ac61683770e1d004e19d8013010e02040bf8395009a00641268341066a2094142825b030608cc4ee801502f24bb4ab281291aaa4d443cd937d10da1ab41ef806e82f338ec5308b93170a1d5420682431eb90066043817f03060cec009825b050a0e5419a83410102277453794150da24bb42e7821b0032391454a84b1029605e4488424d8676021c0aa8081072a060c12d8285066a0d041368015049a1a04ab28e3b160a29845b58403170909b619a88251d0e1b52126c015049a2d5c96a424d9726078c4168b94846717ac2f185f3046a22749768015262e1bd2026c08704b60a1441283410b1a635c02640878b9e07d419d825b104a0cd41a080871782524c11984dd1eda1abc36a423383ea0cec1a08087050a0cd41ca825b0026020410d82331782524c040821b1d8608d46f481871d3a625c51887f92da6135457b8401118908ce10081711eda2a5474e408781020d0419a833b04b6086c0fa839504662a5404382011029)) (q (ReplayFast.packedGroup 6 0x347b189350069003601a80170cee183401b81191fca05448df8247043a21fc4439305108a0954004808f001a482c69c80fd00f1003600b80370c1a05448df8247043a21fc98293f301ae19dc12886a504aa0254047800f0012221446588a325fa237401a81191fca012c72882c70f1a00348be812902c606ec2ec823121ee0514138806d2752138492441bba37e00dc3068247043a22144a7887f25fa012c43c81bb24ce00844d3926a837712cc30e90f700da49220b1c2f925d6058a006c2c704aa0254006800904a2354c14d829d05fa1b8c1b0827082c746fc01b860d048e0874442894f040649aa0a8c035023206f47f24119806e005c30695fd260a21fc775821d24ce091c01091bf023249aa06bc037006a005c06b8247049646fc933802124d606f47f295fd260a21fc08cc9430371035e01b8035002e19dc306821d08fe482443f8449260a57f412a8fe5011e035c144805a81af40dc5f0920b0f66499201ac0170cee1834840804101ae3d8c01a91bf0592088443f930504aa00344874035a102046493380d71ec6092c7758887108a005c33b887f260a0954004803524c5046600b802124d60b544b8888511960e540a8920a81af420402080170c1a04641ca920b059e088444288cb01ae008493581518f5e0de206bc017008218341ca920b059e088443f93052bfa3f9433b825104d6095400680d730c23b7c0f84119a102010400b86770c1a46fc164822110fe4c14afe82551fca003404781190042499c12496b503624be208cc9dd008e420402091bf0592088443f88a325fa49ac0e982c524c245f409a802f00c6018487b823d06a60be49a8871b05ed005e1a180171fca04640b181bb237e05440e992610df24dc4b05813505ee084c123823d04923d8c87b9267008e0c44187862f00ca123c7cd95611472072a109c2f924d642044b88885117246fc165832b24d606fe0df91be83a749ac9f6908082a3058c93581bb237e0b2c08c83430cee1834728812903a65594b0582b105be407436b920b068e1ebc10288010e9621fc441935b02a21a4a102c247047a09247b190f728fe499a0e9c1190252005c7f2804b037646fc10981d3048e08f47b190f700c20c3c2ef802e83a70be40e942038f5e46fc9359263059627320e9c16324d606ec8df82cb1002221445c92630eb20caa0ddc0171fca06f4840816324d604641a181bb24c24dc4197960a837725c4442894f268e06e20b1c11906861bbc0b191bf05ba0cd4155416382320d0c42a908100820084933860d05922954443886702c6074c0dd926509e2567c93041d382320d0c42a90810042499c52a888710ce0b24002416386862154840802124ce0924164920b120a0b842d78135071a49840d89774823345f41a2920b023242040b1802124ce0e548df82491415058e8be81192102010430682c1044222144a780171fca0d149058349068619dc728926b0dba26a493281d9036e0c7417981630719046600b8fe5068a482c08c8037126a3d8a0dfc75924c5046600b8fe5068a482c1a1860d072a46fc15a8221110a253c08c926b0dba1c3493141638c1a088443f87a5071203dc82289fd02a3454c1024119872a46fc0e9802105d6499c040838d126a09249d18163083a14641019262802f0d0c33b803d01220464935802124ce005c8df8249308221fc44293051172094c13581bf10aa45f415a8150838f045c97c415182a21d749314151a4ce0924193815105f20becb1690f6837f0d0c08c926b0042499c00b91bf04926104443884f045642041648091037e1f3411b867710fe4c14129826b071a0b848be81c705f20bec14b90f72c5a0e8c92441c7a2fa46fc010926704921edc0e34237870e2dfa115c11924d600849338017237e0924c208885119602bc1a1920b068a0b1c328917d10aa42044dd902306fa1a3c02d4017823249ac0578343072a482c1a2917d05ba2154b7a9081002e007c293855a838f13c493041bf807a02bc93282ff268504661a18119210206fc8be8129038e0b6c15785ed0bca06e437e836f05a21ebc604839b1139071e0df917d0232420401e83430cee183472891bf059608849e88885110609ac4a7935b038e482c1a387af0d261a942ea82058e9e1d4c3ab857e838f04a416f82af2aca1b5c2f286f30dee071ca0b41f7a4c623bc7b141c7838e14fc30b89f2838f46fc53c9266837f024401e86770c1a0b0c54286dd04424f44905887f111209ac4518395237e06fc80e926110ea0e9c419829f0c32013c48690f6837f0b0c08c9081007a1834110888326b626942799264836f0e548df41198c1a19dc01e809105aa4f440df826b036e482c4b8888511720d0c08c917d26e20b648df92630eb2071a08cc9711112221c43f82d502721bf414681190e5e27f208cc2d51146046498882f90dba20d443a822b009e186411d90f6838f0d0c8be960b05b20be419491be837f4fb493041b792e2221446582d50f5e06dc1be41b9872a482a0d7c85522f90546924926707e205420d6ceb92ada4f6a0c9c8050c8e0a0a0b0ccdb05920ad4829415393ba03e43818cbe8287012404680610102352c2f4815513ba050c1c1881b018e16243ca828b0f9e13d4506826711c5050e0c19418818f17a42db8d4b035d02ce040815502fa366437e80490306277427b84f527c2) (q (ReplayFast.packedGroup 6 0x402a103d00b13b209249d88fc8814f0c2c05380e6840b1a84a12420390b6001a0fbc15d031107d61598ea113ca396c0e9c1290fa107466fa83aa81d303a416382cf0125071e1bb86e083872774012801f16b505063088140837f32c48a540f78f5e03da0ddc23d1e5106e69478b11221906de10e81c3192106be010900e80471b2c01141938c8e192c5c941278226049a0b2c7b10f8d058e1ca825e82a3335cb5a412d872a268a08ccf0f0496427a06bd4b325810256096919b13aa448203cc2f1072a22da036cedb0042002a025d14b04963cc2021c6d10da60d5201acf0f047e40aa00bcd1f236100365cf91ea80173dfc12391ec8013209483f86d48007000c89f800d24ce012c004824b049261847b191bf04e60bc4af0812b03060cdc19783050826268c65e40098016391c0048003227e50341a8917d00f206da004d26900163f94c208887109e21fc97e804b00b600341d69267000644fc9058017210226ec1fe925519622384a06826b21ee0d0c98386c100121a3c24b4017a4d2002c7f2806d237e005c01a917d00f24954021862480f349a40058fe5308221fc97e800d24ce000c89f8cb111c209ac87b861f1bad00d601a82e316fd005e036926900163f94c208885129e003463d801680db482c01a926900163f94c208885129e0034933806d05b60ba48be926b0f5e1b74301926280db2dfc01ad26900163f94c20887f25fa0034933803524160b1c16782d1057646fc840926b22fa1bbc976887705f243dcabc81831ec500d601a9081059206da01ac395237e0b2c15a8035035e49aa005c003227e002c1598079241609848be82c1056a01b203cc2c7059e01b68df81bd2101002e934800d012a3d8c01b80d70016000c89f8095001a499c7b1938710fe4bf4036868700f20e547b18037001a0eb48df8c7b0a31035e001913f012a00349338f63270e21fc97e806d0d0e01e4442894f013e49a493284771d12420406b926b13da26a48df86dd22fa0b6413040d7800644fc04f8095001a499c7b1938710fe4bf4036868700f211dc7449081001a499c06b85af265645f206bc04b0a8649a203cd269241602547b1803724aa01e4b13926480f349a492a867524160254006807901ae1124347811902a21ca420e840917f10546905926924aa19d406b80790d1e025400692671ec64e1c442894f02a104669348095001a499c7b19387110a253c03c804b0fee04640a8d26b001a499c2ea875524c50466392841d0325035e9348095001a499c7b1938711064d6c01b93d324d6002e27b90810812002a036c00d000644fc720892d00d90256001913f013e003493382110226011c3da96ff024e06c484080952416035c23b81d108fa00bc08b8da081af49a400683ad000644fc23a940d24ca0d0c3d986c0812b000c89f8113024e42043da81b1013e011c00683ad04221c6c0e3802e80f3012c02d406d84d6081a025c285001a499c0368f6304961af4001913f1962209402590830da901b614286bd001a000c89f8cb1104a1b548418e2730c2012e93492550cea3f9449b8438806b000c89f82c7056a482c1a8917c801b49a401a91bf000644fc006807921ee08f4010926b0596012c03686d70dba1b6c8be9261026a2004442894f12de1ebc3d6920b24ca0d4413081d905620ccc06e407985e22422036c02124d600d48df82cb001a1d34036874b039a0812036c003227e027c01a91bf004249ac3d787ad241649940ec96b503ed012e025805b24d200849358035237e0b2c006874d1fca270c03687af0f561e9c9059573004249ac01a91bf059651bc43f93090c7a000c89f8e510dba1b648be857f06a21a8ca06969524a901b6934802124d600d48df82cb1fca51bc442894f12de0032025c00d006a000c89f80070cca0a2402b885b0f6a049c2554035801a003e1ca8908801b0084935863d000644fc934800d00e202040079263006a46fc39193c9009619bc208839508ce0e9490587af00b6315c56b82451885012e006802124d6003c9318035237e00840c181f4806b000c89f82cb0eb208f460382a321ed003e5c9802124d606fc0069269004249ac001913f0e460e5490587af08ce2e52006c02124d618447b18037001e17ac30c862d0c5e610c87b90d1001a09ac0b24017a4d649a490587af05a21752007c00f0da21b4c00b8007050a49a4010926b001a0e542f1920b113a1ebc5ca40179ec6000c89f824721a222fc8df400f800644fc33485e3219a43447b18003227e19a42f190cd21ee49a4010926b001a09ac0078053006e184410e8165110a17644a789a70371003e33485e3001a09ac7b18003227e433487b8053004249ac8df821f24c621fc97e822f0bb223ba006c003227e32c47208e46800749a433b8017006a00347b1800f2416012c089806d237e0b1c03c926b0042499c1248799043221fc982825527e6000c047925512a649943d9897906f611240d8982280f319dc30687af00f24c1412a8003011e0884442888311964d6c1bd93d3036211244cf40798f5e231c4af837b27a606c422481ca80db00347b181830069012e007920b006a005c3068fe5138657f4542930522fa21fc10e946f28e60b1c93591bf004221dcc30400f801a3d8c01a80170c1a003c7f289c32bfa4c1443f821d28de060c8df82490596499c010926a801f) (ReplayFast.packedGroup 6 0x4f245c7882707d63b6a08ac285022a00d208cc0471355045631e81150232004c76d4119822a000c52d888711b257cc31e8408822b18f405780710202000c35e8a5b110220bc4548289155a2df441281072732214c6ee8b888203209436a83eb002622da07bc9dd07dd035e0098095851220f2025c19b1d41010e0aa817d0bbe55f201ac0030017006403c82850086002c01a8edb2a3e035c08c8b1108de0fc4c2b82cf02c500d600c89c90016010c03c92c121423df42028d4f05920b3c8f583952451002e01a8095001500d6005804300f20a1400c804b01ee11bcba38101162200d207bd74b16224f52025c0790032272453b400b804201e40058018808701e400c804300960084005cf7f0df6002c20192b880174b1403e80f730ae06bc005404b80f2001c0218079050a006420486130d7a04540bc86212a3e035c43b8531176e236c025888905e2097c327918b23320c5479d404380f2001c0218079050a006420486bd022a05e406b846f1d6e058a0bcc6130d7a5a8c03e888125820b9494741158c260ee4588951f2d4601f444092c11afe06e2021c03900f2006404a804308de29da021d37f0dfa061404a81b707ca29bc16882c3022a010c4ed90c680870acc03c80192e2e04a418480431d1627249144115856601e408a81791eaa04a41848042836f01e41428b1110e102560c286fd0c26006401e8079050a1af40db83b3306e615c75b88d505864d6c0ff9415060a45bc178809483ff4f549b281af06e506de0c28079003211bc7fd81b727aa36aa0dbc2ff08920a140cc830d194a14fa0c2c00700f30a2403c802100ae000c0c283e514de06dc0ff8183009216dc9bf82b313ca57ec72d41ff836e000c9bf8079051206141f285e900420acc75087e52c3a362c3c0853e836f0a2403c818507ca015cc6b8d4b1386000c0108019089211bc7fd82ff0df6110cb3284450d5a6264958853900920ffc16a8294830b01e4010818503fe06dc37d82d1072a1e3a0ffd517000506de03c800300424eec4e183b311aa4d6c0c286bd036e4b149b281af229906de03c800300424eec4e183b311aa4d6c0c282d5035e060c35e90a126ca40e20d7c3950fca028c722418580f2270c00180210d7a06bc0c291eb23da61fc75b87091f8a397c8d886770566279436886d3225a0d446a3418580f2000c14294c700ae06143ac82cb1726615c11e8822835f000c0928185059619e4c2b418580f2000c14294c700421bec7da910e80f3004c03c83f107ca388c21e4079850a1af400c80790006184c23786ed30fe092452d8881105e06ba03cc285030a000cc1b985700f222dc1598e5b07d6530c4eb84cf1781061635e8019007a061400141afacc20d2c0dc41858c260ecc46d88d511124d6c0c29365258247ac1248ee8830b452c790912c81ef1af49628f7f1b46453201cc057001e001a00cc0f7201e08447f28039035e3f240c280190d7a3f9452d8881105e17443ae9006835f006431e81850d7a3f9452d8881105e22a47fa8613035e3becbaf84bb212a3eaa0d7c18500321af47f28a5b110220bc4548ff50c7a060c80382071f3106160db8fd701ee403c7f28219035e401c77d900b049210047e48183030906de1b781b7035e07fc80541af81ee06ba0dbc0f7201e08447f28dab00723f9207bc01913861bf407b8efb04260acc16582d1168e08cc7e48fd702521e0410e88db1112010c8a281b6843b03dc77d821d1fc9084e07b8efb1fca084c44388d9043b57e480342139fca184c4e1822081ef006480686bd1386084c7eb82d101ed084e10983951f91084e8038fe505960874109900a843b08747cc8049200e1d641658fe50032015c2478c071fea0b7c1f48a331f7908768038759063a3f9400c83072016015c5c98add050a531a07bd47301ee22142ee89628427092476941ff849227d200cc081003100e6200900680330a2c7f289c3200e00647fa83e92be6236c42381ff00723bec10c964680733f9401c8f99200e00647fa83e910ca3ef40ff86ef2be6236c44486131386084c7e480b905ba087420989d92d26087e04085e8842707fc01c8f99200e3f9400c8ff507d2370c124821083ff3f9480380191fea0fa401c8f991006403a01cd0071fca00647fa83e9007207fc8078ee71a9e084c7e441ff807200640ff8021043d07fe13580191fea08bc0ff403984d600647fa81ff0072086477d822f80920184046822b8042104a10cc071048e451405c8fc88073401c7f280191fea0fa480795f311b6222410c8efb0072001a10ccfe5200e00647fa83e9201e57cc46d88bb04d607fc0248061030602347e48e090eb20b2c17c832883ff401c7d581ff047e2b740c18efa83ff3f941f48218803307fc00381ff1f92401c7f280630032402c12483070eba3e640c5c049011a2e4c38e88210d6a05f40138275031500660ff8fc904d626d47f2862d2d7a006c208849f0d7211242188019201e0b2c7408add0cde0734a3f42079fca402c2008dab10ca081c7de41ff83fe0d04803831d1fca060c4fa8f99059e545c1f284010cde402a0ffc341200e3f9477d84030c2612ec7d58639276207fc8a290bb0466545a10fcfe507e23fd44e18efb2c8e211c46d95f284335b1443e888c83ff07fc7f24185830a3e6201ccfe500724034a3989ee84270b444f742118042)))) (q (q (ReplayFast.packedGroup 6 0x17a472140658d86016a01fc2f908150026032800908de30da004c46f007e612438486750cee3d4c79680ab001101962378065006d0156237803700aa019606c8e8c80ab02bc237803f309211ec384867711c23cb201bd227241e01547ed846300ca01ecc2b8037236a0554067403780ca055402a8fdb244e01940d88037241e184c03d8993012244ec23198570566044c6378ec324861bbc04b4065a44e483c02a8fdb08c6019403d985680cb489c90780551fb6118c0328113248602fc0ba89bd2482184c04082b3019e3b0c8da86ef1332234446a84f1246e3ff498288dd26124d6c91880a1020644ea050c0551fb600dc040848b21de3ad490c8063012e1fd42418495032d025e666835d1fcd01ee7fe922680cb489c01b920f00aa3f6c2318ffd30ae060c080405580aa010c01b4055806e020408c920f244e05d4401924300ca46d4920846130ae0794159805501a617da02ac03701020464913920f008a49049ec88d111ba1184c2b82b3246e079489d80552432104c4e281f124623ad4877405580ca46d4920867700aa00dc90780810232079403d9227008a4f644688cd7008e184c0658063276200bc87781352462174c91083cb1966025c113822909ad01ee4d8803680cb00dc90780810232489c067985708c2490202ac037010204649078a5b110e2364022922727b2490201bd2410c1a3d64913920f309211844bd983711a2236c46a92d5260a2374984888926b6373403d913b0cee275475e87a500aa00dc25b8a6a806f489c9078f5908563f6c96a8e6530923e1c91080a100ca486420b83c90c3200dc7618113060a5a6c921801f09b900de0508037244e02040aa899f12a648f4a95817e80cb4b5473293b10c723b0c03289fa80ab01543c18639243101eec24920f244e1184c1b92d5006e020498740379eb200dc91386bd24821834907984908c225ecc1b88db11aa4b549ad870926ca19cc89d892d00f63f6a089d74702e9040615991b50596490ca0c80b28087044c02140d3a8b2178c343876b265a16ac4d780d4812b233c0864017802e01e404a4017812a11240698107002d034e0aa83a92a4e155a04ac3a913ba0254a94814501a6209414290230716160c09d8101039e27a2069c10701a505164128583034d034e069902310b62ae2069c09501a605141d48557050a12920a2c1550512298c41482890bd20ea415482af02de2334412853c81a7167c00b4095812a05544ee81f681331eec0744095a7920a2404a804701a6026404d886f022b129c0054095850a05541d493c9051227740388beb186a2b2c5fd80e1041a0454253885f1a52273c0448095152e149c61c8c310ace0dbc3b8852b0ec630ea08ac289159608340858857127e408c1c58c3b29e6159c55c41078cca3932080c15503ed01e62248078812b055404281d080f30a2403996ff30fd01b642485b11aa101361428262806b0d442c04017a79200d43568017008e0ebc313401780ae005a01ad7730015005e9e4881d00164e64bb9400d87360cec19a8aaa80170a240808021022a002c0268079006a02bc00b80131cb60034561804705ee07543638d3b06e9005e005856700f2051410694f3127e215c0268115020e01c4009800d802e01b43d7800c80f30134005856702e6051401a80af05122b5c142890917e6261453f404d8202002c2b38173028a0a241428395009a2b5c5f980e1030a0e542b380af129626143328094809b000c005839502f20dbc2b381450512013403c80af03b202fcbf781c505922b1c1bf8ac280f30e540c2404d8016159c0a2880d072a0834a79893f10ae0614142800b0ace051414480af1946252c4f180db10dd002e00980030016408c026810100420a2403c8ea102c603541c583a91811058e0808021000601e47508e6080f30a2469c8711206d013608080210512058c0b2804d00f2140c1c28dfa82cb040401084a902c7059428d41158006040401081630b72004c811811501ba05e41d481551bfa2dfa08ac1151726058c4088289155a0a145be80e103322e1c0b382ff033702bc4a5419982020a2400990230da600842408477014234e4750800716fe62f4b5a4163828a52c45c741158202199401cc00f0072025604a800682030a1408a92c1002647a408081990336058c08a92c10d7a59a49048439058e0b247bd8019244e24d484f419b822a4b0423580028333045495d81450b7247a408080dd20460ea40eb8b7f0592427a0b9c817028a16e408a89dd02e6386c95d86d5077e1aac4e98aaf00261dc408080dc82e7205c14489dd00421b4403782850d02004c0b981990cb6198450c8d35191e000c1c481790aae098c6df86891946002a0ccc289028a2fa46158ac900062044070894b015e002a0b9c02100261a0403786d1102e19940b982a10712069c4f28bf882c719d433b81bf253d05160b1801327922e3c0018199020201bc0a28c2723ce05e469a410182023b6a0ccc6fd0042040403641638026058c01093c918ae000c0a291eb23da1ebc8d891e702f3011400591eb05121af465196bf23ad05169e48b8f00060a145f786d10042209414481791e3e2e7c1118199297e07d461e8c03028a62f420f84552dde11ec61a4179a7922e3c1428079298e02543328c5506460c946088c03204612444984163904a045436a801323d2) (q (ReplayFast.packedGroup 6 0x22a086c003021a434c8e48fc330fe4f2409383e5082246ec1d2815f094e46f44aa89f0824f4f240ec8231030a2554243410d84e60bc40f54065800e04340328003238e4724361840718510436032800327921814228822280cb000c0868065279203bc25340658006472403291c6821b11248e4812708a204347e18281224e04ac20942818006471c36189d512be4c14b35826b1dbd04360308003238e1b0c224810d224e010c4ea89691112024c02089711162472c15982c10f7e4562093d1c72392112433d80030d860f9409380932e92220c440935b105e4c5434a412787ca000c2348fc30d86049c89389d50cee283c4b094e504d620bc8dd834b1622434a13ec26b06860712104d0d5048247720eec2d5012506b622e8488818359ac060889482ef59ac4048a1b01c225dc104886082b324c49c680c900920614046815912b228740bb86f3138d024612590fa80ff077431686350efd00ce33b8091006601fc287883f10864c1443c80bd05321f120cdc1ad083e066c23c427781aa006212fcc0304be0402007c71f1a66003c768412d895a04b20c6c0b9003606320b7c16f0fb9051e066814684e3055425540d182aa0342134c0132e71016602c8f8c80031cd4000420f8bca083a133ca871131098e0d38d2c810f0554043420b8416082407e4261899616a42a4425f8996016a12cc39904f61f420edc3cd0c6107060e081ef1295041e08381da84ab0084005801b04b20954159961d04b71d0476b425984b2002c208973884ab0954001425980063a8412ac00b1cc2006a101c39301c214ca0cbcf9b033101b60b8866101de0a1481193a3031201b404284111d2a55841018196849b5a24152823281df0954126825b1bea4edc20880ee84ab093412d818c849b1ab4126839507a2001a0f3c02103cd093612d9022848f11ec4458e1084770aec8234237980650d45f341bf837e08c2119c9dd211502060409712812f277404080968463020442f406d810201b2117c081212d08b64ee856084530204b9b416d93ba05b2113c9dd154d088e0408bb88437020410d411d93ba047210ec0810525051e4ee814682af27740ab421993ba23fa109c9dd11c908464ee87bc840f020420a41038102040a101c9dd142d07fe040869e81a3020406841f993ba07e20fbc9dd139507c604084cc83cb277466441df93ba1c020ecc08106b1020e4ee808283af27742fe41d58102171a0e8c0810b6102de04080b6839f277442e41c593ba137a0e1c08105a506fe04084b88377020468541b9810237420dbc0810a5906be0408d98834f27746e5419981025bba0cbc9dd1b8d06160408d4a82ff27747054179810212c20b9c0811a75059e040970482cb02044dc4163810237b20a7c9dd029d0576040967682b302042db41458102625a09ec081313104d60409720826727740ae411b8102562208cc9dd09a5044e040932081ab020406a40fb810203ea017c9dd005d04060408ac281fb020456840f781022b52079c081158903660408ac681a7020456440c781022aa205dc009049600da055cb8f01e62e1a053c2d52395028e3bd80210efd01be78b802130b206ec7a7405593ba1ce47168ec6807f00fc0ba8055006e484418391b680ab00dc04086072422011420083b511a2234c97e882f00aa43c496d861f0696353c35e82b305820a2c8bb826b045a4d4202ad211008a0ed446d8889017645dc1608dcc807f05d401b8009246601543039211008a10041da88d111a6228c4178037242210043038081245200fc87892db0696353c35e82c127920a2c8bb849301f217dc65f403fa422020401f921b08261d442f4895b22ed00fe9d892f1007e45da02ac175006e48cc08d91b70c0e092468c400980123d447aa8f5b08c2117c7a180b91eba01540378f3505864dfa037c0091ea23d547ad846108be3d0c05c8f5d2e8e05d477a861300de234446d88d5260a21449ad80a31e5a202407e810280df3d447ad89991de901560048f511eaa3d6c22f8f4301723d742309747037a05d2004cf5b1eaa3d44022803702663c6423086c3309201bc3848673125a3bd402a800880df00dc7aa8f2d1ea261240228f5b0d8619dc230870880af0e84a118530809b09cc186832f073609f4c2f80a6807b013401e802102b1013601e80211c36205c01e87c30f9a2774055403d807a0a14340881700263b14026862f14be17ba026c01320460134a3885cf007a002c368806f0d02032c40b87a50512277435e8007057a015c50c9385018e351ca1f855730fe10943a187a91af623549ad8697240e0b0c8b440c78026173c4988189034e155c0b882b70b76049202bc9dd03be12c45fc85e931320abc02482b6809b00f40658057034900f600990231d8a51c42e782850d02205c14480070efa01340698049007a297c063403d800e01244ee84df070a1df406588170f4a1af49cc81c3023a1f742ab80d90a96361c2de8f4d007a5afc22e845104d1036614490970015034e009877d0d02001ca3885cf102e37d4498859325fe069c15b80d90112034a06cc2890435034e0038817051216dc9cc89d7019f1aacbe840cb81960a24b8940cb819e032c1ca87d6819f033c06582030fad033e4ee8e83270a032e01080f6815738c409e40a182de005c67840978b3e52a43228a0480f71bbc04083352ff6) (ReplayFast.packedGroup 6 0xcd4426821a811f003c041810100b6300c2c78a831442165460480af0b7615d41308bfb01b6023a007c0830362300c00789090682041c6048de32e56025c2ba8bfa8107300c05f91130aee15b46008bfb018e206c0418c0714be1bf4080805b1806029c3af40c79036297c39380830b7607e453e40a7886e016a007c00f071602fa04fc0e31026066a047c1a71f35020e38f8af0802f005c003407387e608640e785f30105011648a892703d901069e4815e80333b740298d96800b005c1f28005062e00643ac875d2a2e4a0a00cc317003209243ab8d4f24f5006618b8018800b005c18b877d07ca00140a48019aa2e49da002c005002e0c5c3be83e50292545c8434005802e0f9402083170efa301c17981410442545c43f88872612219c49180052b3e4dd429a81b1022e14140a4928124de1be46b88a390a72405c06a925d035a3fb200bc01907ca005c038809300e60b54022805880e7545c032404585661efc0b0401987ca006402280652be6236c444801701263e8c46a935b11a24c143098073011709549e4808a80e73f3c474803728de040c1cc82b31f0600d489a4045808e011404f81f702250116023801900ca0f94af988db1112005c0498fa3008a04d438d80171bea00c4498802725fe0634052801b004226ca022cdc5006e0084641401980b601941f295f311b6222400b80931f461b0c00c803da36201cc5da81b330fd0066361863d007a0904038806507ca57cc46d885111a24c1445b841300c204ac7048b11225a09ac33b825302ee023c00c81df2d6900f603283e51b55005e024806507ca02140be80172be6496c6d5951711a24c1401e9207058645a4660811d02c6023c2ef91df032644dc7e884eb0cfa27fc13e8252807b0f9403280172be62344984817d09ea47cc08e816309ee477c89b845323fd005e032860b02fa05540428049024a0f9402295f311ae248492d83bd023a058c2ef8fc71e9a615cc1b8709002e029c0c9877d029614d429b8505007a13e423c8b4f2ae211b201ec5b90f4a023c09c80710ace13cc063811f0b4a00f44818b5c823f0ddc2dc880b0b0e10cc11786e1189d031e063811f1bc9064e23d801a8297192450840a782fa021402483bd0bbe019408e8fc7008a058c7a6801707ca60dc047925b2be623444859309260a055427a84f71e66006c05f80a7041e052c07382111c4a07141359301225644cc88e8cef225d052e3d2814b00921e440c98bc0814f029c10485730859064e0be808500920ef42ef811d1e66006c0b183f3039205b20c8c4cb101e09143ae85be831b104c7048fd482f759ac0bcd34b0a61058e042884081c30e1c06440518996204c691893f12d6215c49c88bd275225140ca856d041a1a9428580e1040625dc9ee89f9129a53c4aef96d900a2187c3008032803f064c02d400b8016007a045c00b0115057e005825e825b002c096414d801606320a1c00b185104de0058142824f002c09b401b8016006a091c00b0505016e005805a8243002c0ff411b80161fda08ac00b03b10436005819081ff002c0ea40ef8016150a066c00b094502de0058ed8814b002c30740a1801634aa043c00b02c501e6005861a80db002c679406380164f0a01ec00b023500e6005866e8063002c367402f80160b5a00bc60b26be0eda009c2bb00d1002e0098007005e002c00b88250daa1aa40778087006207ec1234031805e002c043847b002e209436a86ab050a03bc04280630919005e00b802f0016021c23d80ef1c6e01b4412828504da008436881a5023a02dc0be84fe802f079c005c0170026029400586d10b9e00bc04380070192061410f817908f610bc0d5835b02b623ac5eb402d83a2333200bc013002e09b4412803d050a001c4ac8a29009224c200bc01304da00e42e7802f08921af40168121030a005c01884eb13ee2a540bd855700ca011403c96711b9e19cc3d2838d104a247ca0140318b9e088c005402d80260284003803931ae173c0c282850da209940058179044604f4018804911d61fb425080db005a033419280fb98aa131c07b40cd819a301a016c00b005e112435e802d07ce44a45d191d48143004c01c85cf007a03ec71f80a118562e145fc8c27185a02fc54a83252f6d03ee01c8a6f007a51b4009828531b62e146068be9044a155c87140cd980628040804039801600e440e80cc81af2ef47f5402b8056115c88140d39f523ec422a8fa6805f002c01780ef2792033e11881bf01a6130461340cb84860022043c1210196035a00bc087002d032e42c826d019e004c065812100da196c3308017008e1b4401086d32d6a044c012809d008624c413f843b0719033e0908013002e03bcb5a809d0136209436a92ff019d029641293c927320292066d3c9273205e2062c44f0496090478e84551e3502960bc800a80c7029407d402fa792045200fc4ad01fe0314066859f003e00bc003812300c608ac281401f81fe167c00f814d1ad6008425680ff043a374c78a895c814f0d9cc1b40798d7a0e7c27596bf041101960328007005b000c01693c9011500b68e4802d224e19dc010874723961af403c86d10da61a544af8969260a22244b8809300863f0ca00946f06860acc6a387a881171b3c0ec81630822563a016c00300420434021804702ce00ec049848f002e029c1d28599005a))) (q (ReplayFast.packedGroup 6 0x2140ab406bab1e021a033c1e12ac90106c6781cd007100ee9e4801f80760104033801f00b602fc5c7820b0a41007e020801f07ca00e40358073019200dc19d8183001e3b0c03d85d680e70f940338041003e00e41ca811523d101ae02d83e50082007c01d8067007201ac03b84c91ef501ae02d80bf0416148407e406788be0c7401d804107ca061410f8067027204dc08c80630142063c0fe80c906de01cc111815b001e06a4190806b123a2c6c2bc8a3680e70c7401c8325254225b4007406787ca04541f2821f00e20c7401d8041003e019c192800f28e2025c498896d06460c74029836f00b600c405f80f31822302c0da8a03012a09ac39587eb26e61e24a2a868d0dfe0812029c07300a5025e1bf80c8812b016c079875f1821019e1f2831d0076010400f8039012a145404b837f017e03740078067059242c204bc3e50191025618e83e5019200ec020803106de016c038801f04d602fc5c18899171e082c29784c517aa1cac3af893f0fc60b2c4b5834f27a21b2201dc041003e0f9401c8155022a016c018808f012a025c44c8b8f014e0914106852f0132087c5c4840f0ebe0c7435c83b90dfa048401d8052812f010404a83e5022a007c01c80af1ef602a40aa808f07ca045400f821f0156003c0628395066a025a062c00f011e016c7628f8318ae5bd40a540af87ca00e402080a9063a0c8c0ac8c1081530f9408a8099063a0c94070800e81330554047803107ca016c00f8521041a0364054821f013202ae19d91e88133016c290820d01b2003c47980f3066a05bc7c18259013102a602d8a57000e03cc19d88f3001d02560aa808f07ca016c00f803900e2295c053807701b203f4079832311e6003c19d80952b21029e0aa8a57011e0f9402d8115003e2e0c44c8b8f1702083429784c511e624fc007896b28e25644364813301dd025609980fe808300c40538b9301f60f9401c805b019a5e7462a80f702e2204c03b82452f26310407c83d725fe02a405f8919187201041ca896d03120254007972b027231740e38c4e8083033401c80c9006e0e6c19d8041001e0ddc62e40a982aa54341ca833b03d23b0c00740a78062016c0548b9318aa03dc40980a7106e0ee4ac78c408153315410680f6814f01dc47340459016130c347857b008901cec4d807281474f448a1409f801e00345bd8ec2803f1d3400f409d9c5a0ce4bbb409b85de4b7c007409785523b0a04ac8eb026e4e8a047c00d1051023616481748107050c22481c3037609da040c31703ba481a03fc2791ed901d62f085eb0c5e18cc31b816d147501ce17680e9001d01b617982b7001d0156030804918920152031c06100920156119808c80a3563c018404b800e018435a403b87320e1c00787d1056d00a60de8043000d008e4848038801b003404e81a12d6a07ec0d793f4801b003401180290b061fc4138836a8053008c0068007007600a41b54023801a001c039838106fe08a442d871b0076026c07385b312fe4bfc018802300420632011c00f056e00140528862801b008c0068151040206bc0c3400d804605440dc833b066a06f4007804b072a289443690830019012e19d833500e6014405c8bc11eda0e5419d800f037a008c0a895cb279206641b2841d025a0f841d2402380e601441c080df02aa159c025833b001e52bc19a839b012a420c02a85f90eea098c97f8ccd0dfa02e474e892f1d86018c5c980ef015605945c7805b0a5608340118bd880c73e240318123018a1924036405584ea00c2025c33b01be0e0468b87f10ff6150419f9369006203e4007815500aa021c0254055866a0152039c3411042160c003819900765024013803080ab5fec2cf815c80a7320c17b800e80a30e0c3cb808127bd011603a8975133a5272007d3c9001d01062ce8a8b0e4e075a019d3ff00423b42007cc03006620841a080e517fe011400780bf020e5434a738bf900fe04cc00d852902363702007c101008a3024601803312120dbc0848bfb01ca0d04410805b001e4f6c49f8857041a204c020800700e2042c9c780db03de2ff40518a3700e61ce402a81390e4226ca022c0330682278409795b900360fe2019c033008a3004603808f001e040402d804118060144041858b0236027ca528bfc80a300cc0228c01180e023c601810100b6003c9ed893f12d6204c02080bf16fe19247598bfd294a046c5fd820701aa162440d8795038211943e78139029900ce0228c01180e023c601810100b6003c9ed893f12d624e445e93a9041a27f4409804117ce08dc352894d29e24f744c380a91d7e02bc30f80530c8628841e38032808b301c601810100b6003c9ed893f12d627f402280bf012e2f9c75f8050812f301c02280bf1806040402d800f27b624fc4b58939124e01045bf86491d6608e45fe951512e5023e601810100b6003c9ed893f12d613645bf40459806040402d800f27b624ec4a88939124e08340208155010630243c3804506de0e04acd93fd17ee046c37e979f0b3e5cba022c083181205546038c030202016c00793db127e25ac49c808f11d62ffc2dd8731008a13445bf864909b21d7c08d86fd0b3e1402047c08302aa301c601810100b6003c9ed893f12d6010419a8b7f043623ec26c8eb3033e2f9c08d819d17f9020e2d08096801f159c041800f011e378c04bcec50716) (q (ReplayFast.packedGroup 6 0x92c047402d84ea030a015c02b047e0242015c00121cd009e03b824b16010056000800925aa36ac00a401b80023da411f90fc802f0004874401589764392006c3950017000400340039dee3da4b358f2e8003005c00a8183001602140448181000226c40a8824f03c9000600080150016000c00b8027001a02140448235003604440f18211072d006e001800f002a00040c180170016009c00680471d3a00841f2807102ea00fc160801a801b00840c180890dde0d04018893103d20034b0181311de203c407c8bc10ff208b4be84027802e0054000818300160f940018025801e008e6d584bc802f0e5400ac00b0006003c00b82c7059600540138043283202cc1f2800100e23f7c02c807d2425006e03e8fb6802b000c007800b00e2005c15a83e50002005400d8049010a05f40188b930046161427a82a7004a147c5c58b8f0a5636ac8c04025801e2e4c190805b02a650fc5d681b703222eba011c39902fa021449a8049025209640338cc1006a047407a82110159006e00a80030016005c4988556802b002c000874d00e60054042818b0061005600580730efa27840198003021a00c41c687bf06d9002e0058001012a006c02480030002008c0aa801513c21c74484838d12b2087c0188d8111c5006e000801b00472e141a0803a8037000c00780230f7e37d42c992ff003600049e4802b152a15aa011c003001e000418b80810126019416a89c91fa5006e000801b279200ac01288210006003c00087bf0efe008c04e82b5059260dc823402b8892000c007802b019e0b24167803c8057112406783fe8047000401140258006003c0008024804f0b1c0464025873e0c5c032401583060052001c15b0005007e01580d280070cec00f8017011600040018089010a00c46fa83e5056651c40bf80ef004a2e4c6a792790eba4a02001c01f000200c404483e505661124b2e93c902d615141338002804b009c6fb825d02d9007e9e4808b0002359c00f8b8480470e7c032401b807256ac1118254802b087c0c2804900360462006c275027e3332002c00d02e9000601182b3000200140c18395068209a400a807b019a3b0a00ac005072a0cd40c188df00450016011800504920acc0008241004a024c16082d50c7a087c064859303120e6401683eb0346260400a8075056d00b687187bf1265009631e821f030a012403181452eee13ac0a186c3116d0016000821f030a008c1598005004a012408c8063028a03240fe81a92fd2006c016823d008100b6032812522ce474c1618751240a13d48f8401b830a006c0108039016e38446ea813c804b000401182b3000a009404982cf05aa0b040169167004201a2016c065043e00b4093811504a900b601b92050e0e480cb7a825706864d3c89a40258002087c01182b3047a0b1c15a82c9062e05d40108399205e41441f582590345000601182b30002005c12482b50592009418b80210f7e4142012c00500460acc0008017049208f416382cb05920c9401282b5010a05f40168041023a019c42081930686114488b8faf269e42f2020c2b50b0a0084865402d87320f9415983eb05e200b40e9813b2246460c7df91a904d605ea016c3eb00421044a6393c900d607d2012c909283200dc0ba88fd0036043c879805508f500060118183066a0e540008025006e008446f402580460cd41ca834107360104000818307ca085410b82b3000a0b3c2eb80211d862314817841b215642cc26e855926a21bbcb018f6d076a0094853834311a24d3c46e903f1d6a09d41af9091005a12640ed40018682008c19a805b0c9230541c880f7072a0e6c02080050482060c0cf80bf1f5a18fc31e88c5063a0f9410a8217009631744058377008a4b6c4e885910d7e1a2c0b4800100ad012e07b805b00e2172c62a89192a3230e2020c183010a022415983eb0dbe5784a0f934904f217842f68ccd0bf21cb40a787c11d25008e028804100a6003c01183990676012c02f405180ba01060078023006209ac02982f100c20cec00280650492023c020805100064f24043402380a6003c19d800500da019412489832bc2008c1358273011f4a040518fec80db242402fc03b2a2d014e007833b000a014c484839d00761fcca0b802300be1142011c33b073a1fc4484801b0042008c052847b01360934372405f896a615a029c00f06760dfc029800500be12d445b985707ca4f2408a405f801e0cec1bf805300bb398400d4053800a0194228823d003643f47d3803108f609aca0693d12171011e02382cf2021011e11d8174801b0b048604005800a002c00b815113620e542cf884c8017502402e805f032e242400580cd066a0cec0c180232812017404f400ba812017402f819701910016002940900ba017c0cb831d01910016006831d008e01b40e588f702ce52bc0478005126200c40ae826f00a62414611838700162404007406d8062011c18e814702260214006804302e637d449892ff0319003618e809700e602940108029001a37d403689312149025e01c95ab022a010c12a409580762e12028c41100a1023e0aa808e80ef40bc11f8f1080e7001c0108411003601cc03b825b00d901de0078049010a05f4109847b126a177c66092de80e700846ea80330036198c039847b028e011c0898689044d01ce010801b00e601b40828ed680e7) (ReplayFast.packedGroup 5 0x5800506820e5400680010076004400380b90042003400782f5005200b40098003125e0022009c00101d608fc00f4007802200ec1ca80310006003400080351f12016c3068007003a0aec0de89b71a1e005a003c0110076001a008c395002200a40174011806209cc01d839504d60034000801501725a0c00c801d00264b9c00680b916d60e8400080cb00260af40018155066a02fcc67804f076a03b446d80b5016200446078291004d00661348001001e0cbcb91401580760e540018001004a005400e401798721924011401582aa0cd49788419183e4f240414009801a0004a8b80171e6e006c7868cd51031001ea8b802a800b009400480b90006001c00240098002001420497691709001e0688155001a004c0f881f2800b001405c8025001a12ba002c02500021fbc006803104d60e544848a5700123b0c01d8095003254b400240038002001c2248395000600a400a802f803a009619d800e803b003451280090172092c7614015872a00341a0833b0076003cc1b804680070e54018826b0892005401282b3067a0cbc01d8003017201e401698cf0bea4bc400e958f1c2100b60009683057a0034000985704423cdc00d80171e1a221436e896280070acc000968330aa0884c2b887f00564c140268002804b0004b418015072a00c41358449001a003c10b8025017209a40098b6b01960f9497383b3047e234446a83c3260a4d6c1398027058644f40819244804f00348bb80c1223d009600a83950682003c01a82bb042e00c422480010076008c20e80cc80470004b41800d23063cfc7df91a9076608fc46a90cb017a09cc8914015872a11240068341067600ec0078015017260dc5b54015872a0d0419d8095001e00ec22497690029008600980cb047e0f0a00ac00d008e3b0c6568008800b003400282cf140d00160068004801300340008009059e0aec7824013801a0b44009400d804a00540008027001a00bc003400d802a008c01380a5004a003c010800d005a00cc19a92ec806700042eb817505aa1a9a016c0010e160b440374023804a005401380a50042003401d800f0016008c19a9716804f0034484402586760054010800d2e190056018800d0002002c019800f0736005401a8025004e4bac6aa827b16ad009e00782cf0bae01fc01340258066003c0068015006a0b3c168800b006209ac0008305066e00b47c4802b004e035c01d8a69037a215433b838f068605e4128401580160e6c019800f30aa00c40068001066a242401d8037004a0554ab28d55017e1a0413d9141002900de19a86ef1c8500d600080ba804f000401340338676002a001c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39214 : (runProg 6 (evenMask 217) (s39214,get4 s39214 0) p39214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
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
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h76 h82 h84 h86 h88 h96 h98 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s39214 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3258 127),Z7012,(R u1 Z3 1)⟩,⟨(R u79 Z751 79),(R (R Z4262 u22 22) u86 86),Z7684,(R u79 Z751 79)⟩,⟨Z1832,(R (R Z5335 u22 22) u86 86),Z1832,Z1832⟩,⟨(R u49 Z2542 49),(R Z6424 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3489,(R (R Z7130 u98 98) u104 104),(R u76 Z172 76)⟩,⟨(R Z1181 u95 95),Z4648,(R (R Z7766 u98 98) u118 118),(R Z1181 u95 95)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),Z5553,(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2739 113),(R Z6595 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z366,Z3688,(R Z7363 u104 104),Z366⟩,⟨Z1364,Z4879,Z1364,Z1364⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5812,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z2969,(R Z6729 u118 118),Z2969,Z2969⟩⟩,⟨⟨(R u76 Z599 76),Z3847,(R (R Z7592 u98 98) u108 108),(R u76 Z599 76)⟩,⟨(R u96 Z1529 96),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2372,(R Z6096 u118 118),Z2372,Z2372⟩,⟨(R Z3123 u108 108),(R Z6875 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u127 (R u96 Z3297 96) 127),(R Z7036 u118 118),(R u65 Z26 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R Z4300 u22 22) u86 86),Z7709,(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1873,(R (R Z5374 u22 22) u86 86),Z1873,Z1873⟩,⟨(R u49 Z2606 49),Z6479,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3543,(R (R Z7156 u104 104) u118 118),(R u65 Z227 65)⟩,⟨(R Z1260 u17 17),(R (R Z4752 u22 22) u86 86),(R (R Z7801 u104 104) u118 118),(R Z1260 u17 17)⟩,⟨(R Z2028 u104 104),Z5622,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2811 63),Z6628,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3729,(R Z7416 u104 104),(R u1 Z426 1)⟩,⟨Z1398,(R Z5070 u84 84),Z1398,Z1398⟩,⟨(R Z2237 u108 108),Z5860,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u106 Z3005 106),(R Z6774 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z647 79),Z3880,(R Z7624 u108 108),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5229 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u106 Z2393 106),(R Z6151 u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3166 127),Z6919,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3352,Z7081,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z974 18),Z4400,(R Z7730 u118 118),(R u18 Z974 18)⟩,⟨Z1919,(R (R Z5395 u22 22) u86 86),Z1919,Z1919⟩,⟨Z2656,Z6524,Z2656,Z2656⟩⟩,⟨⟨Z275,Z3593,Z7321,Z275⟩,⟨(R u18 Z1296 18),(R Z4783 u84 84),(R (R Z7830 u104 104) u118 118),(R u18 Z1296 18)⟩,⟨Z2045,Z5762,Z2045,Z2045⟩,⟨Z2862,Z6663,Z2862,Z2862⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3762,(R (R Z7448 u98 98) u108 108),(R (R Z483 u12 12) u42 42)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5105,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2312,Z5988,Z2312,Z2312⟩,⟨(R u127 Z3056 127),Z6817,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z693,(R Z4122 u84 84),(R Z7646 u98 98),Z693⟩,⟨Z1784,(R Z5275 u84 84),Z1784,Z1784⟩,⟨Z2471,Z6260,Z2471,Z2471⟩,⟨Z3209,Z6970,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3413,Z7112,(R u65 Z117 65)⟩,⟨(R Z1070 u86 86),Z4574,(R (R Z7748 u98 98) u104 104),(R Z1070 u86 86)⟩,⟨Z1936,Z5422,Z1936,Z1936⟩,⟨Z2685,(R Z6556 u98 98),Z2685,Z2685⟩⟩,⟨⟨(R u15 Z308 15),Z3645,(R Z7341 u118 118),(R u15 Z308 15)⟩,⟨Z1321,Z4823,Z1321,Z1321⟩,⟨Z2109,Z5786,Z2109,Z2109⟩,⟨(R u49 Z2929 49),(R Z6696 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u106 Z505 106),Z3811,Z7572,(R u106 Z505 106)⟩,⟨Z1492,Z5168,Z1492,Z1492⟩,⟨Z2344,Z6027,Z2344,Z2344⟩,⟨Z3093,(R Z6840 u98 98),Z3093,Z3093⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z4192 u22 22) u84 84) u86 86),Z7666,(R Z721 u80 80)⟩,⟨Z1815,(R Z5308 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2525 113),Z6316,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3237 63),(R Z6992 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3265 63),(R Z7018 u104 104),(R u1 Z8 1)⟩,⟨(R u15 Z760 15),(R (R Z4274 u22 22) u86 86),(R Z7688 u98 98),(R u15 Z760 15)⟩,⟨Z1836,(R (R Z5339 u22 22) u86 86),Z1836,Z1836⟩,⟨(R u49 Z2546 49),Z6436,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3496,(R Z7136 u98 98),(R u76 Z182 76)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4688,Z7775,(R u96 (R u88 Z1228 88) 96)⟩,⟨Z1989,Z5560,Z1989,Z1989⟩,⟨(R Z2750 u118 118),(R Z6603 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z377 u24 24),Z3692,(R Z7379 u104 104),(R Z377 u24 24)⟩,⟨Z1371,Z4890,Z1371,Z1371⟩,⟨Z2192,Z5824,Z2192,Z2192⟩,⟨Z2987,Z6737,Z2987,Z2987⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z3858,Z7597,(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R u96 Z1539 96),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u106 Z2380 106),Z6120,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3128 63),(R Z6881 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3317,(R Z7058 u98 98),(R u65 Z30 65)⟩,⟨Z924,(R (R Z4308 u22 22) u86 86),(R (R Z7716 u104 104) u118 118),Z924⟩,⟨Z1893,(R (R Z5379 u22 22) u86 86),Z1893,Z1893⟩,⟨(R u113 Z2621 113),(R Z6488 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3564,(R Z7163 u108 108),(R u65 Z238 65)⟩,⟨Z1282,Z4766,(R (R Z7810 u108 108) u118 118),Z1282⟩,⟨Z2033,Z5663,Z2033,Z2033⟩,⟨(R u127 Z2834 127),(R (R Z6636 u104 104) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3735,Z7425,(R u65 Z440 65)⟩,⟨(R (R Z1417 u12 12) u32 32),(R (R Z5074 u22 22) u86 86),(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨Z2247,Z5869,Z2247,Z2247⟩,⟨(R u106 Z3010 106),Z6778,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z658 79),Z3885,(R Z7630 u118 118),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5237 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6160,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3186,Z6924,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3365,Z7098,(R u65 Z63 65)⟩,⟨(R u18 Z985 18),Z4420,(R (R Z7734 u98 98) u104 104),(R u18 Z985 18)⟩,⟨Z1924,(R (R Z5406 u22 22) u86 86),Z1924,Z1924⟩,⟨Z2665,(R Z6535 u98 98),Z2665,Z2665⟩⟩,⟨⟨Z286,Z3601,(R Z7327 u108 108),Z286⟩,⟨(R u18 Z1302 18),(R (R Z4789 u22 22) u86 86),(R Z7842 u118 118),(R u18 Z1302 18)⟩,⟨Z2049,Z5766,Z2049,Z2049⟩,⟨(R Z2882 u24 24),Z6671,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u76 Z488 76),Z3767,(R Z7470 u104 104),(R u76 Z488 76)⟩,⟨Z1465,Z5124,Z1465,Z1465⟩,⟨Z2318,Z5999,Z2318,Z2318⟩,⟨(R u127 Z3063 127),(R Z6824 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z697,(R (R Z4128 u22 22) u86 86),(R (R Z7650 u98 98) u118 118),Z697⟩,⟨Z1788,(R Z5281 u84 84),Z1788,Z1788⟩,⟨(R (R (R Z2502 u80 80) u104 104) u108 108),(R Z6276 u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108)⟩,⟨Z3216,(R Z6975 u104 104),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3420,(R Z7116 u118 118),(R u65 Z128 65)⟩,⟨Z1075,Z4592,(R (R (R Z7752 u98 98) u104 104) u118 118),Z1075⟩,⟨Z1940,Z5511,Z1940,Z1940⟩,⟨(R Z2695 u84 84),(R (R Z6564 u98 98) u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u15 Z320 15),Z3656,(R Z7346 u104 104),(R u15 Z320 15)⟩,⟨Z1330,Z4863,Z1330,Z1330⟩,⟨(R u106 Z2115 106),Z5792,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2940 113),(R Z6704 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3817,(R Z7576 u118 118),(R u15 Z531 15)⟩,⟨(R Z1496 u95 95),Z5180,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2350,Z6052,Z2350,Z2350⟩,⟨Z3099,(R (R Z6846 u98 98) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z728 15),(R Z4222 u84 84),(R Z7670 u104 104),(R u15 Z728 15)⟩,⟨Z1820,(R (R Z5317 u22 22) u86 86),Z1820,Z1820⟩,⟨(R u113 Z2529 113),Z6336,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3241 63),(R (R Z6996 u98 98) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R u63 Z3270 63),(R Z7025 u118 118),(R (R u1 Z18 1) u17 17)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4282 u22 22) u86 86),(R (R Z7695 u98 98) u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1854,(R (R Z5348 u22 22) u86 86),Z1854,Z1854⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6452,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3517,Z7142,(R u1 Z200 1)⟩,⟨Z1238,Z4700,(R Z7781 u104 104),Z1238⟩,⟨Z2002,Z5573,Z2002,Z2002⟩,⟨Z2774,(R Z6612 u108 108),Z2774,Z2774⟩⟩,⟨⟨(R u88 Z385 88),Z3703,(R Z7389 u108 108),(R u88 Z385 88)⟩,⟨Z1382,Z4898,Z1382,Z1382⟩,⟨Z2199,Z5832,Z2199,Z2199⟩,⟨(R Z2991 u42 42),Z6745,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z619 15),Z3863,Z7602,(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u106 Z2385 106),Z6128,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3151 127),Z6889,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨Z35,Z3322,Z7067,Z35⟩,⟨(R Z941 u17 17),Z4336,Z7720,(R Z941 u17 17)⟩,⟨Z1900,(R (R Z5384 u22 22) u86 86),Z1900,Z1900⟩,⟨(R u113 Z2632 113),Z6500,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z249,Z3577,Z7167,Z249⟩,⟨Z1287,(R Z4771 u84 84),(R (R Z7821 u104 104) u118 118),Z1287⟩,⟨Z2037,Z5683,Z2037,Z2037⟩,⟨(R u127 Z2846 127),(R Z6644 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3746,(R Z7429 u108 108),(R u65 Z449 65)⟩,⟨(R u76 Z1423 76),(R (R Z5079 u22 22) u86 86),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2263 u42 42),Z5910,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3024 63),(R Z6786 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z671,Z3996,(R Z7636 u104 104),Z671⟩,⟨(R Z1734 u42 42),(R Z5246 u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6167,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3196,(R Z6930 u118 118),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3380,Z7104,(R u1 Z90 1)⟩,⟨(R (R Z1045 u17 17) u22 22),Z4468,(R (R Z7739 u98 98) u118 118),(R (R Z1045 u17 17) u22 22)⟩,⟨Z1928,(R (R Z5411 u22 22) u86 86),Z1928,Z1928⟩,⟨Z2670,(R (R Z6541 u98 98) u104 104),Z2670,Z2670⟩⟩,⟨⟨Z295,Z3632,Z7332,Z295⟩,⟨(R u18 Z1306 18),(R (R Z4795 u22 22) u86 86),(R Z7852 u118 118),(R u18 Z1306 18)⟩,⟨Z2083,Z5777,Z2083,Z2083⟩,⟨(R u88 Z2892 88),(R Z6679 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u76 Z496 76),Z3791,(R Z7479 u108 108),(R u76 Z496 76)⟩,⟨Z1478,Z5153,Z1478,Z1478⟩,⟨Z2328,Z6008,Z2328,Z2328⟩,⟨Z3079,(R Z6829 u98 98),Z3079,Z3079⟩⟩,⟨⟨Z706,Z4156,(R Z7655 u108 108),Z706⟩,⟨Z1798,(R Z5288 u84 84),Z1798,Z1798⟩,⟨(R u49 Z2509 49),(R Z6288 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3225 u118 118),(R Z6980 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨Z141,Z3456,Z7120,Z141⟩,⟨(R Z1154 u24 24),Z4608,(R (R Z7757 u98 98) u118 118),(R Z1154 u24 24)⟩,⟨Z1944,Z5542,Z1944,Z1944⟩,⟨(R Z2699 u84 84),(R Z6575 u104 104),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u79 Z340 79),Z3666,(R Z7351 u118 118),(R u79 Z340 79)⟩,⟨Z1337,Z4868,Z1337,Z1337⟩,⟨(R u106 Z2168 106),Z5803,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2952 113),Z6715,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3829,(R Z7583 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1506,Z5186,Z1506,Z1506⟩,⟨Z2357,Z6068,Z2357,Z2357⟩,⟨Z3110,Z6853,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z734 15),(R Z4238 u84 84),Z7675,(R u15 Z734 15)⟩,⟨Z1824,(R (R Z5324 u22 22) u86 86),Z1824,Z1824⟩,⟨(R u113 Z2533 113),Z6348,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3248 127),(R Z7000 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3293 127),(R (R Z7029 u108 108) u118 118),(R u65 Z22 65)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R Z4294 u22 22) u86 86),Z7702,(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z5353 u22 22) u86 86),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2594,Z6464,Z2594,Z2594⟩⟩,⟨⟨Z218,Z3536,Z7151,Z218⟩,⟨Z1254,Z4712,Z7795,Z1254⟩,⟨Z2022,Z5611,Z2022,Z2022⟩,⟨(R Z2778 u22 22),Z6620,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z414 1),Z3721,Z7396,(R u1 Z414 1)⟩,⟨(R Z1392 u95 95),(R (R (R Z5057 u22 22) u84 84) u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2229,Z5853,Z2229,Z2229⟩,⟨(R u106 Z2997 106),Z6768,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z632 15),Z3874,(R Z7615 u104 104),(R u15 Z632 15)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5222 u84 84),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨Z2389,Z6140,Z2389,Z2389⟩,⟨(R u127 Z3162 127),(R Z6894 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3327,(R Z7075 u104 104),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),Z4376,(R (R Z7725 u108 108) u118 118),(R Z967 u84 84)⟩,⟨Z1911,(R (R Z5388 u22 22) u86 86),Z1911,Z1911⟩,⟨(R u113 Z2636 113),Z6512,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3585,(R Z7297 u98 98),(R Z270 u22 22)⟩,⟨Z1292,(R Z4778 u84 84),(R (R Z7826 u104 104) u108 108),Z1292⟩,⟨Z2041,Z5757,Z2041,Z2041⟩,⟨(R u127 Z2852 127),(R Z6652 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z459,Z3758,(R Z7439 u108 108),Z459⟩,⟨(R u76 Z1430 76),(R (R Z5084 u22 22) u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2295,Z5960,Z2295,Z2295⟩,⟨(R u127 Z3045 127),Z6809,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z689,Z4032,Z7642,Z689⟩,⟨Z1765,(R Z5269 u84 84),Z1765,Z1765⟩,⟨Z2454,Z6248,Z2454,Z2454⟩,⟨Z3200,(R Z6961 u98 98),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3397,(R Z7108 u98 98),(R u1 Z104 1)⟩,⟨Z1063,Z4512,(R (R Z7743 u98 98) u108 108),Z1063⟩,⟨Z1932,(R (R Z5415 u22 22) u86 86),Z1932,Z1932⟩,⟨Z2678,(R Z6548 u98 98),Z2678,Z2678⟩⟩,⟨⟨(R Z299 u86 86),Z3639,Z7337,(R Z299 u86 86)⟩,⟨Z1315,Z4816,Z1315,Z1315⟩,⟨(R Z2104 u42 42),Z5782,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2914 49),(R Z6687 u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3797,(R Z7568 u98 98),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1482,Z5160,Z1482,Z1482⟩,⟨Z2339,Z6016,Z2339,Z2339⟩,⟨Z3087,Z6836,Z3087,Z3087⟩⟩,⟨⟨Z717,Z4184,Z7661,Z717⟩,⟨Z1809,(R Z5302 u84 84),Z1809,Z1809⟩,⟨(R u49 Z2515 49),Z6304,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3229 u118 118),(R Z6987 u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3464,Z7125,(R Z162 u12 12)⟩,⟨(R u88 Z1161 88),Z4620,(R (R (R Z7761 u98 98) u108 108) u118 118),(R u88 Z1161 88)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5547,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u49 Z2712 49),(R Z6584 u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3682,(R (R Z7357 u98 98) u108 108),(R u79 Z346 79)⟩,⟨Z1341,Z4873,Z1341,Z1341⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z5808,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u113 Z2958 113),Z6723,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3837,Z7587,(R u79 Z556 79)⟩,⟨(R (R Z1522 u22 22) u32 32),Z5191,(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨Z2364,Z6087,Z2364,Z2364⟩,⟨Z3119,(R Z6865 u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4254 u22 22) u86 86),(R (R Z7680 u108 108) u118 118),(R u15 Z741 15)⟩,⟨Z1828,(R (R Z5330 u22 22) u86 86),Z1828,Z1828⟩,⟨(R u113 Z2537 113),(R Z6412 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3253 127),Z7008,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3260 127),Z7013,(R u1 Z4 1)⟩,⟨(R u79 Z753 79),(R (R Z4263 u22 22) u86 86),(R Z7685 u118 118),(R u79 Z753 79)⟩,⟨Z1833,(R (R Z5336 u22 22) u86 86),Z1833,Z1833⟩,⟨(R u49 Z2543 49),Z6428,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z174,Z3491,(R Z7131 u98 98),Z174⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4676,(R Z7767 u98 98),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z1977,Z5554,Z1977,Z1977⟩,⟨(R u113 Z2743 113),(R Z6596 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z368,Z3689,(R Z7375 u118 118),Z368⟩,⟨Z1366,Z4880,Z1366,Z1366⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z5813,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z2972,Z6732,Z2972,Z2972⟩⟩,⟨⟨(R u76 Z605 76),Z3848,(R Z7594 u98 98),(R u76 Z605 76)⟩,⟨(R u96 Z1530 96),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u106 Z2375 106),Z6099,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3124,(R (R Z6876 u108 108) u118 118),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3298 127),Z7055,(R u65 Z27 65)⟩,⟨Z917,(R (R Z4302 u22 22) u86 86),(R (R Z7713 u104 104) u108 108),Z917⟩,⟨Z1885,(R (R Z5376 u22 22) u86 86),Z1885,Z1885⟩,⟨(R u49 Z2608 49),Z6480,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3553,(R Z7157 u104 104),(R u65 Z232 65)⟩,⟨Z1262,Z4758,(R Z7806 u118 118),Z1262⟩,⟨Z2029,Z5628,Z2029,Z2029⟩,⟨(R u63 Z2814 63),(R Z6631 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z429,Z3730,Z7420,Z429⟩,⟨Z1403,(R Z5071 u84 84),Z1403,Z1403⟩,⟨(R Z2238 u108 108),Z5863,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3006,Z6775,Z3006,Z3006⟩⟩,⟨⟨(R u79 Z648 79),Z3881,(R (R Z7625 u108 108) u118 118),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5231 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2394,(R Z6152 u108 108),Z2394,Z2394⟩,⟨Z3175,Z6920,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3353,Z7095,(R u1 Z44 1)⟩,⟨Z979,Z4404,Z7731,Z979⟩,⟨Z1920,(R (R Z5396 u22 22) u86 86),Z1920,Z1920⟩,⟨Z2658,(R Z6527 u118 118),Z2658,Z2658⟩⟩,⟨⟨Z277,Z3595,(R Z7322 u98 98),Z277⟩,⟨(R u18 Z1297 18),(R (R Z4785 u22 22) u86 86),(R Z7831 u104 104),(R u18 Z1297 18)⟩,⟨Z2046,Z5763,Z2046,Z2046⟩,⟨Z2871,Z6664,Z2871,Z2871⟩⟩,⟨⟨(R Z484 u42 42),Z3763,(R Z7450 u98 98),(R Z484 u42 42)⟩,⟨Z1447,Z5106,Z1447,Z1447⟩,⟨Z2313,(R Z5991 u98 98),Z2313,Z2313⟩,⟨(R u127 Z3057 127),Z6818,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z694,(R Z4124 u84 84),(R (R Z7647 u98 98) u108 108),Z694⟩,⟨Z1785,(R Z5276 u84 84),Z1785,Z1785⟩,⟨Z2477,Z6264,Z2477,Z2477⟩,⟨Z3210,(R Z6972 u98 98),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3415,(R Z7113 u108 108),(R u65 Z118 65)⟩,⟨(R Z1071 u86 86),Z4576,(R (R (R Z7749 u98 98) u104 104) u108 108),(R Z1071 u86 86)⟩,⟨Z1937,Z5464,Z1937,Z1937⟩,⟨Z2687,(R Z6559 u98 98),Z2687,Z2687⟩⟩,⟨⟨(R u15 Z309 15),Z3647,Z7342,(R u15 Z309 15)⟩,⟨Z1324,Z4829,Z1324,Z1324⟩,⟨(R u106 Z2110 106),Z5788,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2930 49),Z6699,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z512,Z3813,(R Z7573 u108 108),Z512⟩,⟨Z1493,Z5169,Z1493,Z1493⟩,⟨Z2345,Z6028,Z2345,Z2345⟩,⟨Z3094,(R (R Z6841 u98 98) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R Z723 u80 80),(R Z4202 u84 84),(R Z7667 u104 104),(R Z723 u80 80)⟩,⟨Z1817,(R Z5309 u84 84),Z1817,Z1817⟩,⟨(R u113 Z2526 113),(R Z6323 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3238 63),(R Z6993 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3266 63),(R Z7019 u104 104),(R u1 Z9 1)⟩,⟨(R u15 Z762 15),(R (R Z4276 u22 22) u86 86),(R (R Z7690 u98 98) u104 104),(R u15 Z762 15)⟩,⟨Z1837,(R (R Z5340 u22 22) u86 86),Z1837,Z1837⟩,⟨(R u49 Z2547 49),Z6440,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3498,Z7137,(R u76 Z185 76)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4692,(R (R Z7777 u104 104) u108 108),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1990,Z5562,Z1990,Z1990⟩,⟨Z2755,(R Z6604 u104 104),Z2755,Z2755⟩⟩,⟨⟨(R Z378 u24 24),Z3697,(R Z7380 u104 104),(R Z378 u24 24)⟩,⟨Z1375,Z4891,Z1375,Z1375⟩,⟨Z2193,Z5825,Z2193,Z2193⟩,⟨(R Z2988 u42 42),(R Z6738 u98 98),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z3860,(R Z7598 u104 104),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨(R u96 Z1542 96),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u106 Z2381 106),Z6123,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3136 63),Z6882,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3318,(R Z7061 u104 104),(R u65 Z31 65)⟩,⟨Z937,(R (R Z4310 u22 22) u86 86),(R Z7717 u104 104),Z937⟩,⟨Z1894,(R (R Z5380 u22 22) u86 86),Z1894,Z1894⟩,⟨(R u113 Z2622 113),Z6492,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3566,(R Z7164 u108 108),(R u65 Z239 65)⟩,⟨Z1283,Z4767,(R Z7811 u108 108),Z1283⟩,⟨Z2034,Z5668,Z2034,Z2034⟩,⟨(R u127 Z2837 127),(R Z6639 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3738,Z7426,(R u65 Z441 65)⟩,⟨(R Z1418 u12 12),(R (R Z5075 u22 22) u86 86),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2248,Z5870,Z2248,Z2248⟩,⟨(R u106 Z3011 106),Z6781,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z659 79),Z3886,Z7631,(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5238 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6163 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3188,(R Z6925 u104 104),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3372,(R Z7100 u104 104),(R u65 Z66 65)⟩,⟨(R u18 Z986 18),Z4436,(R Z7735 u98 98),(R u18 Z986 18)⟩,⟨Z1925,(R (R Z5408 u22 22) u86 86),Z1925,Z1925⟩,⟨Z2666,(R Z6536 u98 98),Z2666,Z2666⟩⟩,⟨⟨Z288,Z3602,Z7329,Z288⟩,⟨(R u18 Z1303 18),(R (R Z4790 u22 22) u86 86),(R (R Z7846 u108 108) u118 118),(R u18 Z1303 18)⟩,⟨Z2050,Z5774,Z2050,Z2050⟩,⟨(R Z2883 u24 24),Z6672,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3773,(R Z7471 u104 104),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1469,Z5128,Z1469,Z1469⟩,⟨Z2319,(R Z6003 u104 104),Z2319,Z2319⟩,⟨Z3068,Z6826,Z3068,Z3068⟩⟩,⟨⟨Z702,Z4132,(R Z7651 u98 98),Z702⟩,⟨Z1789,(R Z5282 u84 84),Z1789,Z1789⟩,⟨(R (R Z2503 u80 80) u108 108),Z6280,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3219,Z6976,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3451,Z7117,(R u65 Z129 65)⟩,⟨Z1129,Z4600,(R (R Z7753 u98 98) u104 104),Z1129⟩,⟨Z1941,Z5512,Z1941,Z1941⟩,⟨(R Z2696 u84 84),(R Z6567 u98 98),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u79 Z328 79),Z3661,(R Z7348 u108 108),(R u79 Z328 79)⟩,⟨Z1333,Z4864,Z1333,Z1333⟩,⟨(R u106 Z2116 106),Z5793,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2943 113),Z6708,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3823,Z7577,(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1497 u95 95),Z5182,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2351,Z6056,Z2351,Z2351⟩,⟨Z3101,(R Z6847 u98 98),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z730 15),(R Z4230 u84 84),(R (R Z7671 u104 104) u118 118),(R u15 Z730 15)⟩,⟨Z1821,(R (R Z5318 u22 22) u86 86),Z1821,Z1821⟩,⟨(R u113 Z2530 113),Z6340,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3242 63),(R Z6997 u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3272 63),Z7026,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4284 u22 22) u86 86),(R Z7696 u98 98),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z5349 u22 22) u86 86),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6455 u98 98),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3521,Z7144,(R u1 Z201 1)⟩,⟨Z1239,Z4704,(R Z7788 u108 108),Z1239⟩,⟨Z2015,Z5574,Z2015,Z2015⟩,⟨(R Z2775 u22 22),Z6615,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u88 Z391 88),Z3706,(R Z7391 u108 108),(R u88 Z391 88)⟩,⟨(R Z1388 u95 95),Z4899,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2204,Z5833,Z2204,Z2204⟩,⟨Z2992,Z6747,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z621 15),Z3866,Z7604,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5206 u22 22) u84 84) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u106 Z2386 106),(R Z6131 u98 98),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3152 127),Z6890,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3324,Z7070,(R u1 Z36 1)⟩,⟨(R Z964 u84 84),Z4348,(R Z7721 u118 118),(R Z964 u84 84)⟩,⟨Z1901,(R (R Z5385 u22 22) u86 86),Z1901,Z1901⟩,⟨(R u113 Z2633 113),Z6504,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z258,Z3578,(R Z7170 u118 118),Z258⟩,⟨Z1288,(R Z4774 u84 84),(R (R Z7823 u104 104) u108 108),Z1288⟩,⟨Z2038,Z5694,Z2038,Z2038⟩,⟨(R u127 Z2847 127),(R (R Z6647 u104 104) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3747,Z7430,(R u65 Z450 65)⟩,⟨Z1424,(R (R Z5080 u22 22) u86 86),Z1424,Z1424⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z5914 u98 98),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u63 Z3025 63),Z6790,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z678,Z4016,(R Z7638 u108 108),Z678⟩,⟨Z1735,(R Z5248 u84 84),Z1735,Z1735⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6168,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3197,(R Z6939 u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3392,(R Z7105 u118 118),(R u1 Z91 1)⟩,⟨(R (R Z1046 u17 17) u22 22),Z4480,(R Z7740 u98 98),(R (R Z1046 u17 17) u22 22)⟩,⟨Z1929,(R (R Z5412 u22 22) u86 86),Z1929,Z1929⟩,⟨Z2671,(R (R Z6543 u98 98) u104 104),Z2671,Z2671⟩⟩,⟨⟨(R Z296 u86 86),Z3633,(R Z7333 u98 98),(R Z296 u86 86)⟩,⟨Z1307,(R (R Z4796 u22 22) u86 86),Z1307,Z1307⟩,⟨Z2095,Z5778,Z2095,Z2095⟩,⟨(R u88 Z2903 88),(R Z6680 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u76 Z497 76),Z3793,(R Z7482 u108 108),(R u76 Z497 76)⟩,⟨Z1479,Z5154,Z1479,Z1479⟩,⟨Z2329,(R Z6011 u108 108),Z2329,Z2329⟩,⟨Z3084,Z6831,Z3084,Z3084⟩⟩,⟨⟨Z714,Z4168,Z7657,Z714⟩,⟨Z1799,(R Z5289 u84 84),Z1799,Z1799⟩,⟨(R u49 Z2510 49),Z6291,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3226,Z6981,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z147,Z3458,(R Z7121 u104 104),Z147⟩,⟨(R u88 Z1156 88),Z4610,(R Z7758 u98 98),(R u88 Z1156 88)⟩,⟨Z1948,Z5543,Z1948,Z1948⟩,⟨Z2700,(R Z6576 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z341 79),Z3670,Z7352,(R u79 Z341 79)⟩,⟨(R Z1338 u82 82),Z4870,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u106 Z2169 106),Z5804,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u113 Z2953 113),Z6719,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3830,Z7584,(R u79 Z550 79)⟩,⟨Z1507,Z5187,Z1507,Z1507⟩,⟨Z2358,(R Z6075 u104 104),Z2358,Z2358⟩,⟨Z3112,Z6855,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z735 15),(R Z4240 u84 84),(R Z7676 u118 118),(R u15 Z735 15)⟩,⟨Z1825,(R (R Z5326 u22 22) u86 86),Z1825,Z1825⟩,⟨(R u113 Z2534 113),Z6404,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3249 127),Z7001,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R u96 Z3294 96) 127),Z7031,(R u65 Z23 65)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R Z4296 u22 22) u86 86),(R Z7703 u118 118),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5354 u22 22) u86 86),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u49 Z2595 49),(R Z6468 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3539,(R (R Z7153 u104 104) u108 108),(R u65 Z221 65)⟩,⟨(R Z1256 u17 17),Z4716,(R Z7796 u118 118),(R Z1256 u17 17)⟩,⟨(R Z2024 u104 104),Z5613,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2779 u22 22),(R Z6623 u118 118),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u1 Z415 1),Z3722,(R Z7397 u118 118),(R u1 Z415 1)⟩,⟨(R Z1393 u95 95),(R Z5060 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2230,Z5857,Z2230,Z2230⟩,⟨(R u106 Z3001 106),(R Z6769 u98 98),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z634 15),Z3875,(R (R Z7616 u104 104) u118 118),(R u15 Z634 15)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5225 u84 84),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨Z2390,(R Z6143 u104 104),Z2390,Z2390⟩,⟨(R u127 Z3163 127),Z6895,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3328,Z7076,(R u1 Z40 1)⟩,⟨Z969,Z4384,(R Z7726 u108 108),Z969⟩,⟨Z1912,(R (R Z5389 u22 22) u86 86),Z1912,Z1912⟩,⟨Z2645,(R Z6516 u108 108),Z2645,Z2645⟩⟩,⟨⟨(R Z271 u22 22),Z3587,(R Z7300 u104 104),(R Z271 u22 22)⟩,⟨(R u18 Z1293 18),(R Z4780 u84 84),(R Z7827 u104 104),(R u18 Z1293 18)⟩,⟨Z2042,Z5758,Z2042,Z2042⟩,⟨Z2855,(R Z6655 u108 108),Z2855,Z2855⟩⟩,⟨⟨Z465,Z3759,Z7441,Z465⟩,⟨(R u96 (R u76 Z1432 76) 96),(R (R Z5085 u22 22) u86 86),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2300,Z5968,Z2300,Z2300⟩,⟨(R u127 Z3049 127),(R Z6811 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z690,Z4034,(R Z7643 u98 98),Z690⟩,⟨Z1770,(R Z5271 u84 84),Z1770,Z1770⟩,⟨Z2465,Z6252,Z2465,Z2465⟩,⟨Z3201,Z6962,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z113,Z3399,Z7109,Z113⟩,⟨Z1064,Z4556,(R Z7744 u98 98),Z1064⟩,⟨Z1933,(R (R Z5416 u22 22) u86 86),Z1933,Z1933⟩,⟨Z2679,(R (R Z6551 u98 98) u108 108),Z2679,Z2679⟩⟩,⟨⟨Z300,Z3641,(R Z7338 u108 108),Z300⟩,⟨Z1317,Z4817,Z1317,Z1317⟩,⟨(R Z2105 u42 42),Z5783,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2920 49),(R Z6688 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z3799,Z7569,(R u106 (R u76 Z501 76) 106)⟩,⟨Z1483,Z5161,Z1483,Z1483⟩,⟨Z2341,Z6020,Z2341,Z2341⟩,⟨Z3088,(R Z6837 u118 118),Z3088,Z3088⟩⟩,⟨⟨(R Z718 u80 80),Z4188,(R Z7662 u108 108),(R Z718 u80 80)⟩,⟨Z1812,(R Z5303 u84 84),Z1812,Z1812⟩,⟨(R u49 Z2516 49),Z6308,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3232 63),Z6989,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3465,(R Z7126 u118 118),(R Z163 u12 12)⟩,⟨(R u88 Z1162 88),Z4634,(R (R Z7762 u98 98) u108 108),(R u88 Z1162 88)⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),Z5548,(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R u49 Z2717 49),Z6588,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z349,Z3683,(R Z7359 u98 98),Z349⟩,⟨Z1343,Z4874,Z1343,Z1343⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z5809,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z2961,(R Z6724 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z557 79),Z3841,(R Z7588 u98 98),(R u79 Z557 79)⟩,⟨(R Z1525 u22 22),Z5192,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2368,Z6088,Z2368,Z2368⟩,⟨(R Z3120 u108 108),(R Z6866 u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4258 u22 22) u86 86),(R Z7681 u108 108),(R u79 Z747 79)⟩,⟨Z1829,(R (R Z5331 u22 22) u86 86),Z1829,Z1829⟩,⟨(R u113 Z2538 113),Z6416,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3254 127),(R Z7009 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 (R Z3263 u95 95) 127),(R Z7014 u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z755 79),(R (R Z4266 u22 22) u86 86),Z7686,(R u79 Z755 79)⟩,⟨Z1834,(R (R Z5337 u22 22) u86 86),Z1834,Z1834⟩,⟨(R u49 Z2544 49),(R Z6432 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3493,(R (R Z7132 u98 98) u108 108),(R u76 Z176 76)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4678,(R (R Z7768 u98 98) u118 118),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z1978,Z5555,Z1978,Z1978⟩,⟨(R u113 Z2744 113),Z6599,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z375,Z3690,(R Z7377 u104 104),Z375⟩,⟨Z1369,Z4881,Z1369,Z1369⟩,⟨Z2189,Z5814,Z2189,Z2189⟩,⟨Z2978,Z6735,Z2978,Z2978⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z3849,(R (R Z7595 u98 98) u118 118),(R (R u76 Z612 76) u80 80)⟩,⟨Z1536,(R (R (R Z5198 u22 22) u84 84) u86 86),Z1536,Z1536⟩,⟨Z2376,Z6108,Z2376,Z2376⟩,⟨(R u63 Z3125 63),(R Z6877 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 (R u96 Z3299 96) 127),Z7056,(R u65 Z28 65)⟩,⟨Z922,(R (R Z4304 u22 22) u86 86),(R Z7714 u104 104),Z922⟩,⟨Z1886,(R (R Z5377 u22 22) u86 86),Z1886,Z1886⟩,⟨(R u49 Z2610 49),Z6484,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3557,(R Z7158 u108 108),(R u65 Z233 65)⟩,⟨Z1267,Z4763,Z7807,Z1267⟩,⟨Z2031,Z5639,Z2031,Z2031⟩,⟨(R u63 Z2815 63),(R Z6632 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3732,Z7422,(R u65 Z434 65)⟩,⟨Z1409,(R Z5072 u84 84),Z1409,Z1409⟩,⟨(R Z2240 u108 108),Z5865,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u106 Z3007 106),Z6776,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z656 79),Z3882,(R Z7626 u108 108),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5232 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2398,Z6155,Z2398,Z2398⟩,⟨Z3177,Z6921,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3357,Z7096,(R u18 (R u1 Z45 1) 18)⟩,⟨Z980,Z4408,(R Z7732 u118 118),Z980⟩,⟨Z1922,(R (R Z5404 u22 22) u86 86),Z1922,Z1922⟩,⟨Z2660,(R Z6528 u118 118),Z2660,Z2660⟩⟩,⟨⟨Z282,Z3596,Z7324,Z282⟩,⟨Z1298,(R (R Z4786 u22 22) u86 86),(R (R Z7832 u104 104) u118 118),Z1298⟩,⟨Z2047,Z5764,Z2047,Z2047⟩,⟨Z2873,(R Z6667 u118 118),Z2873,Z2873⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3764,Z7460,(R (R Z485 u12 12) u42 42)⟩,⟨Z1452,Z5110,Z1452,Z1452⟩,⟨Z2316,(R Z5992 u98 98),Z2316,Z2316⟩,⟨(R u127 Z3061 127),(R Z6819 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z695,(R (R Z4126 u22 22) u86 86),(R Z7648 u98 98),Z695⟩,⟨Z1786,(R Z5277 u84 84),Z1786,Z1786⟩,⟨Z2478,(R Z6268 u104 104),Z2478,Z2478⟩,⟨Z3213,Z6973,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3417,Z7114,(R u65 Z126 65)⟩,⟨(R Z1072 u86 86),Z4584,(R (R Z7750 u98 98) u104 104),(R Z1072 u86 86)⟩,⟨Z1938,Z5467,Z1938,Z1938⟩,⟨Z2690,(R Z6560 u98 98),Z2690,Z2690⟩⟩,⟨⟨(R u15 Z315 15),Z3651,(R Z7343 u98 98),(R u15 Z315 15)⟩,⟨Z1326,Z4859,Z1326,Z1326⟩,⟨(R u106 Z2112 106),Z5790,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u49 Z2932 49),Z6700,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z524 15),Z3814,Z7574,(R u15 Z524 15)⟩,⟨(R Z1494 u95 95),Z5170,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2347,Z6032,Z2347,Z2347⟩,⟨Z3096,(R (R Z6843 u98 98) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z726 15),(R Z4214 u84 84),(R (R Z7668 u104 104) u108 108),(R u15 Z726 15)⟩,⟨Z1818,(R Z5312 u84 84),Z1818,Z1818⟩,⟨(R u113 Z2527 113),(R Z6324 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3239 63),(R (R Z6994 u98 98) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3267 63),(R (R Z7020 u104 104) u118 118),(R u1 Z12 1)⟩,⟨(R u15 Z767 15),(R (R Z4278 u22 22) u86 86),(R (R Z7692 u98 98) u108 108),(R u15 Z767 15)⟩,⟨Z1838,(R (R Z5342 u22 22) u86 86),Z1838,Z1838⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6444 u118 118),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3505,(R Z7138 u104 104),(R Z190 u84 84)⟩,⟨Z1235,Z4694,(R Z7779 u104 104),Z1235⟩,⟨Z1998,Z5563,Z1998,Z1998⟩,⟨Z2764,Z6608,Z2764,Z2764⟩⟩,⟨⟨(R Z379 u24 24),Z3699,(R (R Z7381 u104 104) u118 118),(R Z379 u24 24)⟩,⟨Z1376,Z4894,Z1376,Z1376⟩,⟨Z2197,Z5826,Z2197,Z2197⟩,⟨(R Z2989 u42 42),Z6739,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z3861,Z7599,(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨(R Z1551 u86 86),(R (R (R Z5203 u22 22) u84 84) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2382,Z6124,Z2382,Z2382⟩,⟨(R u63 Z3137 63),(R Z6883 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3319,(R Z7063 u108 108),(R u65 Z32 65)⟩,⟨(R Z939 u17 17),(R (R Z4312 u22 22) u86 86),(R Z7718 u108 108),(R Z939 u17 17)⟩,⟨Z1896,(R (R Z5381 u22 22) u86 86),Z1896,Z1896⟩,⟨(R u113 Z2623 113),(R Z6495 u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z244,Z3572,(R (R Z7165 u108 108) u118 118),Z244⟩,⟨Z1285,(R (R (R Z4768 u22 22) u84 84) u86 86),(R Z7813 u118 118),Z1285⟩,⟨Z2035,Z5671,Z2035,Z2035⟩,⟨(R u127 Z2840 127),(R Z6640 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3739,(R Z7427 u104 104),(R u65 Z446 65)⟩,⟨(R (R Z1420 u12 12) u32 32),(R (R Z5076 u22 22) u86 86),(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨Z2250,Z5890,Z2250,Z2250⟩,⟨Z3013,Z6782,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z3986 u22 22) u86 86),(R Z7632 u118 118),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5239 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6164 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3194,(R Z6927 u108 108),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3375,Z7101,(R (R Z87 u82 82) u98 98)⟩,⟨Z990,Z4448,(R (R Z7736 u98 98) u108 108),Z990⟩,⟨Z1926,(R (R Z5409 u22 22) u86 86),Z1926,Z1926⟩,⟨Z2667,(R Z6539 u98 98),Z2667,Z2667⟩⟩,⟨⟨Z291,Z3613,(R Z7330 u118 118),Z291⟩,⟨Z1304,(R (R Z4791 u22 22) u86 86),(R Z7847 u108 108),Z1304⟩,⟨Z2051,Z5775,Z2051,Z2051⟩,⟨(R Z2884 u24 24),(R Z6675 u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u106 Z492 106),Z3774,(R Z7473 u104 104),(R u106 Z492 106)⟩,⟨Z1470,Z5151,Z1470,Z1470⟩,⟨Z2326,(R Z6004 u104 104),Z2326,Z2326⟩,⟨Z3071,(R Z6827 u118 118),Z3071,Z3071⟩⟩,⟨⟨Z703,Z4136,Z7652,Z703⟩,⟨Z1796,(R Z5283 u84 84),Z1796,Z1796⟩,⟨(R (R Z2504 u80 80) u104 104),Z6284,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3222,(R Z6977 u108 108),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3452,(R Z7118 u98 98),(R u65 Z130 65)⟩,⟨(R Z1150 u24 24),Z4604,(R (R Z7754 u98 98) u108 108),(R Z1150 u24 24)⟩,⟨Z1942,Z5515,Z1942,Z1942⟩,⟨(R Z2697 u84 84),(R Z6568 u98 98),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u79 Z331 79),Z3663,Z7349,(R u79 Z331 79)⟩,⟨(R Z1335 u82 82),Z4865,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u106 Z2119 106),Z5794,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u113 Z2946 113),(R Z6711 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3826,(R Z7578 u98 98),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1499 u95 95),Z5183,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2352,(R Z6063 u98 98),Z2352,Z2352⟩,⟨Z3106,(R Z6849 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z731 15),(R Z4232 u84 84),(R Z7672 u104 104),(R u15 Z731 15)⟩,⟨Z1822,(R (R Z5319 u22 22) u86 86),Z1822,Z1822⟩,⟨(R u113 Z2531 113),(R Z6343 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3244 63),(R Z6998 u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3291 127),(R Z7027 u108 108),(R u65 Z20 65)⟩,⟨(R u18 Z878 18),(R (R Z4290 u22 22) u86 86),(R Z7698 u104 104),(R u18 Z878 18)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R Z5350 u22 22) u86 86),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u113 Z2569 113),(R Z6456 u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3524,Z7146,(R u1 Z206 1)⟩,⟨Z1242,Z4708,(R (R Z7789 u108 108) u118 118),Z1242⟩,⟨Z2016,Z5581,Z2016,Z2016⟩,⟨(R Z2776 u22 22),Z6616,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3716,Z7392,(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1389 u95 95),Z4900,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2212,Z5834,Z2212,Z2212⟩,⟨(R u106 Z2994 106),Z6764,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z622 15),Z3868,Z7611,(R u15 Z622 15)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u106 Z2387 106),(R Z6132 u98 98),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3153 127),(R Z6891 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3325,Z7071,(R u1 Z37 1)⟩,⟨(R Z965 u84 84),Z4356,(R Z7723 u108 108),(R Z965 u84 84)⟩,⟨Z1905,(R (R Z5386 u22 22) u86 86),Z1905,Z1905⟩,⟨(R u113 Z2634 113),(R Z6507 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z262,Z3579,Z7171,Z262⟩,⟨(R u18 Z1290 18),(R Z4775 u84 84),(R (R Z7824 u104 104) u108 108),(R u18 Z1290 18)⟩,⟨Z2039,Z5753,Z2039,Z2039⟩,⟨(R u127 Z2849 127),(R (R Z6648 u104 104) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3749,Z7431,(R u65 Z452 65)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R (R Z5082 u22 22) u86 86),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R (R Z2266 u12 12) u42 42),Z5938,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u63 Z3031 63),Z6807,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z684,Z4018,Z7640,Z684⟩,⟨(R Z1736 u42 42),(R Z5249 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6236,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3198,Z6959,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3393,Z7106,(R u1 Z92 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z4492,(R (R Z7741 u98 98) u104 104),(R (R Z1048 u17 17) u22 22)⟩,⟨Z1930,(R (R Z5413 u22 22) u86 86),Z1930,Z1930⟩,⟨Z2672,(R (R Z6544 u98 98) u104 104),Z2672,Z2672⟩⟩,⟨⟨(R Z297 u86 86),Z3635,Z7335,(R Z297 u86 86)⟩,⟨(R u18 Z1308 18),(R (R Z4797 u22 22) u86 86),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2096,Z5779,Z2096,Z2096⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6683 u108 108) u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3794,(R Z7488 u118 118),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1480,Z5155,Z1480,Z1480⟩,⟨Z2330,(R Z6012 u108 108),Z2330,Z2330⟩,⟨Z3085,(R Z6832 u104 104),Z3085,Z3085⟩⟩,⟨⟨Z715,Z4172,(R Z7658 u118 118),Z715⟩,⟨Z1800,(R Z5299 u84 84),Z1800,Z1800⟩,⟨(R u49 Z2511 49),Z6292,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3227 u118 118),(R Z6982 u98 98),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨Z153,Z3460,Z7122,Z153⟩,⟨(R u88 Z1158 88),Z4612,(R (R Z7759 u98 98) u108 108),(R u88 Z1158 88)⟩,⟨Z1959,Z5545,Z1959,Z1959⟩,⟨(R u49 Z2706 49),Z6580,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3672,(R Z7354 u98 98),(R u79 Z343 79)⟩,⟨(R Z1339 u82 82),Z4871,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u106 Z2172 106),Z5805,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2955 113),Z6720,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3831,Z7585,(R u79 Z551 79)⟩,⟨Z1510,Z5189,Z1510,Z1510⟩,⟨Z2362,(R Z6076 u104 104),Z2362,Z2362⟩,⟨Z3115,(R Z6861 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z737 15),(R Z4250 u84 84),(R Z7678 u108 108),(R u15 Z737 15)⟩,⟨Z1826,(R (R Z5327 u22 22) u86 86),Z1826,Z1826⟩,⟨(R u113 Z2535 113),Z6408,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3250 127),(R Z7002 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3295 127),(R Z7032 u118 118),(R u65 Z24 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R Z4298 u22 22) u86 86),Z7704,(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R Z5360 u22 22) u86 86),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u49 Z2597 49),Z6472,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3540,(R Z7154 u104 104),(R u65 Z225 65)⟩,⟨(R Z1257 u17 17),Z4720,(R (R Z7798 u104 104) u108 108),(R Z1257 u17 17)⟩,⟨(R Z2025 u104 104),Z5617,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2806,(R Z6624 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z421 1),Z3725,Z7411,(R u1 Z421 1)⟩,⟨Z1394,(R Z5063 u84 84),Z1394,Z1394⟩,⟨Z2235,Z5858,Z2235,Z2235⟩,⟨Z3002,Z6771,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z645 79),Z3878,(R Z7617 u104 104),(R u79 Z645 79)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R Z5226 u84 84),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u106 Z2391 106),(R Z6144 u104 104),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3164 127),Z6898,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3345,(R Z7077 u108 108),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z972 18),Z4388,Z7727,(R u18 Z972 18)⟩,⟨Z1917,(R (R Z5393 u22 22) u86 86),Z1917,Z1917⟩,⟨Z2647,Z6519,Z2647,Z2647⟩⟩,⟨⟨(R Z272 u22 22),Z3589,Z7304,(R Z272 u22 22)⟩,⟨Z1294,(R Z4781 u84 84),(R (R Z7828 u104 104) u118 118),Z1294⟩,⟨Z2043,Z5759,Z2043,Z2043⟩,⟨Z2859,(R Z6656 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3760,Z7443,(R (R Z481 u12 12) u42 42)⟩,⟨(R u96 Z1433 96),(R (R Z5086 u22 22) u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2303,Z5980,Z2303,Z2303⟩,⟨(R u127 Z3050 127),(R Z6813 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z691,Z4036,(R Z7644 u98 98),Z691⟩,⟨Z1771,(R Z5273 u84 84),Z1771,Z1771⟩,⟨Z2466,(R Z6255 u98 98),Z2466,Z2466⟩,⟨Z3202,(R Z6964 u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3408,Z7110,(R u65 Z115 65)⟩,⟨Z1065,Z4568,(R Z7745 u98 98),Z1065⟩,⟨Z1934,(R (R Z5417 u22 22) u86 86),Z1934,Z1934⟩,⟨Z2681,(R (R Z6552 u98 98) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u15 Z302 15),Z3642,Z7339,(R u15 Z302 15)⟩,⟨Z1318,Z4818,Z1318,Z1318⟩,⟨(R Z2107 u42 42),Z5784,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2921 49),Z6692,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u106 Z503 106),Z3800,Z7570,(R u106 Z503 106)⟩,⟨Z1490,Z5163,Z1490,Z1490⟩,⟨Z2342,(R Z6023 u118 118),Z2342,Z2342⟩,⟨Z3091,Z6838,Z3091,Z3091⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4190 u22 22) u84 84) u86 86),Z7664,(R Z719 u80 80)⟩,⟨Z1813,(R Z5306 u84 84),Z1813,Z1813⟩,⟨(R u49 Z2518 49),(R Z6311 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3234 63),(R Z6990 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z164,Z3467,Z7127,Z164⟩,⟨Z1167,Z4636,(R Z7763 u98 98),Z1167⟩,⟨(R (R Z1974 u104 104) u118 118),Z5550,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u49 Z2719 49),Z6591,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z353,Z3684,(R (R Z7360 u98 98) u118 118),Z353⟩,⟨Z1345,Z4877,Z1345,Z1345⟩,⟨(R (R u106 Z2185 106) u108 108),Z5810,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z2965,(R Z6726 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z593 76),Z3842,(R (R Z7590 u98 98) u104 104),(R u76 Z593 76)⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R (R Z5193 u22 22) u84 84) u86 86),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R Z2369 u42 42),Z6092,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R Z3121 u108 108),(R (R Z6867 u104 104) u118 118),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4259 u22 22) u86 86),Z7682,(R u79 Z748 79)⟩,⟨Z1830,(R (R Z5332 u22 22) u86 86),Z1830,Z1830⟩,⟨(R u113 Z2540 113),Z6420,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3255 127),Z7010,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3264,(R (R Z7017 u104 104) u108 108),(R u1 Z7 1)⟩,⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z4268 u22 22) u86 86),(R Z7687 u118 118),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1835,(R (R Z5338 u22 22) u86 86),Z1835,Z1835⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6435,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3495,(R Z7134 u98 98),(R u76 Z178 76)⟩,⟨(R u88 Z1218 88),Z4680,(R Z7774 u118 118),(R u88 Z1218 88)⟩,⟨Z1983,Z5556,Z1983,Z1983⟩,⟨(R u113 Z2745 113),Z6600,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3691,(R (R Z7378 u104 104) u108 108),(R Z376 u24 24)⟩,⟨Z1370,Z4889,Z1370,Z1370⟩,⟨Z2191,Z5816,Z2191,Z2191⟩,⟨(R Z2986 u42 42),Z6736,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z3854,(R Z7596 u98 98),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨(R u96 Z1538 96),(R (R (R Z5199 u22 22) u84 84) u86 86),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u106 Z2379 106),Z6112,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3127 63),Z6878,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 (R u96 Z3300 96) 127),Z7057,(R u65 Z29 65)⟩,⟨Z923,(R (R Z4306 u22 22) u86 86),(R Z7715 u104 104),Z923⟩,⟨Z1892,(R (R Z5378 u22 22) u86 86),Z1892,Z1892⟩,⟨Z2619,(R Z6487 u118 118),Z2619,Z2619⟩⟩,⟨⟨(R u65 Z237 65),Z3563,Z7160,(R u65 Z237 65)⟩,⟨Z1280,Z4764,(R Z7808 u108 108),Z1280⟩,⟨Z2032,Z5645,Z2032,Z2032⟩,⟨(R u63 Z2826 63),(R (R Z6635 u104 104) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3733,(R Z7424 u98 98),(R u65 Z437 65)⟩,⟨(R Z1416 u32 32),(R (R Z5073 u22 22) u86 86),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2241,Z5867,Z2241,Z2241⟩,⟨(R u106 Z3008 106),(R Z6777 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z657 79),Z3883,Z7629,(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5234 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2401,Z6156,Z2401,Z2401⟩,⟨Z3182,(R Z6922 u98 98),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3359,(R Z7097 u98 98),(R u65 Z62 65)⟩,⟨(R u18 Z984 18),Z4412,(R Z7733 u98 98),(R u18 Z984 18)⟩,⟨Z1923,(R (R Z5405 u22 22) u86 86),Z1923,Z1923⟩,⟨Z2664,Z6532,Z2664,Z2664⟩⟩,⟨⟨Z284,Z3598,(R Z7325 u104 104),Z284⟩,⟨(R u18 Z1299 18),(R (R Z4787 u22 22) u86 86),(R Z7833 u108 108),(R u18 Z1299 18)⟩,⟨Z2048,Z5765,Z2048,Z2048⟩,⟨(R Z2881 u24 24),(R Z6668 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u76 Z486 76),Z3765,(R (R Z7469 u104 104) u108 108),(R u76 Z486 76)⟩,⟨Z1456,Z5111,Z1456,Z1456⟩,⟨Z2317,Z5996,Z2317,Z2317⟩,⟨(R u127 Z3062 127),(R Z6822 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z696,(R (R Z4127 u22 22) u86 86),(R Z7649 u98 98),Z696⟩,⟨Z1787,(R Z5280 u84 84),Z1787,Z1787⟩,⟨Z2479,Z6272,Z2479,Z2479⟩,⟨Z3215,Z6974,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3418,Z7115,(R u65 Z127 65)⟩,⟨(R Z1074 u86 86),Z4588,(R (R Z7751 u98 98) u104 104),(R Z1074 u86 86)⟩,⟨Z1939,Z5469,Z1939,Z1939⟩,⟨Z2694,(R (R Z6563 u98 98) u118 118),Z2694,Z2694⟩⟩,⟨⟨(R u15 Z318 15),Z3654,Z7345,(R u15 Z318 15)⟩,⟨Z1327,Z4860,Z1327,Z1327⟩,⟨(R u106 Z2113 106),Z5791,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2935,(R Z6703 u118 118),Z2935,Z2935⟩⟩,⟨⟨(R u15 Z529 15),Z3816,Z7575,(R u15 Z529 15)⟩,⟨(R Z1495 u95 95),Z5179,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2348,Z6040,Z2348,Z2348⟩,⟨Z3097,(R Z6845 u98 98),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z727 15),(R Z4216 u84 84),(R Z7669 u104 104),(R u15 Z727 15)⟩,⟨Z1819,(R (R Z5313 u22 22) u86 86),Z1819,Z1819⟩,⟨(R u113 Z2528 113),(R Z6332 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3240 63),(R Z6995 u98 98),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u63 Z3269 63),(R Z7021 u104 104),(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4280 u22 22) u86 86),(R Z7694 u98 98),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1843,(R (R Z5343 u22 22) u86 86),Z1843,Z1843⟩,⟨(R u49 Z2549 49),Z6448,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z194,Z3506,(R Z7140 u108 108),Z194⟩,⟨Z1236,Z4696,(R (R Z7780 u104 104) u118 118),Z1236⟩,⟨Z2001,Z5564,Z2001,Z2001⟩,⟨Z2767,(R Z6611 u108 108),Z2767,Z2767⟩⟩,⟨⟨(R u88 Z382 88),Z3701,(R Z7382 u104 104),(R u88 Z382 88)⟩,⟨Z1381,Z4897,Z1381,Z1381⟩,⟨Z2198,Z5828,Z2198,Z2198⟩,⟨(R Z2990 u42 42),(R Z6741 u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z618,Z3862,(R Z7600 u108 108),Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2384,Z6127,Z2384,Z2384⟩,⟨(R u63 Z3140 63),Z6885,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3320,Z7065,(R u65 Z34 65)⟩,⟨(R Z940 u17 17),Z4316,Z7719,(R Z940 u17 17)⟩,⟨Z1899,(R (R Z5382 u22 22) u86 86),Z1899,Z1899⟩,⟨(R u113 Z2624 113),(R Z6496 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z247,Z3575,(R Z7166 u108 108),Z247⟩,⟨Z1286,(R Z4770 u84 84),(R Z7817 u118 118),Z1286⟩,⟨Z2036,Z5678,Z2036,Z2036⟩,⟨(R u127 Z2841 127),(R Z6643 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3743,Z7428,(R u65 Z447 65)⟩,⟨(R u96 Z1421 96),(R (R Z5078 u22 22) u86 86),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2259,Z5902,Z2259,Z2259⟩,⟨Z3018,(R Z6783 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z669,(R (R Z3988 u22 22) u86 86),(R Z7633 u98 98),Z669⟩,⟨(R Z1733 u42 42),(R Z5243 u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6165,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3195,Z6929,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z88,Z3378,(R Z7102 u108 108),Z88⟩,⟨Z1023,Z4456,(R Z7738 u98 98),Z1023⟩,⟨Z1927,(R (R Z5410 u22 22) u86 86),Z1927,Z1927⟩,⟨Z2668,(R Z6540 u98 98),Z2668,Z2668⟩⟩,⟨⟨(R Z294 u86 86),Z3620,Z7331,(R Z294 u86 86)⟩,⟨(R u18 Z1305 18),(R (R Z4793 u22 22) u86 86),(R (R Z7848 u108 108) u118 118),(R u18 Z1305 18)⟩,⟨Z2052,Z5776,Z2052,Z2052⟩,⟨(R Z2885 u24 24),(R Z6676 u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u106 Z495 106),Z3787,Z7478,(R u106 Z495 106)⟩,⟨Z1471,Z5152,Z1471,Z1471⟩,⟨Z2327,Z6007,Z2327,Z2327⟩,⟨Z3075,Z6828,Z3075,Z3075⟩⟩,⟨⟨Z705,Z4140,(R Z7653 u104 104),Z705⟩,⟨Z1797,(R Z5284 u84 84),Z1797,Z1797⟩,⟨(R (R (R Z2505 u80 80) u104 104) u108 108),(R Z6287 u118 118),(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108)⟩,⟨(R Z3224 u118 118),Z6979,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨Z139,Z3455,Z7119,Z139⟩,⟨(R Z1153 u24 24),Z4606,(R Z7756 u98 98),(R Z1153 u24 24)⟩,⟨Z1943,Z5522,Z1943,Z1943⟩,⟨(R Z2698 u84 84),Z6572,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u79 Z335 79),Z3665,Z7350,(R u79 Z335 79)⟩,⟨(R Z1336 u82 82),Z4866,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2135,Z5802,Z2135,Z2135⟩,⟨(R u113 Z2947 113),(R Z6712 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3827,(R Z7581 u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1500,Z5184,Z1500,Z1500⟩,⟨Z2356,(R Z6064 u98 98),Z2356,Z2356⟩,⟨Z3108,(R Z6851 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z732 15),(R Z4234 u84 84),(R Z7673 u108 108),(R u15 Z732 15)⟩,⟨Z1823,(R (R Z5323 u22 22) u86 86),Z1823,Z1823⟩,⟨(R u113 Z2532 113),(R Z6344 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3247 63),(R (R Z6999 u98 98) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3292 127),(R Z7028 u108 108),(R u65 Z21 65)⟩,⟨(R u18 Z879 18),(R (R Z4292 u22 22) u86 86),Z7701,(R u18 Z879 18)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5351 u22 22) u86 86),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),Z6460,(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩⟩,⟨⟨(R u1 Z213 1),Z3525,(R Z7147 u108 108),(R u1 Z213 1)⟩,⟨Z1248,Z4710,(R Z7790 u108 108),Z1248⟩,⟨Z2019,Z5608,Z2019,Z2019⟩,⟨(R Z2777 u22 22),Z6619,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z406,Z3719,(R Z7395 u118 118),Z406⟩,⟨(R Z1390 u95 95),Z4901,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2214,Z5835,Z2214,Z2214⟩,⟨Z2995,Z6767,Z2995,Z2995⟩⟩,⟨⟨(R u15 Z630 15),Z3873,(R (R Z7613 u104 104) u108 108),(R u15 Z630 15)⟩,⟨(R u96 Z1645 96),(R Z5208 u84 84),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2388,Z6136,Z2388,Z2388⟩,⟨(R u127 Z3154 127),Z6892,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3326,Z7073,(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z966 u84 84),Z4364,(R Z7724 u108 108),(R Z966 u84 84)⟩,⟨Z1907,(R (R Z5387 u22 22) u86 86),Z1907,Z1907⟩,⟨(R u113 Z2635 113),(R Z6508 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z269,Z3582,(R Z7172 u118 118),Z269⟩,⟨Z1291,(R Z4776 u84 84),(R (R (R Z7825 u104 104) u108 108) u118 118),Z1291⟩,⟨Z2040,Z5755,Z2040,Z2040⟩,⟨(R u127 Z2850 127),(R Z6651 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z455,Z3756,(R Z7432 u118 118),Z455⟩,⟨(R u96 Z1427 96),(R (R Z5083 u22 22) u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2268 u12 12) u42 42),Z5959,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u63 Z3037 63),(R Z6808 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z688,Z4028,(R Z7641 u118 118),Z688⟩,⟨(R Z1737 u42 42),(R Z5268 u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6244,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3199,Z6960,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3395,Z7107,(R u1 Z103 1)⟩,⟨(R Z1049 u17 17),Z4500,(R Z7742 u98 98),(R Z1049 u17 17)⟩,⟨Z1931,(R (R Z5414 u22 22) u86 86),Z1931,Z1931⟩,⟨Z2673,(R Z6547 u98 98),Z2673,Z2673⟩⟩,⟨⟨(R Z298 u86 86),Z3637,(R Z7336 u104 104),(R Z298 u86 86)⟩,⟨Z1311,(R (R Z4798 u22 22) u86 86),Z1311,Z1311⟩,⟨Z2102,Z5781,Z2102,Z2102⟩,⟨Z2912,(R (R Z6684 u108 108) u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u76 Z499 76),Z3795,Z7567,(R u76 Z499 76)⟩,⟨Z1481,Z5156,Z1481,Z1481⟩,⟨Z2338,Z6015,Z2338,Z2338⟩,⟨Z3086,(R Z6834 u108 108),Z3086,Z3086⟩⟩,⟨⟨Z716,Z4176,(R Z7660 u104 104),Z716⟩,⟨Z1808,(R Z5301 u84 84),Z1808,Z1808⟩,⟨(R u49 Z2514 49),Z6300,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3228 u118 118),(R Z6985 u104 104),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨Z160,Z3462,(R Z7123 u108 108),Z160⟩,⟨(R u88 Z1159 88),Z4616,(R (R Z7760 u98 98) u108 108),(R u88 Z1159 88)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),Z5546,(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u49 Z2707 49),(R Z6583 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3680,(R (R Z7355 u98 98) u104 104),(R u79 Z344 79)⟩,⟨(R Z1340 u82 82),Z4872,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u106 Z2181 106),Z5807,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u113 Z2956 113),(R Z6721 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3832,(R Z7586 u118 118),(R u79 Z555 79)⟩,⟨Z1519,Z5190,Z1519,Z1519⟩,⟨Z2363,(R Z6084 u108 108),Z2363,Z2363⟩,⟨(R Z3118 u108 108),(R (R Z6864 u104 104) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4252 u84 84),(R Z7679 u108 108),(R u15 Z739 15)⟩,⟨Z1827,(R (R Z5328 u22 22) u86 86),Z1827,Z1827⟩,⟨(R u113 Z2536 113),(R Z6411 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3251 127),(R Z7007 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3296 127),(R Z7034 u118 118),(R u65 Z25 65)⟩,⟨(R u18 (R Z888 u17 17) 18),(R (R Z4299 u22 22) u86 86),(R Z7707 u108 108),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1871,(R (R Z5373 u22 22) u86 86),Z1871,Z1871⟩,⟨(R u49 Z2598 49),(R Z6476 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3542,(R Z7155 u104 104),(R u65 Z226 65)⟩,⟨(R Z1259 u17 17),Z4728,(R Z7800 u104 104),(R Z1259 u17 17)⟩,⟨(R Z2027 u104 104),Z5621,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2808 63),Z6627,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3726,Z7412,(R u1 Z424 1)⟩,⟨Z1396,(R Z5069 u84 84),Z1396,Z1396⟩,⟨(R Z2236 u108 108),Z5859,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u106 Z3003 106),(R Z6772 u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z646 79),Z3879,Z7622,(R u79 Z646 79)⟩,⟨Z1659,(R Z5227 u84 84),Z1659,Z1659⟩,⟨(R u106 Z2392 106),Z6148,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3165 127),Z6900,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3351,Z7079,(R u1 Z42 1)⟩,⟨(R u18 Z973 18),Z4392,Z7729,(R u18 Z973 18)⟩,⟨Z1918,(R (R Z5394 u22 22) u86 86),Z1918,Z1918⟩,⟨Z2654,Z6520,Z2654,Z2654⟩⟩,⟨⟨(R Z273 u22 22),Z3591,Z7320,(R Z273 u22 22)⟩,⟨Z1295,(R Z4782 u84 84),(R Z7829 u104 104),Z1295⟩,⟨Z2044,Z5760,Z2044,Z2044⟩,⟨Z2860,Z6660,Z2860,Z2860⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3761,(R (R Z7446 u98 98) u104 104),(R (R Z482 u12 12) u42 42)⟩,⟨(R u76 Z1436 76),(R (R Z5087 u22 22) u86 86),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2304,Z5984,Z2304,Z2304⟩,⟨(R u127 Z3051 127),Z6815,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z692,Z4048,(R (R Z7645 u98 98) u104 104),Z692⟩,⟨Z1782,(R Z5274 u84 84),Z1782,Z1782⟩,⟨Z2467,(R Z6256 u98 98),Z2467,Z2467⟩,⟨Z3203,Z6968,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3412,(R Z7111 u104 104),(R u65 Z116 65)⟩,⟨Z1069,Z4572,(R (R Z7746 u98 98) u118 118),Z1069⟩,⟨Z1935,Z5421,Z1935,Z1935⟩,⟨Z2684,(R Z6555 u98 98),Z2684,Z2684⟩⟩,⟨⟨(R u15 Z305 15),Z3644,Z7340,(R u15 Z305 15)⟩,⟨Z1320,Z4822,Z1320,Z1320⟩,⟨(R Z2108 u42 42),Z5785,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2926 49),(R Z6695 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u106 Z504 106),Z3810,(R Z7571 u104 104),(R u106 Z504 106)⟩,⟨Z1491,Z5164,Z1491,Z1491⟩,⟨Z2343,(R Z6024 u118 118),Z2343,Z2343⟩,⟨Z3092,(R Z6839 u98 98),Z3092,Z3092⟩⟩,⟨⟨(R Z720 u80 80),(R (R (R Z4191 u22 22) u84 84) u86 86),(R Z7665 u118 118),(R Z720 u80 80)⟩,⟨Z1814,(R Z5307 u84 84),Z1814,Z1814⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6312 u98 98),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3235 63),Z6991,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3488,(R Z7128 u98 98),(R Z165 u12 12)⟩,⟨Z1171,Z4640,(R (R Z7764 u98 98) u118 118),Z1171⟩,⟨(R (R Z1975 u98 98) u118 118),Z5551,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u113 Z2738 113),Z6592,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z357,Z3686,(R Z7361 u98 98),Z357⟩,⟨Z1363,Z4878,Z1363,Z1363⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z5811,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z2966,Z6728,Z2966,Z2966⟩⟩,⟨⟨(R u76 Z594 76),Z3843,(R Z7591 u98 98),(R u76 Z594 76)⟩,⟨(R u96 Z1527 96),(R (R (R Z5194 u22 22) u84 84) u86 86),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2370 u42 42),(R Z6095 u118 118),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R Z3122 u108 108),(R Z6868 u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4260 u22 22) u86 86),(R Z7683 u118 118),(R u79 Z750 79)⟩,⟨Z1831,(R (R Z5334 u22 22) u86 86),Z1831,Z1831⟩,⟨Z2541,(R Z6423 u104 104),Z2541,Z2541⟩,⟨(R u127 Z3257 127),(R Z7011 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39214 ok39214)
