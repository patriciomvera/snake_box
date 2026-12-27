import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s26632 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214061027352) (lf 57349) (lf 57349)) (node (lf 26940786647049) (lf 9150548923247225389096) (lf 26940786647049) (lf 26940786647049)) (node (lf 8929206032956583854226) (lf 9002749773083725561864) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775554745) (lf 801731997700866086) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11342585993) (lf 1135014320695902262) (lf 11342585993) (lf 11342585993)) (node (lf 11289920815357025861650) (lf 16643981424) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003407790235) (lf 9002677717688710758412) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056439) (lf 1062963868517138480) (lf 2056439) (lf 2056439))) (node (node (lf 3422724115) (lf 9664593936) (lf 3422724115) (lf 3422724115)) (node (lf 2072765) (lf 945832893937762316) (lf 2072765) (lf 2072765)) (node (lf 1892515) (lf 7453223277486374420500) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 1062960569982206020) (lf 3326245) (lf 3326245))) (node (node (lf 85837127537679366701088780) (lf 1008926169741606936) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7315529741) (lf 129757338239044) (lf 7315529741) (lf 7315529741)) (node (lf 16040911055) (lf 9003001981259928535060) (lf 16040911055) (lf 16040911055)) (lf 3359067))) (node (node (node (lf 1597579) (lf 1335324) (lf 1597579) (lf 1597579)) (node (lf 10994736881380318601250) (lf 136351119769646) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 64327672045589) (lf 990866690986606600) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315707) (lf 8707773021182350671910) (lf 16846315707) (lf 16846315707))) (node (node (lf 1155085) (lf 1008922877850550356) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 963886876006727764) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389402717) (lf 909804095509233676) (lf 8389402717) (lf 8389402717)) (node (lf 17249018081) (lf 1098976173398458418) (lf 17249018081) (lf 17249018081))) (node (node (lf 83418980732527781374738436) (lf 1008885488885170192) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1630403) (lf 90166329376804) (lf 1630403) (lf 1630403)) (node (lf 1876133) (lf 9002776801278559600660) (lf 1876133) (lf 1876133)) (node (lf 3178801) (lf 9003074068540780544074) (lf 3178801) (lf 3178801))) (node (node (lf 6509830173) (lf 1116988373152940060) (lf 6509830173) (lf 6509830173)) (node (lf 114912858300559) (lf 1062960569982378058) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846332147) (lf 909817289648767012) (lf 16846332147) (lf 16846332147)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 11678277678) (lf 11074084997) (lf 11074084997)) (node (lf 15906349221) (lf 117659958689846) (lf 15906349221) (lf 15906349221)) (node (lf 118211661586583) (lf 846751501300236296) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245805) (lf 936842186350690346) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 9731956875) (lf 123158389456992) (lf 9731956875) (lf 9731956875)) (node (lf 66524279021593) (lf 9150593986731289870426) (lf 66524279021593) (lf 66524279021593)) (node (lf 794719) (lf 9002839847275296391180) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 990893079265837112) (lf 3326217) (lf 3326217))) (node (node (lf 12282159251) (lf 963862685005709336) (lf 12282159251) (lf 12282159251)) (node (lf 8486466157489704943750) (lf 945849386612178986) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2040037) (lf 7453313349478921994260) (lf 2040037) (lf 2040037)) (lf 3547567)) (node (node (lf 1315073083908046852) (lf 113257214492700) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 53331750412305) (lf 6124949611188743929864) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724936103172250566740) (lf 9002839860469435924516) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3219847))) (node (node (node (lf 13355901063) (lf 14228414548) (lf 13355901063) (lf 13355901063)) (node (lf 96218677297294) (lf 138552290541646) (lf 96218677297294) (lf 96218677297294)) (node (lf 1549304248956272724) (lf 7748569334452799012872) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9445872513899808129212) (lf 990895278289027120) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 44533509398537) (lf 7600815242275805528080) (lf 44533509398537) (lf 44533509398537)) (node (lf 94905178124558541550600218) (lf 990866691188293640) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 7674755338759085572108) (lf 876645) (lf 876645)) (node (lf 3375389) (lf 945859281344299068) (lf 3375389) (lf 3375389))) (node (node (lf 6107144219) (lf 15033171992) (lf 6107144219) (lf 6107144219)) (node (lf 8634058124478159274122) (lf 103360468910140) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 945837291111743508) (lf 15772246187) (lf 15772246187)) (lf 3490125)) (node (node (lf 100616656707719) (lf 113260972589096) (lf 100616656707719) (lf 100616656707719)) (node (lf 102157552558725185994768402) (lf 666607516205088776) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147447) (lf 7748569349845961801764) (lf 8121147447) (lf 8121147447)) (lf 10939924496)))) (node (node (node (node (lf 155659) (lf 107214597963800) (lf 155659) (lf 155659)) (node (lf 101716168335525) (lf 9150593959243499175976) (lf 101716168335525) (lf 101716168335525)) (node (lf 5704933445) (lf 747672309497905160) (lf 5704933445) (lf 5704933445)) (node (lf 16712114361) (lf 7674674288259443916838) (lf 16712114361) (lf 16712114361))) (node (node (lf 5033271307) (lf 1008913531397734458) (lf 5033271307) (lf 5033271307)) (node (lf 837769598262853778) (lf 9298113878533520130106) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029609626) (lf 7305649320498383061004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958111) (lf 1062970465587003440) (lf 1958111) (lf 1958111))) (node (node (lf 10403094675) (lf 7896134284241535614992) (lf 10403094675) (lf 10403094675)) (node (lf 12685090977) (lf 1062972117002059788) (lf 12685090977) (lf 12685090977)) (node (lf 1990851) (lf 8707601874500905631764) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 1062963868517138500) (lf 3309863) (lf 3309863))) (node (node (lf 86441664369572614215221262) (lf 1135030259721961496) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7315628045) (lf 936857580520210502) (lf 7315628045) (lf 7315628045)) (node (lf 62129856946225) (lf 747687702660694052) (lf 62129856946225) (lf 62129856946225)) (lf 3539291))) (node (node (node (lf 872488965) (lf 116561319460892) (lf 872488965) (lf 872488965)) (node (lf 11745452171) (lf 8265096203806836424750) (lf 11745452171) (lf 11745452171)) (node (lf 134704470319253) (lf 801715505026449416) (lf 134704470319253) (lf 134704470319253)) (node (lf 2072701) (lf 9002956955159259398182) (lf 2072701) (lf 2072701))) (node (node (lf 1946296333) (lf 981902379597906006) (lf 1946296333) (lf 1946296333)) (node (lf 135801968418983) (lf 1008922872280514644) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718556701) (lf 1098955282677366796) (lf 68725718556701) (lf 68725718556701)) (node (lf 3187075) (lf 7748542335944778924082) (lf 3187075) (lf 3187075))) (node (node (lf 10182981046451145187332) (lf 9298275985030361579536) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1630279) (lf 1004413778584485924) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 909808493555744788) (lf 7986798663) (lf 7986798663)) (node (lf 3227955) (lf 9003074071839315427408) (lf 3227955) (lf 3227955))) (node (node (lf 1319057) (lf 14227767324) (lf 1319057) (lf 1319057)) (node (lf 131405532717199) (lf 990906273606893648) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 1062939679261065252) (lf 16577880243) (lf 16577880243)) (lf 3482023))) (node (node (node (lf 738671712145571973) (lf 954870335063883822) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 129754989936804) (lf 138550679928886) (lf 129754989936804) (lf 129754989936804)) (node (lf 1108007568553853078) (lf 9002857859474782650376) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139105067049149) (lf 97861098684464) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 11745222795) (lf 1135043458626453624) (lf 11745222795) (lf 11745222795)) (node (lf 1405189058262794264) (lf 9298276029010826690656) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1843423) (lf 7748479264659274694668) (lf 1843423) (lf 1843423)) (node (lf 3293453) (lf 7674755362948341383224) (lf 3293453) (lf 3293453))) (node (node (lf 14429905047) (lf 1134999473395925016) (lf 14429905047) (lf 14429905047)) (node (lf 1712265) (lf 122610311200816) (lf 1712265) (lf 1712265)) (node (lf 1925227) (lf 8707691946493453205524) (lf 1925227) (lf 1925227)) (lf 3293509)) (node (node (lf 11342749829) (lf 981902372551442460) (lf 11342749829) (lf 11342749829)) (node (lf 7583965201) (lf 6936606350433440595976) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028069) (lf 945846087204765732) (lf 139104933028069) (lf 139104933028069)) (lf 3441021))) (node (node (node (lf 22541666230281) (lf 14631329882) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071952929991475342) (lf 136353669906516) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1794139) (lf 8707809033486695284744) (lf 1794139) (lf 1794139)) (node (lf 1056879) (lf 114354578554928) (lf 1056879) (lf 1056879))) (node (node (lf 79724190736521) (lf 756683909751963664) (lf 79724190736521) (lf 79724190736521)) (node (lf 138001394393259) (lf 666609717040283660) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 9002920912068589207564) (lf 942183) (lf 942183)) (node (lf 3522845) (lf 8707773033276978577468) (lf 3522845) (lf 3522845))) (node (node (lf 12550627467) (lf 954876376337989656) (lf 12550627467) (lf 12550627467)) (node (lf 5436432397) (lf 108858027065412) (lf 5436432397) (lf 5436432397)) (node (lf 7584194661) (lf 8707754996888236507156) (lf 7584194661) (lf 7584194661)) (lf 3490127)) (node (node (lf 8486322024707362447522) (lf 123156577386536) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 120410953392339) (lf 8117233999950018412552) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130743) (lf 8707854084876131860516) (lf 16712130743) (lf 16712130743)) (lf 927848735286345744)))) (node (node (node (node (lf 1204357) (lf 117658683621400) (lf 1204357) (lf 1204357)) (node (lf 11342766217) (lf 100067235512366) (lf 11342766217) (lf 11342766217)) (node (lf 46734814781461) (lf 8707610875103090622472) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615707) (lf 909818389160558630) (lf 8389615707) (lf 8389615707))) (node (node (lf 11476770955) (lf 1008919579315667022) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273685835922) (lf 9298113889528636407886) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 8117306059743079727116) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067569) (lf 9002839868166017318962) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161207443) (lf 8265096187314162008080) (lf 14161207443) (lf 14161207443)) (node (lf 140750106329248) (lf 891794096455729172) (lf 140750106329248) (lf 140750106329248)) (node (lf 7852630117) (lf 6789149498030877360148) (lf 7852630117) (lf 7852630117)) (node (lf 3195179) (lf 1062970465587003460) (lf 3195179) (lf 3195179))) (node (node (lf 1826977) (lf 927833887449874460) (lf 1826977) (lf 1826977)) (node (lf 1695823) (lf 1062958370959122502) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991998988336) (lf 8707610890496253411364) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3440993))) (node (node (node (lf 1409392645) (lf 123158389325852) (lf 1409392645) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 8265123225404600696878) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134154714497172) (lf 828737102790721544) (lf 134154714497172) (lf 134154714497172)) (node (lf 68727329235005) (lf 909820588183650346) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 79174300680324) (lf 1117010368419266646) (lf 79174300680324) (lf 79174300680324)) (node (lf 1107986675685277862) (lf 9298276022413756923988) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 139103053766869) (lf 8707664920497642422284) (lf 139103053766869) (lf 139103053766869)) (node (lf 3293443) (lf 8707809056576439468082) (lf 3293443) (lf 3293443))) (node (node (lf 116558232961156) (lf 119852807454744) (lf 116558232961156) (lf 116558232961156)) (node (lf 12027736550504384708614) (lf 1098968476817285156) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892551) (lf 1098959680723877908) (lf 1892551) (lf 1892551)) (lf 3424567)) (node (node (lf 319523) (lf 917532) (lf 319523) (lf 319523)) (node (lf 8781650092566125297806) (lf 990907373118521426) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224480056519836713138) (lf 9002812838871671652388) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3277173))) (node (node (node (lf 4764803079) (lf 1008913530592428078) (lf 4764803079) (lf 4764803079)) (node (lf 129754989887628) (lf 123157785346106) (lf 129754989887628) (lf 129754989887628)) (node (lf 5839167513) (lf 990866690986770440) (lf 5839167513) (lf 5839167513)) (node (lf 141304224653533) (lf 1062947375842476080) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 13892968591) (lf 954842291477086224) (lf 13892968591) (lf 13892968591)) (node (lf 136351858475176) (lf 828737104602660872) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843297) (lf 936825693676273676) (lf 1843297) (lf 1843297)) (node (lf 3490065) (lf 8117504242315940200504) (lf 3490065) (lf 3490065))) (node (node (lf 31337759285257) (lf 95665028186136) (lf 31337759285257) (lf 31337759285257)) (node (lf 99740291233317385788735498) (lf 122607492431922) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040960235) (lf 7453331363877431509012) (lf 16040960235) (lf 16040960235)) (lf 3227975)) (node (node (lf 30239724216359) (lf 1117015860944044060) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027448465) (lf 8707493781512778776584) (lf 14027448465) (lf 14027448465)) (node (lf 9298276040563618513108) (lf 7453376408669798318116) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3383707))) (node (node (node (lf 9740061028098481635332) (lf 1597552) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62125695639569) (lf 138552827412566) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510733439179) (lf 666609713886167052) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007711) (lf 936857579513495600) (lf 1007711) (lf 1007711))) (node (node (lf 114909770817677) (lf 9297942718657935556624) (lf 114909770817677) (lf 114909770817677)) (node (lf 1126003273486450842) (lf 76970377863180) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1892581) (lf 8707854071681992327180) (lf 1892581) (lf 1892581)) (node (lf 3473695) (lf 909835981346619460) (lf 3473695) (lf 3473695))) (node (node (lf 33537051025429) (lf 963886874261880856) (lf 33537051025429) (lf 33537051025429)) (node (lf 7315628107) (lf 114354578554943) (lf 7315628107) (lf 7315628107)) (node (lf 138554371817700) (lf 9002920916466635718676) (lf 138554371817700) (lf 138554371817700)) (lf 3195219)) (node (node (lf 1384489) (lf 8043618178033072422952) (lf 1384489) (lf 1384489)) (node (lf 120410819158163) (lf 738665108900970504) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577781943) (lf 8707628905994274553894) (lf 16577781943) (lf 16577781943)) (lf 1008895936393117712)))) (node (node (node (node (lf 1204359) (lf 123158389325848) (lf 1204359) (lf 1204359)) (node (lf 12416524425) (lf 117659421818926) (lf 12416524425) (lf 12416524425)) (node (lf 6241820693) (lf 828737101985349640) (lf 6241820693) (lf 6241820693)) (node (lf 16980599019) (lf 1062940778772856870) (lf 16980599019) (lf 16980599019))) (node (node (lf 11476885643) (lf 1135020368882270286) (lf 11476885643) (lf 11476885643)) (node (lf 65424633258023) (lf 8265123242996786741326) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605853) (lf 8707610877302113878028) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969249) (lf 936846584397201458) (lf 8657969249) (lf 8657969249))) (node (node (lf 1220629) (lf 963849492611383312) (lf 1220629) (lf 1220629)) (node (lf 565315) (lf 945837291984273428) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 8707610881700160389140) (lf 7852564517) (lf 7852564517)) (node (lf 3326251) (lf 8117504252211544850506) (lf 3326251) (lf 3326251))) (node (node (lf 999887088542466190) (lf 1008898681950502940) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 100949364644900102929465358) (lf 945866978798223434) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679251) (lf 801730896981262372) (lf 7852679251) (lf 7852679251)) (lf 3539297))) (node (node (node (lf 4630683653) (lf 11275624488) (lf 4630683653) (lf 4630683653)) (node (lf 12684976269) (lf 9298276001523035996206) (lf 12684976269) (lf 12684976269)) (node (lf 5839151127) (lf 7748461248061741924360) (lf 5839151127) (lf 5839151127)) (node (lf 114852675792889672658288700) (lf 8707664936990316838954) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5301739535) (lf 119859854573658) (lf 5301739535) (lf 5301739535)) (node (lf 1515577) (lf 9298167937122211463254) (lf 1515577) (lf 1515577)) (node (lf 138553499295962) (lf 7674674273965792755724) (lf 138553499295962) (lf 138553499295962)) (node (lf 3211529) (lf 891813885987291192) (lf 3211529) (lf 3211529))) (node (node (lf 1677910035) (lf 783718697226534936) (lf 1677910035) (lf 1677910035)) (node (lf 13893165191) (lf 990883183862710310) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 9002812830075578630164) (lf 16577781927) (lf 16577781927)) (lf 3359035)) (node (node (lf 1368227) (lf 954876376337989660) (lf 1368227) (lf 1368227)) (node (lf 6510223439) (lf 1062972122370768988) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867093) (lf 7674674287159932289060) (lf 68727597867093) (lf 68727597867093)) (lf 3408249))) (node (node (node (lf 11208302727) (lf 12214362166) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943850287122137102) (lf 116562057658446) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8120967253) (lf 9002902895471056437256) (lf 8120967253) (lf 8120967253)) (node (lf 139104127525053) (lf 1062950674377408560) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 26939175837705) (lf 9663905808) (lf 26939175837705) (lf 26939175837705)) (node (lf 67624059232307) (lf 909801897895477256) (lf 67624059232307) (lf 67624059232307)) (node (lf 1153045214564942032) (lf 1098955282677530636) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3277077) (lf 8707854095871248138296) (lf 3277077) (lf 3277077))) (node (node (lf 3825410057) (lf 13825064984) (lf 3825410057) (lf 3825410057)) (node (lf 1053962173398212802) (lf 909828286174543928) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943819) (lf 8707709960891962720276) (lf 16040943819) (lf 16040943819)) (lf 3162443)) (node (node (lf 88859811120682653817520134) (lf 8264925063722461151272) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 6272559592575707807752) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980628) (lf 7674755351953225105444) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 107212047581200))) (node (node (node (lf 9731907719) (lf 1008906383028650038) (lf 9731907719) (lf 9731907719)) (node (lf 1369155862660448272) (lf 138553095848026) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 121510733373595) (lf 7453151215494289850380) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105595) (lf 1062960569982206000) (lf 2105595) (lf 2105595))) (node (node (lf 936836693155233928) (lf 116557896908816) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 68723570860061) (lf 909804095509356556) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876131) (lf 738671705970737172) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 1062958370958917700) (lf 3195173) (lf 3195173))) (node (node (lf 51129237020685) (lf 1008923970718318616) (lf 51129237020685) (lf 51129237020685)) (node (lf 7315529797) (lf 115455096930372) (lf 7315529797) (lf 7315529797)) (node (lf 7584210991) (lf 8117513229723985657876) (lf 7584210991) (lf 7584210991)) (lf 3178841)) (node (node (lf 31339370061863) (lf 7896161319033439420456) (lf 31339370061863) (lf 31339370061863)) (node (lf 133605361344659) (lf 7453223270889304653832) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121131065) (lf 990883183661023270) (lf 8121131065) (lf 8121131065)) (lf 1116999919636250640))))) (node (node (node (node (node (lf 155653) (lf 1335320) (lf 155653) (lf 155653)) (node (lf 31338833158153) (lf 9298122875837170237480) (lf 31338833158153) (lf 31338833158153)) (node (lf 8929206034056095482002) (lf 747672308155727880) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130745) (lf 7453286337776762372134) (lf 16712130745) (lf 16712130745))) (node (node (lf 756683911430455428) (lf 927848738104918074) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102816619585683) (lf 16912449648) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675210) (lf 738667307924226060) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056431) (lf 1098992666072973360) (lf 2056431) (lf 2056431))) (node (node (lf 5570207763) (lf 136349106503696) (lf 5570207763) (lf 5570207763)) (node (lf 516155) (lf 990868890211549196) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 7674584206371291693076) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 1098989367538040900) (lf 3162407) (lf 3162407))) (node (node (lf 85837127663781805736280084) (lf 1135026961187029016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7315628101) (lf 134148203995204) (lf 7315628101) (lf 7315628101)) (node (lf 16040911023) (lf 9003074038853966594068) (lf 16040911023) (lf 16040911023)) (lf 3391835))) (node (node (node (lf 1597587) (lf 1597468) (lf 1597587) (lf 1597587)) (node (lf 10994736874783047434250) (lf 138550143057966) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327135043605) (lf 1062924286098276360) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250203) (lf 9002920926362240368678) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944059559947) (lf 116561319690324) (lf 15944059559947) (lf 15944059559947)) (node (lf 101717107859607) (lf 9150548947436481200212) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321693) (lf 936825693676109836) (lf 6510321693) (lf 6510321693)) (node (lf 2105593) (lf 7453376416366379712562) (lf 2105593) (lf 2105593))) (node (node (lf 10182981046451145187346) (lf 9150593946049359642640) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1663171) (lf 122606552907812) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 828743699055116308) (lf 16443613413) (lf 16443613413)) (node (lf 3211569) (lf 8707809073069113884752) (lf 3211569) (lf 3211569))) (node (node (lf 2214797329) (lf 12214255644) (lf 2214797329) (lf 2214797329)) (node (lf 131405666967695) (lf 1062972121162809418) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443662547) (lf 936838887815643172) (lf 16443662547) (lf 16443662547)) (lf 3375473))) (node (node (node (lf 10000375941) (lf 11677491246) (lf 10000375941) (lf 10000375941)) (node (lf 15906152589) (lf 123157516910646) (lf 15906152589) (lf 15906152589)) (node (lf 1108007568553951430) (lf 7305757404690416893960) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067245789) (lf 1062942977796112426) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 9731956871) (lf 1117015865977405536) (lf 9731956871) (lf 9731956871)) (node (lf 1405154423445192728) (lf 9298167939321234718810) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 778331) (lf 846753700323491852) (lf 778331) (lf 778331)) (node (lf 3178765) (lf 1062950674377506872) (lf 3178765) (lf 3178765))) (node (node (lf 14429642899) (lf 1008898681950502936) (lf 14429642899) (lf 14429642899)) (node (lf 1712327) (lf 1098971775352168490) (lf 1712327) (lf 1712327)) (node (lf 1876137) (lf 7674674278363839266836) (lf 1876137) (lf 1876137)) (lf 3178821)) (node (node (lf 1315106069458231330) (lf 1135020364117164060) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 62127843434513) (lf 630578717843881992) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104933028083) (lf 891802890871013412) (lf 139104933028083) (lf 139104933028083)) (lf 3375485))) (node (node (node (lf 13356032135) (lf 14227767363) (lf 13356032135) (lf 13356032135)) (node (lf 130853629149350) (lf 117661971955796) (lf 130853629149350) (lf 130853629149350)) (node (lf 1549291054145634328) (lf 8117504215927661133832) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9335178535360133824700) (lf 1062952873400696880) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 82209907429036952849072140) (lf 7822176171160722800656) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 103916399648939) (lf 1004423672310235144) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 7748542315054057996300) (lf 942181) (lf 942181)) (node (lf 3391773) (lf 1062952873400762428) (lf 3391773) (lf 3391773))) (node (node (lf 6107389979) (lf 917528) (lf 6107389979) (lf 6107389979)) (node (lf 5436432453) (lf 909830485197799484) (lf 5436432453) (lf 5436432453)) (node (lf 9224444023324234301610) (lf 990873288056537108) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359055)) (node (node (lf 100617059360903) (lf 116559507521576) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438002440724053245970) (lf 7305577260705321746440) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130803) (lf 8117504231320823922724) (lf 16712130803) (lf 16712130803)) (lf 13087408144)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214866432024) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 9298167911833444024360) (lf 11342766245) (lf 11342766245)) (node (lf 7852433491) (lf 7453232278088559411208) (lf 7852433491) (lf 7852433491)) (node (lf 17249018041) (lf 8707691956389057855526) (lf 17249018041) (lf 17249018041))) (node (node (lf 5033517067) (lf 954876383787122766) (lf 5033517067) (lf 5033517067)) (node (lf 1089973376620322978) (lf 9150566947541339553850) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956382669815962) (lf 7453223273088327909388) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058960071049438) (lf 1098999263142838320) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 12013707411) (lf 8265069165716397735952) (lf 12013707411) (lf 12013707411)) (node (lf 17248526521) (lf 1098955282677751820) (lf 17248526521) (lf 17248526521)) (node (lf 1990819) (lf 9002749779680795328532) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 1098992666072973380) (lf 3326247) (lf 3326247))) (node (node (lf 1319067) (lf 136347495825432) (lf 1319067) (lf 1319067)) (node (lf 12249052440094292082700) (lf 945864779774967878) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 62129722499121) (lf 7305658340891777351716) (lf 62129722499121) (lf 62129722499121)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 117660831105052) (lf 1409359877) (lf 1409359877)) (node (lf 15772016811) (lf 8265105211006091182126) (lf 15772016811) (lf 15772016811)) (node (lf 134705007206549) (lf 8707664918298619166728) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727732084797) (lf 8707854085975643488294) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 9887580933094851559428) (lf 1008923975214694486) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135801968418967) (lf 9150593983432754987092) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389369885) (lf 801717704049704972) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 9002920932959310135346) (lf 3219847) (lf 3219847))) (node (node (lf 10000416900) (lf 92361661317144) (lf 10000416900) (lf 10000416900)) (node (lf 12027736550504854511682) (lf 936838888822538276) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 6912794663) (lf 936830091722620948) (lf 6912794663) (lf 6912794663)) (lf 3277107)) (node (node (lf 15100813457) (lf 14362001436) (lf 15100813457) (lf 15100813457)) (node (lf 131405532684431) (lf 1004423677142073424) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315731) (lf 1098968476816900132) (lf 16846315731) (lf 16846315731)) (lf 3506545))) (node (node (node (lf 1105927) (lf 963877534318641198) (lf 1105927) (lf 1105927)) (node (lf 129753781928076) (lf 113262180548666) (lf 129753781928076) (lf 129753781928076)) (node (lf 9076798001593970114710) (lf 891787497708224520) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719085) (lf 909824986230177840) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 13892706443) (lf 79166716444688) (lf 13892706443) (lf 13892706443)) (node (lf 12416639145) (lf 630578720997998600) (lf 12416639145) (lf 12416639145)) (node (lf 1827035) (lf 8707709956493916209164) (lf 1827035) (lf 1827035)) (node (lf 3375377) (lf 8117477220718175928376) (lf 3375377) (lf 3375377))) (node (node (lf 963870385950048390) (lf 11677319192) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 13960265864) (lf 129749620613168) (lf 13960265864) (lf 13960265864)) (node (lf 7315742795) (lf 9002839851673342902292) (lf 7315742795) (lf 7315742795)) (lf 3342661)) (node (node (lf 15369314469) (lf 1008923970718318620) (lf 15369314469) (lf 15369314469)) (node (lf 62128917192721) (lf 630578719186059272) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104933028053) (lf 990882084149559332) (lf 139104933028053) (lf 139104933028053)) (lf 3506557))) (node (node (node (lf 79790579942186610048679940) (lf 15033720928) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941189333009) (lf 138552693194836) (lf 26941189333009) (lf 26941189333009)) (node (lf 104575551798932480008470554) (lf 8707854069482969071624) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056863) (lf 120952453627952) (lf 1056863) (lf 1056863))) (node (node (lf 114908697059469) (lf 9297915697060171284496) (lf 114908697059469) (lf 114908697059469)) (node (lf 138001394393243) (lf 738667311078342668) (lf 138001394393243) (lf 138001394393243)) (node (lf 942187) (lf 8117504218126684389388) (lf 942187) (lf 942187)) (node (lf 3359007) (lf 8707800054874742849596) (lf 3359007) (lf 3359007))) (node (node (lf 14698111115) (lf 981897974504865816) (lf 14698111115) (lf 14698111115)) (node (lf 6241738821) (lf 122608834625604) (lf 6241738821) (lf 6241738821)) (node (lf 8389533805) (lf 9002902902068126203924) (lf 8389533805) (lf 8389533805)) (lf 3539279)) (node (node (lf 8486285992611741450374) (lf 11275206696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 133605092925651) (lf 8707529810309797806088) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880279) (lf 9003001990056021557284) (lf 16577880279) (lf 16577880279)) (lf 954870333050617872)))) (node (node (node (node (lf 1335429) (lf 117660831105048) (lf 1335429) (lf 1335429)) (node (lf 101716168319113) (lf 102266258800686) (lf 101716168319113) (lf 101716168319113)) (node (lf 64327135158293) (lf 9002758780282980319240) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615675) (lf 936839987327434790) (lf 8389615675) (lf 8389615675))) (node (node (lf 13624254603) (lf 113260637323342) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 8043744299713359953998) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 8707601870102859120652) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067553) (lf 8707709977384637136946) (lf 8658067553) (lf 8658067553))) (node (node (lf 12013756563) (lf 954842293356625936) (lf 12013756563) (lf 12013756563)) (node (lf 17181409440) (lf 909808494965243924) (lf 17181409440) (lf 17181409440)) (node (lf 7315693637) (lf 747678906567671828) (lf 7315693637) (lf 7315693637)) (node (lf 3244331) (lf 1098999263142838340) (lf 3244331) (lf 3244331))) (node (node (lf 1269911) (lf 954855485616750620) (lf 1269911) (lf 1269911)) (node (lf 61028197556295) (lf 1098987168514957382) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323012656) (lf 765702099828031524) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3473761))) (node (node (node (lf 2483134469) (lf 13087146012) (lf 2483134469) (lf 2483134469)) (node (lf 12684976293) (lf 1008901981559586862) (lf 12684976293) (lf 12684976293)) (node (lf 134155184283796) (lf 7305739390291907379208) (lf 134155184283796) (lf 134155184283796)) (node (lf 68726792364093) (lf 936842186350526506) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1171471) (lf 1135024766928781398) (lf 1171471) (lf 1171471)) (node (lf 1107986675685277846) (lf 8265123247394833252438) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 139103322218709) (lf 9002812825677532119052) (lf 139103322218709) (lf 139103322218709)) (node (lf 3326211) (lf 8707854092572713254962) (lf 3326211) (lf 3326211))) (node (node (lf 116558232961156) (lf 123151744991256) (lf 116558232961156) (lf 116558232961156)) (node (lf 98531217821735768159698950) (lf 828753597277077542) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892519) (lf 801722102096216084) (lf 1892519) (lf 1892519)) (lf 3506487)) (node (node (lf 352291) (lf 16643981340) (lf 352291) (lf 352291)) (node (lf 8781650092566125265038) (lf 1062964968028889170) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007157) (lf 828752495953510436) (lf 2007157) (lf 2007157)) (lf 3309941))) (node (node (node (lf 4765048839) (lf 1116999921649516590) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 12483166266) (lf 1433647) (lf 1433647)) (node (lf 8120967255) (lf 1062924286098440200) (lf 8120967255) (lf 8120967255)) (node (lf 139104664527069) (lf 1098976173398310960) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1187857) (lf 963849490866044944) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 74773166587912) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095471648) (lf 945832893065232396) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522833) (lf 8707800052675719594040) (lf 3522833) (lf 3522833))) (node (node (lf 1677893641) (lf 1116988373152940056) (lf 1677893641) (lf 1677893641)) (node (lf 129207314800843) (lf 936846585403932722) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846266603) (lf 7674692292762348781588) (lf 16846266603) (lf 16846266603)) (lf 3260743)) (node (node (lf 56628003282983) (lf 1135030259721961500) (lf 56628003282983) (lf 56628003282983)) (node (lf 123709085573265) (lf 9002641686692668473352) (lf 123709085573265) (lf 123709085573265)) (node (lf 1135043461982863588) (lf 7748524313849688014884) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3408255))) (node (node (node (lf 9740061028098951421958) (lf 16912769148) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1369121227842846736) (lf 123159932829786) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 138003542139091) (lf 6789068428839538032652) (lf 138003542139091) (lf 138003542139091)) (node (lf 974959) (lf 1062958370958917680) (lf 974959) (lf 974959))) (node (node (lf 720655664502898824) (lf 100065222246416) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1126003273486385306) (lf 76972189843468) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1925349) (lf 9003001976861882023948) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 936857579513495620) (lf 3490079) (lf 3490079))) (node (node (lf 33537051025421) (lf 1008922871206674456) (lf 33537051025421) (lf 33537051025421)) (node (lf 6241738765) (lf 114355585286212) (lf 6241738765) (lf 6241738765)) (node (lf 1957999) (lf 8117504222524730900500) (lf 1957999) (lf 1957999)) (lf 3277139)) (node (node (lf 26940786663461) (lf 9150422822457658785832) (lf 26940786663461) (lf 26940786663461)) (node (lf 133605361377491) (lf 6789140484234552836104) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 828753594659766310) (lf 16577650871) (lf 16577650871)) (lf 1008913528579162128)))) (node (node (node (node (lf 1597575) (lf 13087146008) (lf 1597575) (lf 1597575)) (node (lf 828755251310133384) (lf 119858445107246) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7852433477) (lf 846751500763267080) (lf 7852433477) (lf 7852433477)) (node (lf 16980599003) (lf 1098969576328691750) (lf 16980599003) (lf 16980599003))) (node (node (lf 13624369291) (lf 963886881576763476) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407855638) (lf 1008919573745631310) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321749) (lf 828739301008605196) (lf 6510321749) (lf 6510321749)) (node (lf 17249050873) (lf 945853783786160178) (lf 17249050873) (lf 17249050873))) (node (node (lf 15944596496403) (lf 9150548910053085855760) (lf 15944596496403) (lf 15944596496403)) (node (lf 581699) (lf 990873288258060308) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 9002758786880050085908) (lf 6778560549) (lf 6778560549)) (node (lf 3359023) (lf 8707800062571324244042) (lf 3359023) (lf 3359023))) (node (node (lf 1318945) (lf 1116985074618007580) (lf 1318945) (lf 1318945)) (node (lf 100949364644900102929432590) (lf 1004418179181199434) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 828752495148138532) (lf 7852679219) (lf 7852679219)) (lf 3162467))) (node (node (node (lf 4630814725) (lf 927848736896958504) (lf 4630814725) (lf 4630814725)) (node (lf 15906349227) (lf 102266795671606) (lf 15906349227) (lf 15906349227)) (node (lf 7986667591) (lf 8117396129536604045320) (lf 7986667591) (lf 7986667591)) (node (lf 114852675792889672121417788) (lf 9002812842170206535722) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5301723147) (lf 1117012567442522202) (lf 5301723147) (lf 5301723147)) (node (lf 31339772715033) (lf 1117010363386036310) (lf 31339772715033) (lf 31339772715033)) (node (lf 138553297944788) (lf 7748461250260765179916) (lf 138553297944788) (lf 138553297944788)) (node (lf 3227913) (lf 909828284765208632) (lf 3227913) (lf 3227913))) (node (node (lf 1677910023) (lf 11274616856) (lf 1677910023) (lf 1677910023)) (node (lf 15503909063) (lf 1004423674323501094) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 6936804515414115024916) (lf 15503777959) (lf 15503777959)) (lf 3506491)) (node (node (lf 1400995) (lf 963883575726948380) (lf 1400995) (lf 1400995)) (node (lf 7583965263) (lf 1098999263142862940) (lf 7583965263) (lf 7583965263)) (node (lf 112434676557187077582389332) (lf 7748461263454904713252) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3424633))) (node (node (node (lf 11208351879) (lf 13087719478) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 123159127523406) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510256153) (lf 7674755336560062316552) (lf 6510256153) (lf 6510256153)) (node (lf 9445872513900345131228) (lf 103358656905264) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 44531361882121) (lf 1008885487810871312) (lf 44531361882121) (lf 44531361882121)) (node (lf 32439015923739) (lf 1004413776705437704) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564941984) (lf 7453376395475658784780) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293461) (lf 891816085010546748) (lf 3293461) (lf 3293461))) (node (node (lf 84626873552489231146975240) (lf 14227767320) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 981897982089117834) (lf 990893079467360312) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943787) (lf 891794094777991188) (lf 16040943787) (lf 16040943787)) (lf 3244363)) (node (node (lf 100617059377319) (lf 9297942731852075089960) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033618231379) (lf 666607514862911496) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982748884) (lf 7748542328248197529636) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 107212047613968))) (node (node (node (lf 11342520455) (lf 1008913531129298998) (lf 11342520455) (lf 11342520455)) (node (lf 1466419) (lf 15033303136) (lf 1466419) (lf 1466419)) (node (lf 138003542139035) (lf 7674512144379207122956) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105591) (lf 1098989367538040880) (lf 2105591) (lf 2105591))) (node (node (lf 936836693155217544) (lf 117657408552976) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1548475) (lf 909804096918732812) (lf 1548475) (lf 1548475)) (node (lf 1925351) (lf 6789140490831622602772) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 936859778536783940) (lf 3227941) (lf 3227941))) (node (node (lf 51131384569877) (lf 117655261069336) (lf 51131384569877) (lf 51131384569877)) (node (lf 5436383245) (lf 120952655151172) (lf 5436383245) (lf 5436383245)) (node (lf 7449731119) (lf 8707809040083765051412) (lf 7449731119) (lf 7449731119)) (lf 3211609)) (node (node (lf 26940786663433) (lf 8265096200508301541416) (lf 26940786663433) (lf 26940786663433)) (node (lf 8929206034056162730178) (lf 7674584199774221926408) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8658034745) (lf 1062940778772693030) (lf 8658034745) (lf 8658034745)) (lf 1135014318145765392))))) (node (node (node (node (node (lf 90119) (lf 548888) (lf 90119) (lf 90119)) (node (lf 31339370061833) (lf 8265123222106065813544) (lf 31339370061833) (lf 31339370061833)) (node (lf 1744981) (lf 6789149491433807593480) (lf 1744981) (lf 1744981)) (node (lf 17249018101) (lf 9002812839971183280166) (lf 17249018101) (lf 17249018101))) (node (node (lf 1138699) (lf 954870335869190202) (lf 1138699) (lf 1138699)) (node (lf 133602945163411) (lf 138555109113976) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191345281055680184474) (lf 6789140486433576091660) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056415) (lf 1062964968028782640) (lf 2056415) (lf 2056415))) (node (node (lf 5570453523) (lf 138548129792016) (lf 5570453523) (lf 5570453523)) (node (lf 516151) (lf 1004423672578670604) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 7748371182666264117268) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 945870276460675140) (lf 3211559) (lf 3211559))) (node (node (lf 85837127663781805736280076) (lf 123152819290136) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 6241689613) (lf 909835982755938374) (lf 6241689613) (lf 6241689613)) (node (lf 16040714415) (lf 747687701318516772) (lf 16040714415) (lf 16040714415)) (lf 3473755))) (node (node (node (lf 7158066364012550996100) (lf 107214597963804) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736881380117200906) (lf 9150422825756193669166) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134705007206611) (lf 1098953083654111240) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846250171) (lf 8117504232420335550502) (lf 16846250171) (lf 16846250171))) (node (node (lf 1140957195) (lf 1117009268907638868) (lf 1140957195) (lf 1140957195)) (node (lf 135802102669479) (lf 9298122900026426048596) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057693) (lf 990868890009862156) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105569) (lf 8707755013380910923826) (lf 2105569) (lf 2105569))) (node (node (lf 10182981044251920580612) (lf 9298167898639304491024) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1728707) (lf 891802892548751396) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 846758097833033748) (lf 15906676901) (lf 15906676901)) (node (lf 3244337) (lf 8707854109065387671632) (lf 3244337) (lf 3244337))) (node (node (lf 6509830169) (lf 12482723868) (lf 6509830169) (lf 6509830169)) (node (lf 131405532717255) (lf 1098989367538212938) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 945846087204601892) (lf 16443662515) (lf 16443662515)) (lf 3441009))) (node (node (node (lf 11074117765) (lf 878301994572759086) (lf 11074117765) (lf 11074117765)) (node (lf 15906349197) (lf 12214730806) (lf 15906349197) (lf 15906349197)) (node (lf 999917328870719638) (lf 7674692286165279014920) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139105067245757) (lf 8707800044979138199594) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 11745239183) (lf 1135030264486920288) (lf 11745239183) (lf 11745239183)) (node (lf 1405189058262908952) (lf 9298276025712291807322) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 778327) (lf 7305757406889440149516) (lf 778327) (lf 778327)) (node (lf 3244301) (lf 1098979471933341752) (lf 3244301) (lf 3244301))) (node (node (lf 12282159239) (lf 92366493253656) (lf 12282159239) (lf 12282159239)) (node (lf 14027382921) (lf 6375899184) (lf 14027382921) (lf 14027382921)) (node (lf 2039977) (lf 7748461254658811691028) (lf 2039977) (lf 2039977)) (lf 3195205)) (node (node (lf 10773348921001831055364) (lf 1008922871206674460) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7584096337) (lf 6567671468958578475016) (lf 7584096337) (lf 7584096337)) (node (lf 136905641320661) (lf 909817289648930852) (lf 136905641320661) (lf 136905641320661)) (lf 3391869))) (node (node (node (lf 7305658333200028598407) (lf 14228676692) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130853629149326) (lf 123159530176596) (lf 130853629149326) (lf 130853629149326)) (node (lf 1549304248285167640) (lf 8707800026287440527368) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 9445872510601273245884) (lf 1098981670956531760) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 82209907429036952849072136) (lf 7895963147455695224848) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 103916399648923) (lf 1062924286098661384) (lf 103916399648923) (lf 103916399648923)) (node (lf 827427) (lf 8117477196528920117260) (lf 827427) (lf 827427)) (node (lf 3440925) (lf 7453376421863937851452) (lf 3440925) (lf 3440925))) (node (node (lf 12550627475) (lf 16643981336) (lf 12550627475) (lf 12550627475)) (node (lf 6241787979) (lf 936852082962071612) (lf 6241787979) (lf 6241787979)) (node (lf 1941613) (lf 1062930883168206868) (lf 1941613) (lf 1941613)) (lf 3408207)) (node (node (lf 127005875364007) (lf 117659019165736) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020455122562727954) (lf 7453151213295266594824) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130791) (lf 8707800041680603316260) (lf 16712130791) (lf 16712130791)) (lf 878301992559493136)))) (node (node (node (node (lf 1106053) (lf 113262784528408) (lf 1106053) (lf 1106053)) (node (lf 101716168335497) (lf 1134999473396514856) (lf 101716168335497) (lf 101716168335497)) (node (lf 5704933397) (lf 7674593206973476683784) (lf 5704933397) (lf 5704933397)) (node (lf 1153058410315284664) (lf 9002839861568947552294) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9597722763) (lf 963883583041880142) (lf 9597722763) (lf 9597722763)) (node (lf 1089971177395601554) (lf 8043735292514105196622) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810525) (lf 7674584201973245181964) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 1099008059235991600) (lf 2105473) (lf 2105473))) (node (node (lf 14161191059) (lf 927820695592353808) (lf 14161191059) (lf 14161191059)) (node (lf 12617973920) (lf 828743701672427540) (lf 12617973920) (lf 12617973920)) (node (lf 8929278100447367282850) (lf 6272640663966070390804) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506473) (lf 1062964968028782660) (lf 3506473) (lf 3506473))) (node (node (lf 1319063) (lf 11274616860) (lf 1319063) (lf 1319063)) (node (lf 12249124504285802479628) (lf 990900776048754758) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 13577380161132323242064) (lf 7674593222366639472676) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3375457))) (node (node (node (lf 2483101701) (lf 119859854393372) (lf 2483101701) (lf 2483101701)) (node (lf 12550758539) (lf 963865985285799982) (lf 12550758539) (lf 12550758539)) (node (lf 134155184283858) (lf 9002812823478508863496) (lf 134155184283858) (lf 134155184283858)) (node (lf 68727329366109) (lf 9003074048749571244070) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9731940491) (lf 1008923977362178134) (lf 9731940491) (lf 9731940491)) (node (lf 135801968320663) (lf 9298167936022699835476) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709890978005) (lf 7305712370893166362636) (lf 123709890978005) (lf 123709890978005)) (node (lf 3260675) (lf 8707800049377184710706) (lf 3260675) (lf 3260675))) (node (node (lf 116558232961156) (lf 229400) (lf 116558232961156) (lf 116558232961156)) (node (lf 12027664488512300269574) (lf 1004423674189283364) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1958119) (lf 990873288056373268) (lf 1958119) (lf 1958119)) (lf 3309875)) (node (node (lf 1843361) (lf 14630469660) (lf 1843361) (lf 1843361)) (node (lf 8781650092566125297862) (lf 1062963868517261392) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315699) (lf 801730898189238308) (lf 16846315699) (lf 16846315699)) (lf 3539313))) (node (node (node (lf 1543577607) (lf 981891932828155950) (lf 1543577607) (lf 1543577607)) (node (lf 129754989936780) (lf 116560715481146) (lf 129754989936780) (lf 129754989936780)) (node (lf 6510272597) (lf 909801896486141960) (lf 6510272597) (lf 6510272597)) (node (lf 141304224719069) (lf 936846584397054000) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11745222791) (lf 756683904919994384) (lf 11745222791) (lf 11745222791)) (node (lf 16711622839) (lf 666607518017028104) (lf 16711622839) (lf 16711622839)) (node (lf 1827031) (lf 891789696731480076) (lf 1827031) (lf 1827031)) (node (lf 3408145) (lf 8707773031077955321912) (lf 3408145) (lf 3408145))) (node (node (lf 1677910025) (lf 963865983540641816) (lf 1677910025) (lf 1677910025)) (node (lf 1663051) (lf 134148203995184) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 846758098370002964) (lf 7315742763) (lf 7315742763)) (lf 3162439)) (node (node (lf 1026913085091496068) (lf 1008926169741606940) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12396716473473078771728) (lf 7453115184498247565320) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 136905641205973) (lf 1062939679261229092) (lf 136905641205973) (lf 136905641205973)) (lf 3539325))) (node (node (node (lf 9739988966106397196292) (lf 15033983072) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 62125695688745) (lf 123159664394326) (lf 62125695688745) (lf 62125695688745)) (node (lf 104576584825608357357961242) (lf 9003001974662858768392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007735) (lf 129749620391984) (lf 1007735) (lf 1007735))) (node (node (lf 88520417976457) (lf 95667175669776) (lf 88520417976457) (lf 88520417976457)) (node (lf 138001260109995) (lf 747674510333100044) (lf 138001260109995) (lf 138001260109995)) (node (lf 942115) (lf 8707800028486463782924) (lf 942115) (lf 942115)) (node (lf 3408159) (lf 8707854098070271393852) (lf 3408159) (lf 3408159))) (node (node (lf 14698373275) (lf 1008919572671741976) (lf 14698373275) (lf 14698373275)) (node (lf 7315480645) (lf 111057050353732) (lf 7315480645) (lf 7315480645)) (node (lf 16980484331) (lf 7674755343157132083220) (lf 16980484331) (lf 16980484331)) (lf 3211601)) (node (node (lf 8486322021408760414342) (lf 136350717116456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118211795902611) (lf 9002677715489687502856) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880247) (lf 9003074047650059616292) (lf 16577880247) (lf 16577880247)) (lf 963877532305375248)))) (node (node (node (node (lf 1597573) (lf 119859854393368) (lf 1597573) (lf 1597573)) (node (lf 12416524453) (lf 113261375242286) (lf 12416524453) (lf 12416524453)) (node (lf 6241820741) (lf 765686708007419912) (lf 6241820741) (lf 6241820741)) (node (lf 8255135803) (lf 945847186716393510) (lf 8255135803) (lf 8255135803))) (node (node (lf 11476787339) (lf 113262784806990) (lf 11476787339) (lf 11476787339)) (node (lf 31339772796967) (lf 8265105228598277226574) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369947) (lf 747674508521160716) (lf 8389369947) (lf 8389369947)) (node (lf 8658034801) (lf 891810587452407858) (lf 8658034801) (lf 8658034801))) (node (node (lf 14161240211) (lf 9298113855443775946768) (lf 14161240211) (lf 14161240211)) (node (lf 17181376672) (lf 1004413777510744084) (lf 17181376672) (lf 17181376672)) (node (lf 7315693605) (lf 7453232284685629177876) (lf 7315693605) (lf 7315693605)) (node (lf 3260715) (lf 1099008059235991620) (lf 3260715) (lf 3260715))) (node (node (lf 1269903) (lf 963862685005709340) (lf 1269903) (lf 1269903)) (node (lf 43435743043599) (lf 936859779543466058) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132188794928) (lf 765702101170208804) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3490145))) (node (node (node (lf 4630618117) (lf 136352529055772) (lf 4630618117) (lf 4630618117)) (node (lf 11476967565) (lf 9150593962542034059310) (lf 11476967565) (lf 11476967565)) (node (lf 1761367) (lf 7453313342881852227592) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419804) (lf 1062942977795948586) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1140973575) (lf 1008926174237950042) (lf 1140973575) (lf 1140973575)) (node (lf 1107986675685179542) (lf 1008923971792142422) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123160135155924) (lf 828739301813977100) (lf 123160135155924) (lf 123160135155924)) (node (lf 3350935) (lf 9003001997752602951730) (lf 3350935) (lf 3350935))) (node (node (lf 14228299908) (lf 136347495137304) (lf 14228299908) (lf 14228299908)) (node (lf 14430101703) (lf 91265841004582) (lf 14430101703) (lf 14430101703)) (node (lf 16040911047) (lf 7305712375291212873748) (lf 16040911047) (lf 16040911047)) (lf 3277113)) (node (node (lf 417827) (lf 16912449564) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 1098993765584724050) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329415253) (lf 7305739405685070168100) (lf 68727329415253) (lf 68727329415253)) (lf 3252619))) (node (node (node (lf 9597689991) (lf 12214255651) (lf 9597689991) (lf 9597689991)) (node (lf 26941189349415) (lf 136351925076026) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510272537) (lf 1098953083654275080) (lf 6510272537) (lf 6510272537)) (node (lf 139104664527037) (lf 101159633616944) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 26939175854093) (lf 1008885487810838544) (lf 26939175854093) (lf 26939175854093)) (node (lf 33539064487979) (lf 122604673859592) (lf 33539064487979) (lf 33539064487979)) (node (lf 141302345474257) (lf 990868890010025996) (lf 141302345474257) (lf 141302345474257)) (node (lf 3178773) (lf 9002947957855609290808) (lf 3178773) (lf 3178773))) (node (node (lf 3825410069) (lf 12214255640) (lf 3825410069) (lf 3825410069)) (node (lf 120410416439435) (lf 1098976173398679602) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726091) (lf 7748479269057321205780) (lf 15906726091) (lf 15906726091)) (lf 3293511)) (node (node (lf 88858040197222780681601030) (lf 1135043453861691420) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15101206673) (lf 6051198663690790535176) (lf 15101206673) (lf 15101206673)) (node (lf 1135043461982863572) (lf 8117459195324550135844) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3473791))) (node (node (node (lf 9740061028098951421956) (lf 16913031292) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1369155862660497448) (lf 14630649946) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 121510733439131) (lf 6936642381429482881036) (lf 121510733439131) (lf 121510733439131)) (node (lf 974943) (lf 936859778536783920) (lf 974943) (lf 974943))) (node (node (lf 7674566190327676371080) (lf 102264245534736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1126002723126591642) (lf 122604942295052) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990885) (lf 9003074034455920082956) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 945864778902454340) (lf 3522847) (lf 3522847))) (node (node (lf 33537319477269) (lf 116555749425176) (lf 33537319477269) (lf 33537319477269)) (node (lf 7315480589) (lf 122609505796164) (lf 7315480589) (lf 7315480589)) (node (lf 7584211047) (lf 8707800032884510294036) (lf 7584211047) (lf 7584211047)) (lf 3293523)) (node (node (lf 31338833174565) (lf 8265069178910537269288) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410953375891) (lf 6936714436824497684488) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150697582724241866934) (lf 91264028901414) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 89619862257680)))) (node (node (node (node (lf 1204363) (lf 136352529055768) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 123156980039726) (lf 1400875) (lf 1400875)) (node (lf 5704818709) (lf 74771354484744) (lf 5704818709) (lf 5704818709)) (node (lf 16980598971) (lf 8707755006783841157158) (lf 16980598971) (lf 16980598971))) (node (node (lf 13624500363) (lf 981901280086278228) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407757334) (lf 9150593980134220103758) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057749) (lf 846753699786522636) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050849) (lf 990889780730953778) (lf 17249050849) (lf 17249050849))) (node (node (lf 15944596496389) (lf 9298122862643030704144) (lf 15944596496389) (lf 15944596496389)) (node (lf 614467) (lf 1062930883168428052) (lf 614467) (lf 614467)) (node (lf 1941733) (lf 6789167512429386874900) (lf 1941733) (lf 1941733)) (node (lf 3440943) (lf 8707809069770579001418) (lf 3440943) (lf 3440943))) (node (node (lf 2214830105) (lf 1134999473395925020) (lf 2214830105) (lf 2214830105)) (node (lf 114912858300615) (lf 990902975072010314) (lf 114912858300615) (lf 114912858300615)) (node (lf 7718199347) (lf 90164517273636) (lf 7718199347) (lf 7718199347)) (lf 3309923))) (node (node (node (lf 9463472261) (lf 1008898686447255592) (lf 9463472261) (lf 9463472261)) (node (lf 15906201741) (lf 113261912113206) (lf 15906201741) (lf 15906201741)) (node (lf 5839052823) (lf 8707691939896383438856) (lf 5839052823) (lf 5839052823)) (node (lf 114852565098911132447113276) (lf 891806189405896746) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5301723143) (lf 1135026965952036954) (lf 5301723143) (lf 5301723143)) (node (lf 66524279136297) (lf 9298276023513268551766) (lf 66524279136297) (lf 66524279136297)) (node (lf 138553499295956) (lf 8117396131735627300876) (lf 138553499295956) (lf 138553499295956)) (node (lf 3260681) (lf 936849882932084792) (lf 3260681) (lf 3260681))) (node (node (lf 3691192343) (lf 837761893560287256) (lf 3691192343) (lf 3691192343)) (node (lf 14430036103) (lf 1098969576328912934) (lf 14430036103) (lf 14430036103)) (node (lf 2040039) (lf 828743699860488212) (lf 2040039) (lf 2040039)) (lf 3522875)) (node (node (lf 1466531) (lf 981897974504865820) (lf 1466531) (lf 1466531)) (node (lf 5436465169) (lf 1099008059235991647) (lf 5436465169) (lf 5436465169)) (node (lf 13724918087124272316500) (lf 8117396144929766834212) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3449251))) (node (node (node (lf 13355835527) (lf 13087752250) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 13825343566) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120868889) (lf 8707773004689676255240) (lf 8120868889) (lf 8120868889)) (node (lf 9445872513900345131196) (lf 909830483788398640) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 44533509398541) (lf 1116971880478375952) (lf 44533509398541) (lf 44533509398541)) (node (lf 67623924949035) (lf 936823495659749384) (lf 67623924949035) (lf 67623924949035)) (node (lf 1153045214564843680) (lf 7674737324360576057356) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326229) (lf 909830483788464188) (lf 3326229) (lf 3326229))) (node (node (lf 1269787) (lf 14362001432) (lf 1269787) (lf 1269787)) (node (lf 1053955576127045770) (lf 1062950674377728056) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846250187) (lf 909808493555908628) (lf 16846250187) (lf 16846250187)) (lf 3342667)) (node (node (lf 96218610196615) (lf 100066832859176) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033618214931) (lf 6789068426640514777096) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023543) (lf 8117477209723059650596) (lf 2023543) (lf 2023543)) (lf 878297594512916496))) (node (node (node (lf 92918464454789) (lf 107214598438966) (lf 92918464454789) (lf 92918464454789)) (node (lf 63225878470707) (lf 136354475212896) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003407855819) (lf 8117234002149041668108) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105583) (lf 945870276460675120) (lf 2105583) (lf 2105583))) (node (node (lf 1204243) (lf 119856431841296) (lf 1204243) (lf 1204243)) (node (lf 16980091067) (lf 1004413776973873164) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 6936714443421567451156) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 945866977925742660) (lf 3260709) (lf 3260709))) (node (node (lf 51131384569869) (lf 1117010363385823256) (lf 51131384569869) (lf 51131384569869)) (node (lf 7315628113) (lf 122610311200836) (lf 7315628113) (lf 7315628113)) (node (lf 16040943823) (lf 9002956945263654748180) (lf 16040943823) (lf 16040943823)) (lf 3277145)) (node (node (lf 31338833174537) (lf 8265105207707556298792) (lf 31338833174537) (lf 31338833174537)) (node (lf 8043744303020015894674) (lf 8117306057544056471560) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710259515448) (lf 1098969576328527910) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 13086457880))))) (node (node (node (node (node (lf 155655) (lf 1597464) (lf 155655) (lf 155655)) (node (lf 10920724719606218145828) (lf 1008898683024703528) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 6241820755) (lf 6936723444023752441864) (lf 6241820755) (lf 6241820755)) (node (lf 141303956283577) (lf 828753595465138214) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 2885787659) (lf 963877535123947578) (lf 2885787659) (lf 2885787659)) (node (lf 133603213598867) (lf 8265123229802647207990) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675162) (lf 738667309266403340) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 1098993765584617520) (lf 2023663) (lf 2023663))) (node (node (lf 10134659219) (lf 9150422809263519252496) (lf 10134659219) (lf 10134659219)) (node (lf 516143) (lf 1062926485121916940) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 8117306064141126238228) (lf 1925283) (lf 1925283)) (node (lf 3227943) (lf 990906273405468740) (lf 3227943) (lf 3227943))) (node (node (lf 221199) (lf 1117015860944044056) (lf 221199) (lf 221199)) (node (lf 7315431437) (lf 1004413780866187334) (lf 7315431437) (lf 7315431437)) (node (lf 1076488969238724782) (lf 6789149506826970382372) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3490139))) (node (node (node (lf 1089541) (lf 113262784528412) (lf 1089541) (lf 1089541)) (node (lf 12550791339) (lf 7896161322331974303790) (lf 12550791339) (lf 12550791339)) (node (lf 121510330785941) (lf 6789203534629336137736) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846119099) (lf 8707800042780114944038) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944059559941) (lf 1135023667417153620) (lf 15944059559941) (lf 15944059559941)) (node (lf 100617327796375) (lf 8265123246295321624660) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820701) (lf 1062926485121531916) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 9002902918560800620594) (lf 3162371) (lf 3162371))) (node (node (lf 10182981046450943836164) (lf 1134986279256981520) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11953940565910645915652) (lf 909817291058266148) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547813) (lf 81368424251412) (lf 16443547813) (lf 16443547813)) (node (lf 3162419) (lf 9003002014245277368400) (lf 3162419) (lf 3162419))) (node (node (lf 6509830161) (lf 13825064988) (lf 6509830161) (lf 6509830161)) (node (lf 113813078204559) (lf 945870277333106768) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 990882084149395492) (lf 16577880275) (lf 16577880275)) (lf 3457393))) (node (node (node (lf 11074183301) (lf 927848737299611694) (lf 11074183301) (lf 11074183301)) (node (lf 103365502861452) (lf 136351656640566) (lf 103365502861452) (lf 103365502861452)) (node (lf 1108007568553951382) (lf 8707709954294892953608) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067180253) (lf 9003074050948594499626) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 13892722831) (lf 136352529055856) (lf 13892722831) (lf 13892722831)) (node (lf 11511308765289750265880) (lf 1117015860944175200) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 778319) (lf 7453331359479384997900) (lf 778319) (lf 778319)) (node (lf 3260685) (lf 8707755016679445807160) (lf 3260685) (lf 3260685))) (node (node (lf 14429642887) (lf 1116985074618007576) (lf 14429642887) (lf 14429642887)) (node (lf 1630345) (lf 14965833776) (lf 1630345) (lf 1630345)) (node (lf 136354878750888) (lf 8117396136133673811988) (lf 136354878750888) (lf 136354878750888)) (lf 3260741)) (node (node (lf 1315106069256880132) (lf 1135023662652096540) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6510223377) (lf 6789032397843495747592) (lf 6510223377) (lf 6510223377)) (node (lf 139104664576213) (lf 936838887815807012) (lf 139104664576213) (lf 139104664576213)) (lf 3416479))) (node (node (node (lf 1122313) (lf 14362894422) (lf 1122313) (lf 1122313)) (node (lf 130853629116558) (lf 14227996756) (lf 130853629116558) (lf 130853629116558)) (node (lf 1549304248956256280) (lf 9002947931467330224136) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1056891) (lf 111055641018416) (lf 1056891) (lf 1056891))) (node (node (lf 82209907429036952849055752) (lf 8264898028930557345808) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 138001394393267) (lf 1098953083654496264) (lf 138001394393267) (lf 138001394393267)) (node (lf 876647) (lf 8707773006888699510796) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 7748542341442337062972) (lf 3490077) (lf 3490077))) (node (node (lf 14698111123) (lf 16912449560) (lf 14698111123) (lf 14698111123)) (node (lf 7315529803) (lf 1098981670956818492) (lf 7315529803) (lf 7315529803)) (node (lf 68727060930661) (lf 1098959680724041748) (lf 68727060930661) (lf 68727060930661)) (lf 3457359)) (node (node (lf 6715398561535624495238) (lf 119858042454056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102158438020456222074355730) (lf 7674512142180183867400) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130775) (lf 9002947946860493013028) (lf 16712130775) (lf 16712130775)) (lf 927831143100301328)))) (node (node (node (node (lf 1138821) (lf 116561319460888) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 9298275998224501112872) (lf 12416524455) (lf 12416524455)) (node (lf 64327135158341) (lf 8117315064743311228936) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 8707709970787567370278) (lf 2056315) (lf 2056315))) (node (node (lf 10403029131) (lf 1008919577168183374) (lf 10403029131) (lf 10403029131)) (node (lf 1089973376418857106) (lf 8265096221399022469198) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510321755) (lf 7748371178268217606156) (lf 6510321755) (lf 6510321755)) (node (lf 8658067577) (lf 828760192534904882) (lf 8658067577) (lf 8658067577))) (node (node (lf 12013723795) (lf 9298086833846011674640) (lf 12013723795) (lf 12013723795)) (node (lf 17181409464) (lf 81370236354580) (lf 17181409464) (lf 17181409464)) (node (lf 1876069) (lf 747678905225494548) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 1098993765584617540) (lf 3162411) (lf 3162411))) (node (node (lf 1319055) (lf 837761893560287260) (lf 1319055) (lf 1319055)) (node (lf 12249124504285802430476) (lf 1004423676470984774) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 13577312605488510795824) (lf 8117315080136474017828) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3408225))) (node (node (node (lf 4630585349) (lf 123151745048604) (lf 4630585349) (lf 4630585349)) (node (lf 15772115115) (lf 9150548926545760272430) (lf 15772115115) (lf 15772115115)) (node (lf 120960574963860) (lf 6936804508817045258248) (lf 120960574963860) (lf 120960574963860)) (node (lf 68727329366077) (lf 93463052156970) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 9731940485) (lf 117660831318102) (lf 9731940485) (lf 9731940485)) (node (lf 828762948696850582) (lf 1117009263874408532) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 139103322218715) (lf 7748434228663000907788) (lf 139103322218715) (lf 139103322218715)) (node (lf 3285391) (lf 9002947954557074407474) (lf 3285391) (lf 3285391))) (node (node (lf 14228299922) (lf 117653515763736) (lf 14228299922) (lf 14228299922)) (node (lf 12027736546106338197510) (lf 1062939679261450276) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023655) (lf 1062930883168043028) (lf 2023655) (lf 2023655)) (lf 3359031)) (node (node (lf 303139) (lf 15033171996) (lf 303139) (lf 303139)) (node (lf 8191291231262545068174) (lf 1098992666073096272) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16309182643) (lf 7674647265562168016932) (lf 16309182643) (lf 16309182643)) (lf 3178869))) (node (node (node (lf 2617319431) (lf 1008901984982138926) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877562298508) (lf 119859250413626) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8120885333) (lf 936823494653018120) (lf 8120885333) (lf 8120885333)) (node (lf 141304224719037) (lf 990889780730806320) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 13892706439) (lf 9663873040) (lf 13892706439) (lf 13892706439)) (node (lf 16711622825) (lf 747672311309844488) (lf 16711622825) (lf 16711622825)) (node (lf 1827023) (lf 909804095509397516) (lf 1827023) (lf 1827023)) (node (lf 3457297) (lf 7748569360841078079544) (lf 3457297) (lf 3457297))) (node (node (lf 2214797333) (lf 1008901980485435416) (lf 2214797333) (lf 2214797333)) (node (lf 6107553867) (lf 97862910771250) (lf 6107553867) (lf 6107553867)) (node (lf 7181262891) (lf 7305757411287486660628) (lf 7181262891) (lf 7181262891)) (lf 3211591)) (node (node (lf 1368103) (lf 1135026961187029020) (lf 1368103) (lf 1368103)) (node (lf 15101206735) (lf 7674476113383164837896) (lf 15101206735) (lf 15101206735)) (node (lf 139104664461525) (lf 1098968476817063972) (lf 139104664461525) (lf 139104664461525)) (lf 3359103))) (node (node (node (lf 9740061023700435124228) (lf 1335408) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62125695688721) (lf 14362214486) (lf 62125695688721) (lf 62125695688721)) (node (lf 104576584825608357357895706) (lf 9003074032256896827400) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007727) (lf 134148203774000) (lf 1007727) (lf 1007727))) (node (node (lf 114908697043081) (lf 7822203192758487072784) (lf 114908697043081) (lf 114908697043081)) (node (lf 846779546229620890) (lf 828739303625916428) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 106994141370981130044981282) (lf 8707809035685718540300) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440927) (lf 9003074060844199149628) (lf 3440927) (lf 3440927))) (node (node (lf 981886983751221386) (lf 113257214492696) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5033730061) (lf 122609103093828) (lf 5033730061) (lf 5033730061)) (node (lf 16980484325) (lf 8707773011286746021908) (lf 16980484325) (lf 16980484325)) (lf 3162451)) (node (node (lf 8486322024707295297670) (lf 138549740404776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605361361107) (lf 6125057697579801018376) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781975) (lf 765703200681836582) (lf 16577781975) (lf 16577781975)) (lf 981891930814890000)))) (node (node (node (node (lf 1138823) (lf 123156241842200) (lf 1138823) (lf 1138823)) (node (lf 11342749833) (lf 116559910174766) (lf 11342749833) (lf 11342749833)) (node (lf 7852499029) (lf 8707628889501600137224) (lf 7852499029) (lf 7852499029)) (node (lf 16980599027) (lf 990883183661187110) (lf 16980599027) (lf 16980599027))) (node (node (lf 13624270987) (lf 1117005970372755534) (lf 13624270987) (lf 13624270987)) (node (lf 30239992635415) (lf 963883577471844430) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869853) (lf 7674593209172499939340) (lf 6241869853) (lf 6241869853)) (node (lf 8658034785) (lf 909824986230325298) (lf 8658034785) (lf 8658034785))) (node (node (lf 14161436819) (lf 8265105194513416765456) (lf 14161436819) (lf 14161436819)) (node (lf 1597507) (lf 936830092729516052) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 7748380189865518874644) (lf 7852564549) (lf 7852564549)) (node (lf 3309867) (lf 8707773038774536716358) (lf 3309867) (lf 3309867))) (node (node (lf 1237135) (lf 981877083783626780) (lf 1237135) (lf 1237135)) (node (lf 100949364644900102929465414) (lf 1004417079669555274) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1990771) (lf 8707628904894762926116) (lf 1990771) (lf 1990771)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 138551552344092) (lf 2483200005) (lf 2483200005)) (node (lf 15906201765) (lf 1135002771931398190) (lf 15906201765) (lf 15906201765)) (node (lf 5839151175) (lf 7674674271766769500168) (lf 5839151175) (lf 5839151175)) (node (lf 114852675792889672658419772) (lf 801734196724121642) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3154255887) (lf 1008926176385433690) (lf 3154255887) (lf 3154255887)) (node (lf 1107986125593821334) (lf 9150593984532266614870) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1135030266232520916) (lf 7453313345080875483148) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3178761) (lf 9003074055346641010738) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 138546786828312) (lf 1237015) (lf 1237015)) (node (lf 15503843527) (lf 909818390569893926) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 7748434233061047418900) (lf 16040911015) (lf 16040911015)) (lf 3326265)) (node (node (lf 1351843) (lf 954865381221548060) (lf 1351843) (lf 1351843)) (node (lf 1712209) (lf 1062970465587028060) (lf 1712209) (lf 1712209)) (node (lf 68727597867109) (lf 7453313358275015016484) (lf 68727597867109) (lf 68727597867109)) (lf 3375481))) (node (node (node (lf 10134560903) (lf 12215148598) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122169870) (lf 138550948364346) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8120885273) (lf 8707754990291166740488) (lf 8120885273) (lf 8120885273)) (node (lf 139104664395965) (lf 936849882931986480) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 26939175854089) (lf 1116971880478343184) (lf 26939175854089) (lf 26939175854089)) (node (lf 33539064487963) (lf 891787499385962504) (lf 33539064487963) (lf 33539064487963)) (node (lf 123709890896033) (lf 1062926485121695756) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195157) (lf 9002956965054864048184) (lf 3195157) (lf 3195157))) (node (node (lf 2214797321) (lf 12482723864) (lf 2214797321) (lf 2214797321)) (node (lf 129206509461643) (lf 101161445654584) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906726059) (lf 8117414150532183326740) (lf 15906726059) (lf 15906726059)) (lf 3342663)) (node (node (lf 88859811084653856798556166) (lf 95668786282536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123159329751184) (lf 6124985639985762959368) (lf 123159329751184) (lf 123159329751184)) (node (lf 1117027414004498644) (lf 8707755005684329529380) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 3506559))) (node (node (node (lf 92918464454791) (lf 954870335600754742) (lf 92918464454791) (lf 92918464454791)) (node (lf 11216124826914795094032) (lf 136354072559706) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 138003542139083) (lf 666609715228344332) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138689183988937637950) (lf 990902974870536240) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 936836693155233932) (lf 113259361976336) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1548349) (lf 891789698409218060) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 6125057704176870785044) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 990900775847247940) (lf 3178789) (lf 3178789))) (node (node (lf 33537050976269) (lf 1117009263874179096) (lf 33537050976269) (lf 33537050976269)) (node (lf 6241787973) (lf 115454224400447) (lf 6241787973) (lf 6241787973)) (node (lf 7584211023) (lf 9002947938064399990804) (lf 7584211023) (lf 7584211023)) (lf 3342675)) (node (node (lf 22542605918217) (lf 927833889731887144) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605092909203) (lf 738665110243147784) (lf 133605092909203) (lf 133605092909203)) (node (lf 2039929) (lf 936839987327270950) (lf 2039929) (lf 2039929)) (lf 107212048302096)))) (node (node (node (node (lf 1335435) (lf 138551552344088) (lf 1335435) (lf 1335435)) (node (lf 10994520702000933650442) (lf 11677859886) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7852433429) (lf 936823494652854280) (lf 7852433429) (lf 7852433429)) (node (lf 16846315739) (lf 7674755353052736733222) (lf 16846315739) (lf 16846315739))) (node (node (lf 7453250302387237781643) (lf 1008922875703066708) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730988573316399126) (lf 8265105231896812109908) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332555767837) (lf 76970377740300) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105597) (lf 1062947375842623538) (lf 2105597) (lf 2105597))) (node (node (lf 46731190542357) (lf 8265123208911926280208) (lf 46731190542357) (lf 46731190542357)) (node (lf 680003) (lf 1098959680724262932) (lf 680003) (lf 680003)) (node (lf 2007269) (lf 8707628896098669903892) (lf 2007269) (lf 2007269)) (node (lf 3506479) (lf 8707854105766852788298) (lf 3506479) (lf 3506479))) (node (node (lf 2214830097) (lf 11677319196) (lf 2214830097) (lf 2214830097)) (node (lf 131405666967755) (lf 1004423676739420234) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577896691) (lf 891802890870849572) (lf 16577896691) (lf 16577896691)) (lf 3342691))) (node (node (node (lf 10000343173) (lf 11677319203) (lf 10000343173) (lf 10000343173)) (node (lf 12684927117) (lf 116560447045686) (lf 12684927117) (lf 12684927117)) (node (lf 135804116164807) (lf 9002839845076273135624) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792886373586534460) (lf 909820588183814186) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5301985295) (lf 123156241973344) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136281) (lf 1008926170815397978) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 8707691942095406694412) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 945857082321043512) (lf 3293449) (lf 3293449))) (node (node (lf 5838675991) (lf 954855485616750616) (lf 5838675991) (lf 5838675991)) (node (lf 127008023109831) (lf 93464864260138) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892521) (lf 7305739396888977145876) (lf 1892521) (lf 1892521)) (lf 3350935)) (node (node (lf 1351717) (lf 1008919572671741980) (lf 1351717) (lf 1351717)) (node (lf 62128917192783) (lf 5460866824533992112136) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936101522781798484) (lf 8707691955289546227748) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3187075))) (node (node (node (lf 11208417415) (lf 13826023502) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 136353267253326) (lf 131403384971407) (lf 131403384971407)) (node (lf 8120967193) (lf 9002920909869565952008) (lf 8120967193) (lf 8120967193)) (node (lf 9445872513900345000124) (lf 936852081955274800) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 26940249612297) (lf 92368640737296) (lf 26940249612297) (lf 26940249612297)) (node (lf 94905178124558541550665754) (lf 945830694914506760) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 8707754992490189996044) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 936852081955340348) (lf 3424537) (lf 3424537))) (node (node (lf 3959660571) (lf 14630469656) (lf 3959660571) (lf 3959660571)) (node (lf 1053962173196812426) (lf 1098979471933562936) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250155) (lf 936830091722784788) (lf 16846250155) (lf 16846250155)) (lf 3391821)) (node (node (lf 127005338443943) (lf 102265856147496) (lf 127005338443943) (lf 127005338443943)) (node (lf 102158438020456222141603906) (lf 6936642379230459625480) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147479) (lf 8707773020082839044132) (lf 8121147479) (lf 8121147479)) (lf 9663963152))) (node (node (node (lf 11342520453) (lf 1116999922186387510) (lf 11342520453) (lf 11342520453)) (node (lf 11289920813158002606098) (lf 138553498501216) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 120410684874907) (lf 8707529812508821061644) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105567) (lf 990906273405468720) (lf 2105567) (lf 2105567))) (node (node (lf 1543675923) (lf 123154966773776) (lf 1543675923) (lf 1543675923)) (node (lf 16980091067) (lf 936825694683004940) (lf 16980091067) (lf 16980091067)) (node (lf 1892547) (lf 7305649324896429572116) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 990902974870536260) (lf 3309861) (lf 3309861))) (node (node (lf 85835946946058649289785356) (lf 1135024762163740696) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 6241787917) (lf 129749620613188) (lf 6241787917) (lf 6241787917)) (node (lf 16040943791) (lf 8707854076080038838292) (lf 16040943791) (lf 16040943791)) (lf 3293529)) (node (node (lf 31339370061861) (lf 963862686750916648) (lf 31339370061861) (lf 31339370061861)) (node (lf 8929188018558074372242) (lf 8707601867903835865096) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130805) (lf 6789203551122010554406) (lf 16712130805) (lf 16712130805)) (lf 107213658325016))))))
set_option maxRecDepth 524288 in
private def p26632 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f627f7c54f1fdd3f760d48fdc9f6b0c8c7da4fbd8b5e3ef27c4c3231f113e7e1918f9e9edf0c6c7b74f8789963e1a1dac4cf0769120e265848286c30c8c1b0435b86460d6a1acc32306b10ebe26783ae875b133c1d643b3899e0eca1fdc32507f507b60dc81ec83d306e40f441ef837207ba144c1bd05110a360de828c88070c9420143fd864a0ff20f3c1b903cd112e266844a889313342244447899a111a148c1bd05210a2e0de828a851f06f41474231837608c21a0c32106810d76191835c86bf0c8c1af4401864a1002221c4cd08851116266844489b7132426d448b8996122a243c4cb090d121626584848913132c24444d989921362817c321205d413e29381cc9eab13347aa4f79837a3de27a5c1b91e95413601f90110255412e28f85d2824f040413f8fd1024d1ef608f8a688dbf1ef436f504983ce07b429b8264a08f14cc0f65045821a04ca821c261019a031404146ed8dda0622820c53303d540fe01c8326a07b3f9c193503b8a3e151c81cc4fd0ba51cc63de8730a06f05dc5e850358b7a40ce19387b38e921eca70dc1012039345e68b8e1aa06305ac09a502f80c614ec1a0502d819a0324012432786320c9a815c4b309b53856205841f0836358268bd02b1a2e108c70a502b8826103c689502982be060a813c1a10f32060c374c7410dd1409622e8459089e25e23ddc7bd0f75408e2998546a043016401f808299d30db41c38ce8a03f359c2068f0ea03b0c6401c81251fce0c9a80dc325086138a626685ef0676112270dcd1b1c52104470d4e879cde34c42088e86a0330c8c2b0850ca02f153404384ef04461e7c38cc73f0e3140560868400a027005400d8082a0230064041500f8cfa1544330500d80b207b2805c5390a6e1a2a13fc1b504fd0ffe192810d07fd402630e82f0a00f0c941ff46bf8f161afa3acc1b90a6607a238dc5930eb21c6a12cc0b704b1401630e82f2a007098c2c1c5830afe1432800c43708c93ffe06c88cc9ffb06cc04382249ff71a9418a4ff99ff23fec66a836d19e13fee7fc8ffb06d6335a7fdc3711ff3339c6728383199d3fde1bf837b06d23bfa06ec0dd1832036c64d40dd81ba03845e34ff5808e04aa7f9c6910c713fc61b9836f1e213fbe0d9808b04493fb62ea85a3085d1d263c587489fd7149c2e94fe99ea6049236dc78b0db53f9e3a586dd8e7e1b722edc53b0bb53f9628e85331f513f8e35281ad06213f8634f86609fbf1a940d6831284af15e4183826f016e095a7eec0c501ed3f6e34f83129fb3130434c83cb09a53f5e0d483129fab1c3c37b4fd38b36107c080812504fe3f4639386d49f9f3ea434d868a89bb1a9426e4fcd8c06182c3454fcb82a6107c0924fc98116088a7e3c22904560d7a393c7bf0e4d3f160a98d26839b06dc02381cc89bb13240d684dc9b9f373c28c85151e29373e6e685111b9d3f0e10081fb1b113f066ce81f71be93ca67e08f090a2e3ca27e0c5110a263c2a7dfc50d0b8615c27dec11708050a6e182829a9f771ae43a24fb98642017406883409f6f0a842ed4fb581260d6a7d9c7d10e353ec667c81f71a1d3ebe26084d303023eb63c786e38f8e1b8a7d5c7590ec53ea630c86170a193e9e0d48fa5818a03e27d1cda31bee07dc60f4fa18ab2161a0f5c1b903d53e7e049835c8bb706e42ed4f9d9d020db473a4f9b8d460b3418a4f8d9f363c247c68efa9f373e6c1b7836d19d93e6e78d838719c13e662ae835d06b2007c30f850c9f2f07dc6f24c5b989e31941b68c5a9f2b147c30485469f27061c0714f91864206a407c805d018e0d0207dc1a901f53e3e0b0846e9f1b0dd41b68cd09f1715e413685928763133c06883b09f13024c1af4f878c3e0fbc2434f859f0a3c241c28cec9f0b0e0c1c48cd09f0733ac79283871e0d1e563cb87949f0306a407c4f7f8d46185c2e18f7d860219727bdc1cd008e10ca7bcc5af022e0a327bbc0c51eeb06a40794f738b3e14342f285d69ee3108c08081269edf14ac02983309edb07dc7b5c1c51ed301bc7b3c6f90d731f0435c4f6582163d827b1c1ab0d4a0f547a64f61808604aa7afc6a90e85108631684210b7d071e0d78033038d3d760d781c69eb718bc2df4f598be605241594f578a32071a7aac5f30292111a7a9c6fd0db31e8436c4f518bfe18143454f4f831e06341338687056904d630d8486825f04d4008812e9e9b132426e4f4786463d1a7a5c533041e0a8c02f81ec9e933d0c0954f478ac202741ae4f458a1a161c2d0868a9e87042408381989e831c9c3df87ae876316141d84665899e16141da46638cc619e43324f31837a3cc2385c4cf07611ad635a870a8eab1e2c3aa47598fa21e8a3a6c7bf0eb11aa6354874c9c7f06dc0e6470f8f7e1c3a3b9c3711cd51cde35a87368e9f15342a58e3e8d5f1abc3b9472b8d5e1caa355c6ab0e9d327664e8241194d1c1638287c10e211c0e3df87029e7f1ca4389c7b50e253cf60d284c1078e01a42698f3b81ce3ce63c986cf8f521b3a0a3c143028e009279bc1450282009279ac4cb018e030c01283f1090e12142ae835c8bb7018c0f6407d80ee01f401245d58bb613d42ea497d88b61164226897c9e670e0c6314f31821616941464f2f9e5e3b341c38eba9e5f0dd41b78ec29dbb0e1c76e41c5835e0712796c05b00be0662795c043026535e620484151af1) (q (ReplayFast.packedGroup 6 0x19f42b585910cde15dc2bc863b14be288417c80c720f508361068266a11f0be484750bd83523f6a378c6cf0de142ee3c18764a17319ec3408660a16f329464f836b194142d6105904ea1670dbc73650b18bd61a2a857c34f215b15ec1cc50ab8c420bc42d4c5a90d1542a67ec87930f4e163a853c67d04cd429607381a721473f7c53e50a1a1420e141b98e66a14339ac1b78e76a13f1894179509d8ad6426284dc5790f1a1e4c7d987a704ae164410e85650499426605b8579203d41b62cf85d69e7b3cf40738fdea0a7067c84b82f920d93cf682989ed136629f4251890301522a0413886991e7a259283dd07b14a9414e4d98a7d12062a041eb86739f262a14073869f06260c3c4b2818f05720b2c523867304de28842c2820f04cd19ce09e84a31fb21e4c3d386cf0f221cc434c80a9033e038c05b8a210b0a099c0e7829d0ce6164a7c9c4a31fb21e4c3d386cf0f1e1b8c3c687391f661a64054856b1f2609bc51080d10b0a41ec52a82f920a53e4e0cf8f9301c6164417c80b3016e15cc52a907b1441425e252869309a5425611386790cfa0bcc0ca907a9f171e4c3d38f8aa127039c24684930cc2186c53b5091a0f61a0c1795053894a057c3098faf20a602842b280e7049a087412b8a21044e29540af908f8c260b82829c69920a63f62846c7010e95422e30a834f08dd422679b82b481cf0c0407350878c4e122a073c0e71501421612280faa10702bc0568024a103122c24483e90979084e11f821301f541b60af84a503421e3c37180a90309039e4d98a8501ce29f4252869303420bdc1e2856b20da134a833c57720cd41fe02180b081cf1a94073507d818a41ee113826481cf2a0426e8a8501ce26ca832c56b0d2212ac0b08611069e18ec832846e81cf15ac34884ab01ce0bdc0d6831505f60b2c52a8965148e0c0c0af8613033a04f431d87cb0f861b9c39c818505c20284054821d12060f4c52f84c7031202cc05f80f31442083413050798dc61bb283bc63b0f9b1ba43e65075810203ea839c0c701f141c60b1846ea0df414c2694f939f260612834c57707311b36308846e81cf039c8348301150229f41e2868d0d9a2a12836c78f0f6218ec30982fb14a941a635280e6a0cb1cfc3e54faf834241a23e3c7ab0b2519a608f81828b2b1a1c224458f8b2a19a42c740e79502039c53e87c706022a123e3c3c50d321b3617b856b09421b3426986d1834a2592366c78f0f261ec43d3863b0cde1632073ca8113da41b436889b305ee417c481819f01520f2407386cd0dc60bf40d68a550f8e4192073cfaf01cd1b465408a850ad61a4483689ed05ee26cc2558965033a417c48180a9079201a407386cd0da21ec43d5863b0cde1642836c9ed04e2417c481506b818a0992020c0411c7d41a67ec8fad0309419e05c8398a0cb057c0c250639cd60dec652506186f2327a534c1851f5a134a3e3c7c7094e29a282fc3d520bb06ac7a6505b8aee164a82cc58504c93a1e70a8e86a0af1abc3a3505586de371a829c63b0f621e3a37ac7190de941260238fc280af396472a83871935015602a80570331411e35886f2a06b14742a34f3b87963cec7ec502b83121e7280fc0e30b221b4e36987aca02f005c0414ff18a2e40d27f2c33508913f4e30887a89f9702e40724fc9819209827e3c0411f87148471f4fc18f4e164239ec73d0f313efe08b85af051d3ebe03489649f3318e4288863a9e6b030479a4f8f8366405a7c2c5231f7d3e0e0dc90489ef706e48234f71836a3f4a7b6c1a11f5d3d5e0168f6c8faf06dc7bd47d59c2a407a3e9cfc31f811f460158fca8843144421047cf9f0a3e0a3e3c4c920551f161ba8ff084b30c1c12c47c183723f923dfc54f1f911ed61918fc68f53130c7c74797806e3d5a3c5c5191eb91e1e1918f988e8300e47b841c1835e0702110c1b3044108960d98224844706cc1114351863a0d42269c4c109a50cae18d832a86630c6c198429d860a0a720ecc1b103b1075e0d881d683ab06c40ea429f860a0a7a0e1c1af0385087e0d9821e850306d414043e3863e0f8a196c31b06590cbe18d832e86670c6c19943df863e0f7a1f3c31f07cd0f8618f83e088d7130c235446f898611ba1ccc4c707311bbe3a086ee8e7b1d0439e46d38e821b4a0c4c79703111b9e3cb86e68ec31e5c3b047698f2e1da239fc7970f0d1b463cb86d080171cfc00547018e7e1c02360c73f0d811ac63c586b08eff1e2c3bf46c98f161b223bac78b0ee91e9e3d487a68ecf1ea43b347b18f8e1f123c1c7c70f051d7e3e3875e8f371f443cd46b38fa21aca3c0c7d10f011d8e3e887628e731f4439c472f8fa21cba3d0c7a10f611df63d0877c8e6b1e8439a475b8f6a1d6a392c7b50e491b163da86c48ef71f043bd476d8f821db2391c7c10e4513be3df84ee8d4f1efc353476f8f7e1dba33bc7d50ced1e7e3e986768f3b1f5c33b479b8f9e19da277c79b09dd1bd63cf84ee8de71e7427741898de60622378c6f103111bbe37a81888dd71bbc0c446b38dd60622005c6b300151ac6358800a8d5b1ab400546a78d4e002a16fc30305bd0b8618182e088db130c2364397898e0e5a1cdc4c707350f9618f83e49af310746bc5031899640c209ac4cb026941460d68ffaa01f1a0c807500d8372403280cc1bb2031405619290149f6f14ec7db4fd9834e) (ReplayFast.packedGroup 6 0x443448d516b80a6075a8b4c53322bd1b1e36c86c68907186c24151678aaa0d728b2c1af0f2d458e27d81eaa2c315841af515f854207b28aec61d0cb9456e150828c926f17cc49b5159806600b45e55157845a05a41775149820a0a048a48f5ca2ab146c01d81c4a2a707cc0e2515188e240528a7c03b218d45363d082810e820be42df514b8a32166c0e2827f22931c9c37b514783121e728a2c6530a4617628a1c009050143fe28d803b21fd45061ce8093227f11c41ad513d89e6140c2e8513b820200e40928fd104fd44d60fc9134a2731c0c0eb5137802200740584f5b882616647ad513584aa09ca80fc56b203d44ce0aa8124a263168c803512f82060492896c5a30a1944ae00c800d025544a60ac9116a24f3eec1935125848a197a891c02f064e3eec03751218a2e1b4601d86d0a23f0944123855704611bae39886eaa23b13ec2b8511b8aaa3e7a88cc5230ca6174270dc4231c35445e0288070a22b140c2e946d18da20712889c091046144462b0809d0461443e3578752a21b115c22f89169237246c46b84551245062626380bf0311442e37c81c4a213054c03851078aaa3e22882c0170161440e0ac8070a2030e747a350ff8da23d7287ec4711f1143ee2aa8570a1f310ac0974131803a04c27fec54d1ff943de28f85d69ea700dc0928f53038943d62fc80e6a1e7167408283e2a1e310a482250ef9eba16f4876c7a10df943ae2cd85bca1d3168c80a50e78a4e38fa2c8c5790b21439618186130f35438e0dd81b904c516b61fb844a8b5316b42d4463b8c2618ea53ec025205a29f2870c0370381437e054819f030943762e385cf0b05077e13282670456077c28650ad817e42b286dc0711ecf3d9c0e250d982da189c24350d78d42183286ac0c10186009216fc15f0c260b7a869c5f1056d4346247834f07723c62867c1a9218b0b3c86250cd894a0612865c19d219312ac5e750c78a360c9a862c6a306292f3e17c8bcea12b0be484a50c3828e112214ec2bf027a178414e4f1f88ae117454f49378292112a248c491126d3bfe7fc87c51dfe0e1c78f50c1822a04440cc492f88a624ba4e7c4a10946123c4e7509d87d2110a838c3e908613ce625084a30936271a3d9c58501a20eca2ddc7b30b752a1630a90708de312ac2b5869103420f1484b8a8520dd1b960cf86910152427236fcf3901c505fe37880e282b70fa422340d582be0c0c0cf86e502fe035406c86eb0dbe056a372c6e50dc21b7c35980d702b542fe29185d29f8316147e050a58d4a136a851c7a70b19426e308863a8b2309bc2c841839e7a060a84ac56b179d424e25084ab13a142462b5906ea11f0504157508d82160a2283dc149089141be349906ea0ef099c0ee81e305a141668168266890b0c9419184849f830344133476b8dde1daa7cec6790cfa3e4e24481950e153db60978d7694ab0b2c18a867b0cfa29523e6c7cd03093cf6373873a979f057c309907703092a163c9866f1f812a063e6863894fb08a41324a778e7e1cea52fc195091129560ed8267032e0ad2523c6db0e2d1cae17d872a9443034482c49ed8d621c5a4d9c0790049015601f80550049259602a80828277065407c40e781ce428c09d83c5150108363718184827704ec10680e7217919ce7ce8e68869b13cc28185d6827726cc5428bcf14ee12ac106813b01ce19cc17c8a551fbe06a47eb830d0e5629f4346867915020ae451084c109a615ac183826d0f1a27b41658a4712ca04f4040834d1f0202cc3594673936619cc5424283845a0a0a339cbcf14ee12ac106813b01ce3f7c7eb8a5f14fa1a3433c8a810142134c2b5878f1dd61b8c11e818502ba057c3394bcf94ee08340738fdf14fa41ec5404a7781ce06848514a5f841a04ec07d8fdd14422a04136808113d9060608f818092071e0c3c747b580d20392368d08d064d19ce1798a54871b063c7a6420d9502240c0738fdf14fa26cc852838d14421b4413889ed041a02843958a5502be128c7ec8faf0f1a1ed405c867314bd1cae84a82270626062c0c79090841b09c44f6838d1442039c7ef8a7d214a04ec3958a5502be02a42518faf1fb20be43c68a850f6a1a7c05980b901ae0c3c52f8bcf0b0a0832395d0950e561ef60c783128f6b039c7ef8a7d09820c0c0af82f90d662a1434f8965061e04f41658a468e574254113830f048e082413046d193660e3451080e71fbe29f434c90a502761b4405084a31fb239fc3c986cf01c602cc0c380b91eda297c1d88f930b0a2a1413287b512ca12c43de46d1827626cc0548ca2871b039c7ef8a7d0d32429409d80b704de0e3405080e321321b3c2b287931fb2425c542869f21250e361378e5f0d32328c84d817d1fb10a0e141802482773cf41ea8a7d0da22a0453e90c1071a26ca09cc13b027209fc39586ac871b1a640738f3d217a2a1425084d30f1a1ce40d483130cfa0e3451080c520fa099452a821d0cdb057c847438d8d32039c79e90bd150a1284269878d0ad606a41898679061a0ae4260830704da27b41658965148e04f41a690bf0d650d36523878f0f621d7c3c8873101ce05740b0815f14ee2954178827b1ef20a6c245866d069a18ec0b9838ca18329f43688a81218229f285fc0bf217d430679e907b136542fe1e88a5ea0f71a6425184d30f1e1e4c3d887a70352039c85e8313150a))) (q (q (ReplayFast.packedGroup 6 0x46d41a192690b0e112405780ad0a0e051a941c53506814a061b78d64a4ff49fc2454e2b833a2f3a712c5a5051937a606383ae98d738942c58f111c5637a4635851b1ead38967948c631bc63d5c712527f89120fc425e527d8186019293dc68304720bc4939527980a249de0168f6a9ed300b47b481c0a4eb017c93152738ab608c28f1c18d23c52a2e2788a8aa4e335b46ba836d1abd49be341867d0b8e1972861d22b21850a160de850d050a420a921c18d248549b60dd81b7049549ae341867d09621982934c6830d1219f48da82150b0e156c1255267849a0bc41184a8b89e6161a520c16102be2a2a2efc5df148148e627f9238a4c71a0c344867d24c549962ac835c811f023c0468198a4c7402c0f7497188a625c2930c4531021497e229894c8277062c09d525d885e10cc2d185d2a4830634920525b818e02048ee5259857e284292bc45d08be28a292ac4b32149494e08f89e2a4a3114c4bd524f8caa1762926cc0d04023632925c1b9036e086a924c4fd0a06161a3cfc4c7211618543cf5247831a111a922c2b3056205140f55243832e03e2920c19701ed48fe1f58446a47b062c189523b832604d291cc5050b0d48de0dc81bd056148d67df8f54a467439430982f90f8618e23cfc7830f3d48c62968546a45f0b7c17c815f030548b616591dea3a30cd491151a78b02469a774cee923a23b8a6bdcd7b08123592915c3250642110a914c149056e3d54913c1bd064a16bc2864f4f831a165252ac2cb14aa076c7a74d09837606e48514d019a020db468452258cae1752911c3eb0885484e2249213088542ee84590bb215d488624581930895487e08f899ea43b16e44f1521b82920ada90cc9b1023e299a813d02709a5485e4d1811f147d280622a8a00a42b1c248b5521382861002908c13d23652a8622a8aa09ecf00b47b3520f866a161a797cf2f197e32d41b68cb6982b30246258c4d182a483612a916b0e0a1efa199c52b0665482e1e784dca413052415a5139a2721bda8b5c52b22d50b9608982e4a2171c8c885520782c21f3484d4fb9a05e3ee41304abb958e262c22a8abaa40b297448083c114f5480e07388cf057e23ca900c0e7148a0afc4b148e191d223848ffc3bf11cd47f64fb83b9140d47ee02f81ec97df08140fc8bee9b9b12b48524c939b9a324c1b78ddea3f347546e6837b19252abe8f9898b155e116c56351d9a3b2377c6e6836b1bd147de03181eaa3eb24341dc8920a3e747cc4c2845912e947ce22f845d155147c622f896285cb0b9414751ef869e339a8f6d06511f947ae46788ff23d3117c07351e7a0f60b428f0c6bf0e2d1d5627984f123c1075e38281d68e131c243aa8f6e97f30db45fc51e580a2448a7e4c39f1e8e3f228f1c19701e547867d380f9018e161a8efc1a9062947761e880f8a3b70e7c7a351d9a3b2372c1b88dc4a3b30db41c18ddca14703141304cc7a1461e4a661ccc706da330a8ebd1d71b8a0dd464351d7870e0db464551d586f20e0464351d39b8e0e1c64651d186de332a8e7c18b032a03ca790cf151e420dbc67a4fc98b0e3f241ae51cd873e3e7a8a4c0390846166c7f8427f820209fa79ac1951e6941de2ce914894fb438c53e41df8b06077a066c0cd20ed42661379098a37317ac8dc517f840245fa866c1a121991b961e486e4a397106c8df51ad8a5a46b24bed02512f91b7e0d386dea39300cc0e251c7806e07120c4c307031142be05f90aea117058c8455159807645622d6c5eb0b590b7e17c82dea12f068484b47bf83661efa874c42921d147160c5819501ed470e043854d0445470620e8326a37f145c19351bd88e20d7a8ddc047025946e62858509028e009419e844882673d0c09951b781960eba83dc5f320f546d6296852f0d1546ce2f0829aa363148410d51af803a004407880b0a35b154428e850c80bb01740cc51ab842e3f1a55bc5a9051d204e26780c70331204640888130a19261e26084c5156d25f64be898712fa114455b51a9860242f28d3c57d0a194696341870a8dbf09bc05b83cb0dbe3f621cdc0b9078615dc1cd50a5835a429213fc59b04fd272626484cd0996272424789caa3471dbc1f151a1886e43ca8cfc27101c93f562d285d28f2f000419341af835e1e5c7ea87bea33b0eec4fa519b8eaa1bfa899c103081a44ca8ccd0ed0389465e532845514c51b5e35c86d6a32b1c0c35b5193836609543df51918d821d5a8c7c04f21b545de8c6917712c14636229845f12b90ff621483fca31708fc32e4f3b834e3cea562c48f15893d5e0278f56a313042c0955187820a0a028bcc6570bb11dae3b58398971f1334265917896772cec8178b8ea30b16948c1c10b051d4606007801d02553c7e26584cf1f69262622f8f1e865f014c295832e8d5b1abc35644b78cae12da4c1c5a5051d0e561ca8393205525be1e2896e892312444c48981094a260a4c4c493093226223bdcfe702411d16231877b0e8945fe01480d91ecf3d9c03a517d85260b428bdc25503ad45e60868402a2ef115c53643fd899a132c1fe517582163fd21fec10d07f945362cd8101064e1d0c3a587470e4e1b748a64fbd864a3ef28b9c525008145c626584cf22df15541ac516d8c4e05b417950b789be0c9a850d0a1216d24c66388d2906de349a248c931092224ca7e8c1010b3604947e88280a21b) (ReplayFast.packedGroup 6 0x49826bed295083610746984ce78ab20d62516ca2d06d20dec7804a2d99ae0d8c67349fd941227f422b894292a3254422a8a2c9553368c87f8e688fab1f5470a841d081235f24bac9751551170687685c0a5631a0c343844b0326121a957c36b19c147f66468363191540ce28b8039084640cc2e0519d86fe0e147344aa1a3fa0f148ce4a0187aa03ea4f8c16102be27c229bc0c501e507a629b81e892eb28044ba897b889a25ea500c45b15411bd62a786f50f7d251e500894708a62502500c45f140127fe22a89fea55b11444fe4cc78d32331c2694f979c4e3e5c632507785aa41da818d03122cd47868f0806e952f115454b52ab84023da26c5c04f00a2362a954cd3d1a96103c6a24c038406300a953c10308224072952c5191d194a8e62d836306f23172710c3631c414a8629b81eaa53f37941b68dd8a53b0db46d04ed7805e3fc2762cec50846104476b4ec59d8a104c75f529b8b3616fa94cc4b114814a5e003901ca52b39bc20f8d26a527010c944c427208949fe2cc85bea4f715f47c48de8a41f0e947d04e1d80a2013c70e51f38072108c7f8518d806e2f82812c51503892a8e2898dce93130d9c1bc8e66830306740c04977954611544bb4971931240944b8897281eb06340cb80f49ff3045c2184eff864a00540118c6b825610ba39ed0970e7a19b2557c15b09712a2e0b3927e94d30fbc25e4a4586de3b2251cc535241d28be2ac839f06b12846344855b046231ac04a8198931712c432d4929834e24a23e2cff91dfe1f141c483851e0124a605484a314d1241e0548bce8e5f014c0ec4213842619f4343872f05960c3c18a905105f606341598fbf24f64634073875588be4a2a334c4a90cd11cbe109875505ee0bec180892901ce46343978a4504de2842397c9071362287c5298a8302be1cbc3708a38920f09bc4cf826f0d2a068c22f928b214a123405489069253233c479890101ce117c47f90a5120a2364246869511da23d439787c30ad618ea397c72f0e720a7412a866c8eab3f7c3aa491b831a136a3aac92912362a2c0e581b70eaa084c33e898b155e0c4c0c692890cfa0c4c0c6824d0ab628bc4608abb23e638a48e88586945f1a1c137885108ba28a4934844923a214d42c3498b9236463422f892992361d54109867d0d0e262c4948313031a4a54126855b145d246e33e821306260634949867d062606343aa8213049a156c48d5289955e1544343929704de4a2455d52978aa21a1c9449268a52b1544109868713164a4c4948a2f88aa4a5c94a8a2ea52f24a422a8fe5145d4a4e2a8891b8d0e246c94992959c52161a545c75504a21544109867d0a5a161c189818d15164a543439297155e115c7f28abb04de28aa94bc68708a6117c7f2897b04de2532545c67d04261d5412885510a5a1474189818d0b0e262c9439295151624a294ac68725273f9448d5291807a02c2947c18d06254a363478bce95370ef454d466189661982944ce291fca161a943c5510ae1462e341867d0486462a807c56f0a192a2e33e830106260634268868708aa28bc7148fe5088e161c9248a8b0aa2403c46e84250bad28be55d826f145d1d56943875520a24a24945ca1d04de29ea944d28701ce117c8c652878eaa084c82891eaa4f73d5448d5095a26e3d82563c33520f52b16257865a947312ac86f433380a60cca4d0c9a1119d28961808fe09343117447c4929946a09bc56348dd8d0619f47be41af84aa06ba3aac7550142084c1658fdf214a137417d8301091a23748c6848d0ae624a407383cf158a04f45224929834609bc4948695120d24a64d08a2524f628e2483c99f1426425451148dd919e240446e88d90d2a0674482909511e9237646e89071252067493dc69121291d5629682130cfa1a1c3aa82450aa2161c189818d1fca497e55d891b04de4a14557925f1315246e886891b155e114c46947558eaa084c92bc8cf231b252c13789629317262c4a9826f11ad2abe4a7898504de2352520c40308611d5694382150426150c165927b05ee0bec18080a1226e49443aa92490ba63d84073845f08ba4a24488918d23e51d56343922b234e0cd48e8844307e64a2c557826f24ae1d54520528b81ce117c22e8910a3a31a1c8e891a6a51310c421983e9097149ee33e824906260244343818b031a0c2422382491ef249ea943c213157644341379285a4d228d422a8a2ea4d3117c22b8a2a948326845208faf1469498e086842ca4a3004c00f80b086730ce40325239862a48b60c682b4a20b00348825221a26e0a3a8c3c59b230d46361379256a28f1a0c3439220a127148c2b842138102084a562ca1f136229745228a83158a294a04fc22d013d2b16183819d02be1a3c5624c6b813249ca562c6130bc2131c8a347558eaa2b12248c5010a0e161a109c2130aa206a492d8490958b424c5644755a1262b12248c52d0b0d084e06986830d1219f4343905f24a203ec921813b015a3f5c0d491df245a46a47c082f70426204c3aa80c3249248e493292630ba646d42c38507210649fc8c6844707da2abc25c8c6b01ce124422f845d14c946368c68abaa4a319f493491de95772aec942925113094636073918d08be115c54a89cb1572419455952698cfa417c9349176a50b117c22b8ab4a2ef45dc073518da31a2582934c3d124721a0c344867d0d0e)) (q (ReplayFast.packedGroup 6 0xeb2540c4d9032e1a1c1d58448907b1db42c0c581107926ce47383c9140d21e625f85810d1611dc41ecb7b06f22eda1f9c3b70e160fcc4279287107919a62548a810cd116061bb837d16fd0cfe2c0833f0765136602a83b709b221e44d985a314570cd451849b38d0e101419a921290f30edc40b476d8646148c3b644d9876e136440bc3350765136602a851f00aa0edc40b85a30d0e48ac2be858109b21432427c0550a460fcc41ecba106c62dfa40bc6871462111c1d28a8689b315f42c08687076e06e4914881709b241747a684af24a206349438449074a3e3240bc1b90b0a160402a84c1076e22fc427887907920cd43f8834b102e02047ca883d0576074459943f386ce0de45b643cd876e0d5633e867b258d0cde27e8501067e2afa02aca05098a13048d2833700a903d6202812e80ab0edc8d28b1f01ea01548e883ad075e1a1c0cb8fe525e901568d284c50982015419bc33514d9015602a91a501ea131426083b714622a7c19b8355236d0cde07a83b7079a46941a584c1098a28c445688ab08620cdc30f842d139612c455c803f0f6628ac1f983b30d0e2ad42d883c9021626cc48b43f3898a130406392fb122d0cde01f91a7075a0ecc1a980c7019e143429f808280ab469407a83cd097e131426083b7064a0cdc1a583f311562a7c1f883ef234e0eb41d9835508fe11c40c7805508650cde19291a501ea0f3426284c1076e0cd419b88ab153e188c1f791a70a1a0d4c1d8870b14560654063848924f612c455c89cb25f71b9455a43f387e60fa444f8abea5f313142608a6ca4f7131426087f1122e0cd41f98abea4eb059c0124a9d8886179c54e896ca3a3106c20b840b16f611c45bc4a9d88ba2a728d2c4c1098e296a55fd1a7075a0ecc1a9819705c21432543c193032e469424543a7832a0e9c24540f5898e130c26284c1076e03d45028ab31532162c518c4450886065c34383b2940b0edc26e40f5876e137426084c3116a131c54c84c515660c941e683b70b1603d455391d10766031c48f83c9157d03d626084c3098e2a641db858b0f6628c42628ab320f62a1c58f8abf0792247c06383b30d0e49ec22480f524ea020450281d108362cd297bc3ad075e1a1c0cb844aa5eb13142608ab5098a13041db8de90792245a52fc3ad075e1a0c52f508782da421a979d2931731451e8a383ac8c47187c311850ca5e3031c1d952e78a2e4b9a977c687074a112a098c00f02614bb62b58b7ea5c714bc2f5850ca5c3011471f512f882e2dea3b6c5550a19022e26384c30116153c1a8458b898e130c26284c115660cd454c4009801202aa287cbb325262c721e6c4f3163e131c26092e325da14745bf838106ce2bcc5b690fd16f24b843bb87710dba1c043b685211642143c2c583cc8a1f034c279850f012643f45bc80b1004e00f489781c500d22b4a976d2e30a3a2dfc1be8b7aa5d71d1c3be92daa5c74b8c58f52e9884e40528a8c42722a14b9e20792e8a5c7106c287837b06ee0de41b192e325ce4ba6193905725c94b9e279851d176e2c1c5d090fd17654b9626184c50b320f7a971c03b0a3a1484597512f804e010c5878413225d4b862cc84c3098a2d5296fc09300492d5620583de8b17162c5a24b1f96aa2c7c26184c5170600e41bd837706f20d8c5858bbb177a2e942aa90fd176a040c20883e10d5e1d1c193851b04862cc23bcc4c50982054c206846320ee1dbc3bc52dd811a024c38552db82a6118a96ac77d08c541de26184c502060f825b3c05106592d565c192dd1662146c96f8ae716aa2e4c028837b06c62c2c5d28b4d0086024c10092d496ab4b7459892df15ce4b6c59e8063064206e401d851b06f60ddc1bc836316162eec5de8ba50086024c883802508e2091411e810b176a2d9c5a1907716a94b7e96f837b16154b7e01f84bf06f20d8c5de8ba50aaa024c7cf80b1018e03b47a18f60a5bb0dec585837904862ef296dcb4d0a3603847ab52d98d3e0c3a8a9c51b22a54b5e014806ea5ab00b405880d31ed54b4e34c84d28deb06cc37a525b8352496a8b0c5e90d153cb604e916094ef3cb40f742e18bde11220b1c61502c6422c53b82e09e7b057c3368f3d21bd43be28c90ee8307057c0c1866ca5a321d443285b98b72039a2d3c5ab0b4e1a2a885c5eb0d1616ac22540c98192099213ad10b04e94b3e2d0859f0d154b3630492248bcb149c2ec45e38bca178c286500f8ada403a965c2f71fbd3fee0d58ffaa593179c963c3351fca065c1d952c58d46477a961c53d0a823ea2960c69b0cb50fe62f3844880eb0fe4245407380ea000403952bf8d42136a134c1b904d14af62ae8358a46b48d47ac52bba226092295cc6a11e9904a628d841102063d4a091c1290006048a3d5c51d09f6154c7e685468b1b08048e44399869e15dc348856b092a18442c687ab0e7e1da42378187830e0e6295bc10302023a6a95ac42321fd470601591c09eb714447ad46e584de1b92551c565154548fe2f5923ea4230afc90852238bd6488a8e5c02f2395472628a91c8a4131a8482f51f78be6482229dc53b23ed47362ac91cc8b5b050c2d6476b898e1daa09cc13d02713e367c68a2d945a0de41c08367199d4a5694a92b3a5660de41c08cb4a56732e41c38ebca52b3b4c761837b197d49861b38eba95570e141bb8cb892ef25dc5554e1588be) (ReplayFast.packedGroup 6 0x17c02d819908f205ba472c0d900522462276c38707023a641c48e9d06ea3a5c7248349068630a474a802901b2014482a88e51c6e13b4700891983f6478460c44ed870e0dd474b83891d3a0e0474c8e49069230a406c905511ca063c2b280a10a662464007801703d609947e184ec92330e1c1ba8e9707123a741c08e991c920d2461480d920aa23941a18e9500a200a42b280a112322474747820500de1ae437c858d209236b248ec309049924661c383751d2e0e2474e83811d3239241a48c2901b241544728e37010e06cc1a18e950636014401484d71a66054c03686b70e1e1a9c8e180fd256e094c2388711237a1d6425c84b50a0641ec94c48e586863a541a48c29031a15942b0809d1e8e3fa48de83d11d36111421b891911ca15ac0fd8205123a3804747869f061214cc7ca865ca0ab0e1c1c08e9906863a541a48c2900a2392406c802907123a741ba8e9703e201bc35b86b90e1e1aa437c858d1b5a082c6ecce011832376404e8e369af72d447508d7b1ea2408a6eccf6f065e10dc1c8913f1d351c8e0fe91028e2310946ec42778e221c8c13b501f86be3e748b14fed86ea0e1c74b8017013a07ac71b825323853fa62ae847706bd3e767968a2106b53e4e96a87528743025c1d0835a9ed707dc8e44f1fa322445a6f9c477257913b68ed824a87c707b43ac805b04c90d661c8846906b10c7e0a98103063e00c4028843707c613b427483310eae1b74360800b0242028c03643e382a6040c0188051086e0f8c6f987769d8b0c7c028843700161ddc1f14df38dba1b0409080a900d937662d18471080135ee28f8ea08dd704f437592109973067c05490988e3715e41e4871b04ad06160af82f90309240e24c920688db068424992d3120611b21d4c4f3075132de7f685d2983309548e14c038a3a15c25dcc47121d12eae18083128e77133485846e78cda057c39e873b076e1b9c07b80a121990a462d48290973f1a4480f4b7d89ea15c25a4c433237a10c24b7c305027a1bba31ac635130a0eec4b64635877225ba2dbc5b70ace18d2237c48f069e134c481846e8ee70db43b94929878e24a259dc30125b12cb627884fd0bb12c7e1e590a8960b07d40fb8c1895c7300c6f946898d061a2433e91b51f292b0676292a8957f48744f74a8186fe0df466b4a5f94be41546ec4a5f86d20dec6e24a45a3360cba518c55506bd28ae5158cb519720d8c65b4a2b94563af41b48eba94570dec52247cd86f21f32502c84f24d9261e1bd83871bc922d628e8571115713ec2798546913f13fc27b854690f3140427c8546909f141c27c8570907b141427b857084d306ec13448179eaa176a3e6c7cf06f60ddc67847c99af610742068f0c8f77403c32e46d78366021c353467596fa19d459686d7173e1eec5dc824306de2c123ddc6d7173e0db45be46d796fa3c7c8b88b05070e2ee2350c1250dae01c233acb7d0f762b8c350851b007619d426484cf0f922eac1eb80d3169208047b547c98996133c1b187c88f770d24267867509961eec3e4cfb5173d1eee1b18baa8ceb2c1433a8b9f06de2df2350c4cd099e013c0288b3a8ceb45c45dc838716f919ae28c919924fd189e08184130b320f920ebc1d704451606273870f0445136689c81c482ff02dc0bf44bf831a0c52225c5e708850fce2e685c50a1901561db84dd00aa46920b5c16b24e90f3601e92de8753140c2ec433f82a62b9219bc7cd0c71015619b83cd25f20cfc19b869d00aa0edc1d484ad0b023e721d4c3370d3a1a8431343a783520c3219fc3370986131426083b7140a0d54559433780aa0edc1f983370b460cfc19a92f6866f015428f8336867f0edc1d4833f15820fca19bc3b707e60ea41d38a0509b212fc2608337113e0fa451543a7864a0c8c1909146866f469c19b8abf0c4614341a9870b074e1a2a1d4c33f07e6281426c8055098613041db906d154d0cfe1f9833507e601541db833f0b4628c219fc3b709862814260833f116e22d41f98a81234e0ecc0cb83a900aa0b8441e43a9940a1304261833f116a22dc1f98055076e213c1d492f7075a168c8d343a9866a0fca19fc3f3076e0cfc19a8a5e867f0fcc50284d900aa12fc260833f032a0ea4967844b0d0217bc24383e9113e2c7a19fc3f3076e0cfc3418816867f0edc1f9833f140a136402a84bf098219ac19a83b325620fa444f883c8cd7168c243819325de4b3a1f9c4c1098a281445688ab09b22a7c02a83f31572173c2e384c315660edc335861b234e3e4c1a9850d097e46d21f9ca05098a130455a86290792245c06383f3140a1304262866b0c52130c55980550b030d4c84985808ce3438401b81011fd119ae50284c50982136454f84c3156612c455c8055091a22ac45685b30ce219ac55a856b079218d448b87c9018e1eec1f983530cea261c2e285cd0bc6469c87d88788ceb19d433585fd0572477a836c42514552b062388a2a8c4f175402a416d82da189c1784a87976610445bf44d989b2281497c4a818a3e015226cc3b709b2063c0cb8a81150e3d3426184c115822cce2f38fe4950f13640cb840500aa17dc28f906d1fc92a0626c8a8108962a1c1db83a7075a11c42f785e7097e0154967840500aa2c7c27c85d6963f20f402a4a8795020edc26c844b14620e9e340843f074d112e0cb84bf076e1a2c19a844b08fa)))) (q (q (q (ReplayFast.packedGroup 6 0x3ae46668dc31c7a3bc46ad8155006604945238fee995f0c946578ebf1ac23a560aa8806995f0c8c19290ff191e0dbc6ed4cad8a1213dc19183250ba64af44338cad086e3a6c657836f1d5132b619083231d463a541b78caca2f310140118015064a45e496fc12d0fa945e6202850909ee45e2432d01b10c937a62158de8a5a317a41584f3f85aa0a0479f8fee87cf131426183e6a33f1a8c7eb506f804600540955009825610c26f4c023002a04b2670c6a3061d220e10581ec90eb10c432b842e90bb145c89148239ebe0c9a397c6810cf21832373c52b0e5d19a6340865c87270c8419183d11bd1006e1c98883018a06a4395801b1fbe0c4c33e906b043a208c43a885d10da0be4373401b8352006c27f8669218a3e6c0f690a304723ddc1a48fdc8cd3039c17b866899bb0054011812b203519a628484f70ba60054011812b0e56208c43a885d100e184c347815f2036067443a92d10cd22192441d1a90725217e2bb8cc690b712bc83743938726208a370c1a300d2467a242c2a503d90e4e24283930e56201c370885b0a12008c1478321064a24dc8eb88670fc7115c07346e1900e1cac3f192c70dc120ee22f8455112e4af444646e190ea217409e8305033e12340af82f910be131c05c86b30dc2437a346c4c710190e4e01080150162121434f83010626062c39592990fc61234963832106460c941eb900901523e3466e8ce119461594323848b07262254441889104e21a3441d4393833e0d3c1c988b9198e22da94cc3011fbd121624290a50fe61f6422d8eff0fd548f691e88c30d32231a91ec6950d2e23027d7cf251e0e21c61b68f18890b008400a80b109091a360af84c114aa067c963887105ee1a34269879910b6217c40380b912dd1a363468697061e0b3c073487182be3ebc43850d188aa1ff2837c323064a120a804c3c7077a2242679c61320dd12166798485064620f43e24485a58e0c8c34f830117563f7c0c58485118222e494c889499e74b1c19187c5107a1a7c1808bab1fbe062c1eb848519e60c8c1e480a919c2217c1a7886899e70c8c413883121a220b2636c69f05fa48f4804466d99e631b406c8e8a8b6b02a40c24567843a1cf2294c2f902be184c18186910aee0f0c05c84c7095206145e783370dc2159c39c87630f3616d43369069073614a437a463b85f218ea96ac0a91e754b1e2c28321064603441da52bd8bce48aa95bc217209d4ac619083230ae615dc1da888a90930c8419180b701722122954c45f08aa4aa445285e7113549fe1908325027a04fc93f52a988aa48ac44d466581a2199294cc3d721a149fe43b8937113521264458665109149ee4c18fbf022604d28ebc2cd0bd20acc0c68f9aa3ab176c7e04c93a3ae324a8e9d1d523a50f9682b83e4a4eb0044007816ea4531a2c23e8a06955f2abc25e521d83523e6a503c5a70801239e4738a06813f05a404f521b9d3a3e32896d081097141be25281a120dd27664ec8c8b006a37124ecc0330076333a174c55f05d208c2473c8e704de276219dc321067644b45aa52198aa2154c3454939927209bc4664f6b9ed60c4a88ec4f1223917ce19d85f32451481e4f1827111f147862c1850d0aae09928e4d21912c5205e1d88816a36f09741255199878a0f241dd890aa3270de41b38dc4a2c73f049329162a22b13cc88a49f793ee0f04503517f831e19f41324ec986da3b228b1cf4704c52ad622d8ab4a2bb1074368514787da450e0a18b54a27f168c20051399f1a0274125435781960d5a894c5c30b92143288bca7b078e2402881cfc11e8d27f64cc899b08be24aa4a3c94713f9438634f915ca19b359c20b8d62a163195c2f250a9883a106c6c14e459e36464c7225099a3263902836c381192941565aa82d0a07b11c425c4ffd897a12e47f6c47108612a2e54584b891cb140c4724f6b831e099a74ec0c701820d721fbc3210676050c22383f70a193a5e2d1876c9d1f094404882489c6f0b548a1822486af0d5c3854e0183fe1b4628d86d09bb3194c87d4dad8ca6424a6bdc45f127534ce741841b1cd13066062826696ab179c223446d82c211b2249c1a10926134a1ccc3bb073116461e48590824740f40914b518be6486a48ec33507a24bc248cc22f0c4a0bd2472c22b200513b648c8387123a36b472484ed0a2a0e1c4728c2901b245fc7ab81591c02083c747491d89da0e1c48e82151d1d24761c38e49070e13b44728c2902b2247435b870f0eae13b41c383811d320e2474e83751d2e0d0c1058dd91d2924760f8807301b2392248cc38711ca30a401484ed03e20e0474c86c10e0247246d68343042a3a548948e8e8e47013c39148e5870e0e041a48e98902f205c81744ed870e0e0474c83891d3a0dd474b8349068630a474a805109da158404e8f471e5a46f41c884691d3610dc19687530d5e23941c383811d320d2461483431d2a0dd474b83891d3a13b42b0809d237a3a6c18f8d331e8e0e440288437065a1d5c3808fe923b63a846bd904f1c023dac6d6431f881a0c7a276c3871c6e13b472448e58b322d52276c38707023a641a18e95069230a4028802901b213b4037806d0402054c6d690491a6513b61c383811d320d2461483431d2a01444728e010a66021c0d9831b005213b45a883891d3a0dd474b86b70e1e1a9c7f691c31ffa03f412982d303d6) (ReplayFast.packedGroup 6 0xc8c1928445032e0ed40c9868109160e5c1828137257a02fc2468317017648f439981730f1606743ce88c31176225c46383c509260d3c3c689d90f02002a3cec45f10d91cce95e87328177219c05d846b245619ec1908325088a06347a683b70d0e0c8c0cb83b503261a042458397060a177482f882d104e20cc41b87db09860d3c34885770c2202e43ce876920d11e16190922b0d0e0c8c1928445032e0ed40c986810916227444588a30732229a235c4b30ffa11ac41440bb90ce48ac33d8321064a11140c68f4d076e1a1c1918197076a064c340848b072e0c1409b80bf04f602f40ce846b017612cc44e888b114605841a792b10ed6417c05c87ea8177219c05f827b017a11ac915867b06420c94222818d1e9a064c1918681091604dc1cb848d0f0a02ec45e88b920be1fbc3d4c6e5003621323c2c32124561a1c1918325088a065c1da867b112a226482f866f8fd21b9400d8846817706741db830507aa02ea235c4050ff102f6190922b0d0e0c8c1928445032e0ed40c9868109160e5c18285dd257a12340118015103a2054406881b0d2a15dc3cf880b05e20bdc832881f0966195c96f880e81770c8c1a789d902c2130c18b800b0f0a1e243b386ef215a02e400d87dc801705840da87a908d619bc08290f30ed61ddc05d80bd00151e2e0da83170646206440e8815101a1a3434b81a102c20ee41a7849313b21e343c086b308d602ec05e81050d5a43ca399c4050ff220641eec459103905ce3fe817308be20c20b9d2bd1069038e44683c302e6067c05480e282e709bc0b940e38aee02e45cf80e311661b2c42d876311520d3c83441898d460c4a05fc189017e20ac05f83dd0af7434441843dd87ba13ac3fe429f86420c8c192829e89d7114441443dd86420c8c19284b3095a20b441b87fd08ae20d49048311079e20cc41e88270ad60d3c14fcf1d086e3c5a05fc3dd017e0a7c22b844f09d602a47b187d887bb02fc14f845308ae206214fc0bf0312142427b850509fe0a7c456845f10210a7e28484f70a0a13fc14f88b30966226c22e8810853f0c8c314829f0fda20f41ea8f8c853f22bc37281738036212a05fc18910ce02fc1ee81731fc6039c14f8451100d0a7e2848023002a0b34095828d10d205dc275417387ba0a7c2bd8732817f062405f81730f071704450862ba552203a2e0c44d08a220620b9c50909ee141427f889b115a116c40840bf831212341918325017e05cc45688a90342421c25888871166184c16f869305f248bc39c81190f86406c2d9863882e702fc20283dd0f0605cc275c32509d610dc64790ff19a513ae1908ccd21fe32220b9c40506420c8c19287e502e610ec87f843d9dfa10dc778443b86420c8c1928dd1086e376a0b9c177080a0c840b9843719ba10ac67f90ff1ab50e56837843082e7101419083250fe610ac0b98dd321fe3bd20b9c1730342131421d843d0b821a4c1b78089064a37245bb8f0f006618ac3c590ef0dee13ac3a6839506a11706192836f1b923c3c01985190b821e2a3f9c177064a358487f8d048fcb0a7c2bdc36f06420c942bd478386420c8c19288b7210e12c444488c505f20a7c399836f0af73b8421b8eda817f06242618161017e15ec46188ad11224b1c4288307103204fc0ce83930fe60c4405b83b70d66230436580a904de038a3b2c3c9197115ee05f81890af51cce1908325198a10dc664457b891a006c2bd8455100220341c987d90872206a2bdc01b109622341c987ed115e10e605486de86230c841a58545202502fe2348189091a008c00a8325097202fc14d88c2853f0c8419183251dca10dc77340bf82c2068414f850909ee141427f8811077202fc00d8800817f0d3c18390af0af602fc3b2876b0f0610e4235429f80460054192845511620a6e2e5900883130f741908323064a48ac22292bd0bba19ec3408687026e064c0c6819709160ed4188839705361ccc14f881d1176225c41a819d02c2062400d8852853f0f747ef848d053d11be1a78fd2872f0c84192922b0cf64af449b880910fe117422f887710f6417c259887d0fca209444086e500362112188c2b906210a7e14f8321064a11140cb832324561a1c1da81930d02122c49b845f106221ec45b8891033a0584182921109861bac39980b9017e1cfc3f98851211641f4444429f86420c942228197064648ac34383b503261a0424581370bba4af449b8435102a202440e880d0ffa20641dc81a102c21a5c1a784d308de1e443c6866f0e621d8c8d9829f215e0e5c15e92149a6b0c841928445032e0c8c9158687076a064c340848b031a04dc33d92bd126e34d43fc881510122074406830508b220647a6905f10361ff41db87d90aee05841a7819f01721daa3fcc321064a11140cb832324561a1c1da81930d02122c33d92bd0046005422e845b1176225c461905f025a20d43fc811f01520d3c63c4d3586420c942228193064648ac340848b032e19ec95e893710ee2294407889d060a4aa426188a120be20a43f5819d02c221243754caf8bd21832656c6090ba5291e40a8455116d21a619083251a6e10dc69a43dda0de0f72432c2030da10f761ee917910c90f768bc8509004613dc32b8de90ba632b4146828f05c60b341928323210e21a416992bd10ce0c84657843707ba291c87f8db51d2a33fa523c3210646)) (q (ReplayFast.packedGroup 6 0x2c2f147cd80164222141c00b05050a1600582848f93002c8d347c3801646b23e0c00b21b91ef60058a7c8f53002c86a41df8016077a2c1c00b0b051e7e00590828f3b002c801478b80161f023c2c00b1f9d1e0e0058f848ef7002c7b9476b80163ea23b4c00b1e891d9e0058f368e67002c79a41478016051a03ec00b00f9009600580248a1b002c28640c99e8e3e7467380c88de343fc6fa46cd806e166c877468d883a43fa15dc375070e384214dc8570576200a03bc077053511be24a846e8cef0edc3e6466f83e62c12333c61b1315059e01d915280eb059c03a43578afa0d5a02ac055162d18fe02a8b728c7b015456e462b80aa2ea22eec05516a5170602a8b2a8b6b015457f457b80aa2eb2294c0551729142602a8ba68a0b01545d744ff80aa2e2227cc00b04a6034481641b58342409a09cc1b502710ce6067833889ef28847dc44eb82e636146cd81fd17e1136e28584f9195912ee0fb8daa88773a7c2768caa8783031c38542dd80aa2d9214cc2cf19c1034642081b90376428c06842698cfa1ef2068c2691082034421d83d684d309a441c8841053206ec0dc8261031e43148f48802853310ec435429785ba0a5c14c902a84d321040688d090976136c13487f50782224a26dc841037606e468481f1036e004c8218fa310de09c43f044bb908234240f8843b036e06e40dd8013117e1fc4138826920863e8a249c15f125109a621d884101a2124c13487f0892710ec42080d107960f0c4474269877e1f9a068c0d10b0a09a2235c19f0a5110ee0dd81b910820984871818f0cfa342492884db087612cc502443b908234240dc81bb21c619f4130818f09b6494421d84af140910ee4208d09037206ec871867d04c2063c26d9251097649b40db81bb0cb2091a1eec1b703760f749288246855f0ac4157867b097d0f760db81bb2352213c12443db87b610242068d3c87b7351420e8ebe872f18fc333863c872b161493243938a660844806432580164b0a191c09320fd0c4601c8310864329941e588f8862f00e408183118ef60c9a14fcca11cce0e1c73c429b83ba49f20c3c2cf167505ce5828ae2827f1a0c32f412d9d121dcc73b40e38d02197a05ec3a7016102ee7908ce91e060dd466c402386061a542bb879e80431a7c8ef401b8ed21cfc1dd834f030e1b3200ac2f92051002e0118015064a002c010801b18d618aa00dc02100364af4071402186420c9400d8445031a002c915867b09b64af401180151032230c22e8c6b0175006e0058023002a0c94635801b1056141427f84f70a1220440058023002a0c9444d812d023e35e46b184071ac1006e0058eff214a1e0a005c0bd027e219c005802108aa05cc40d829b0036200486787ff04da467c8d4857b05ee1bc440f429b9036028424683110fb21b7c1eb92c7100100860058021002a02c405e813f10ce206422b88c311821e0c0118015064a0e4c18b829f0ad60a6c462429f817a206409f8867001615ec0ce8783014212341918325053e421c2588889118a1a445e7429f817a04fc433800b0b82291c1a783db053e090c87f843a82e7114c0b94317912220ec40640bd817a002c010801501620c841ea8317069504fe010800b002a02c409f922b0cf63f5a18bc081113d04fe915867b0016008400a80b120be48ac3408323064a0c8422281930916008c25c84b50cae3d8421840bd8016008400a92090161002e28484f70a0a13fc05e813f1c2a04fc05e8317001613dc00a85451c7d0c5e458817388aa207209fc0bd257a47a440340e388b60f7205ec0bd10da04fc259800b0a12008c00a812b20363fac95e8866817b05cc09f80bd257a48243f68311115e0f3c071882a817b0c841918325017a226c407922b088a0e5c93f867b0d021a1c0c9818d032e0c147a6905f09160ed41db87eb113a228c44581a310924ac41a787850ed6058423540bd817a22c43fc881c817b142427b850509fe0c84191832508ba20449158445072e177433d86810d0e064c0c68197060a206c7a6905f09160ed434a83b70fb22054406868d069e02e42bb90690ece19dc308881f1a6a11ac13d80bc82e722843c188ad257a230c22e88188017002c18b8783064a0e5400581730ca620f221ec25104960bec11840bf834202fa18bc13f001505ce190832502e60c5c1ed8375087a334a0b9c321064a05cc14f836f19de10dc66f443d886e33321edc32106460c9421e4317870e0db4275417386420c9478684371df104fe18b817324120c441db83cf07b604fc25984ad107a124c41388950cde2262249c4930fde1fdc3fd834f0ad60a7a249c493069e0a7c27580a9106615ac41b44eb86420c8c1928cdb086e338a249c82d117a1ea445c413f827e1144262848d06460c9445184eb0fd6222c0cf80a9017215dc249889d210e216c44288a70606057c83c85b4892705841a78af90ed50f6e18b817324120c441e78323064a1f644068493101e1ccc42d87fd102a02a41ed834f19c51cce40780150046206c192881f107a15ac09687c88927206c19184b3095a1ff440f883d102a02a42b591ee862f0c8c2278457101e12cc256881f102a20f440d8f8d0ad60f3c14f834f101905ce40e8451114a12cc25688bb11920c8c41e88c71f1a15ac1e7829f069e225a05fc3bf10bd02ee95488a080170c84433922b0d0e) (ReplayFast.packedGroup 6 0x264a2e8c8690ba121b6255899885c321b4170850c95f3050c57c4b8994be47f2555caab1da20dec65e4b879b4637dc0fa8e5697031f4c60e4b779092215c2184b759c4238625b9d2a318a52dbe709836d1c3d2dae1ae8f8c96cb166c6f34b5396a6330a5a3cb471ddd2d4e1ba8edc968f3b8c6ac867f1d252cae3f784bc8beb14bc2fa4b298bce052a591c88d06f60d8c6504b17807233e258ac51525492c260d188da960b065c7a5826695ff08fc10d4afd956e086a57cc3ed088916b610081fb1b1d0fde8dc83f70b5929a653484b88c4b189431087f8946b216c7ca494f929e49a451a4af5a43e252a551c5170a362a8c6f64ae38a3e21a42e94add88621f544ad4adb9282360256ac09307692ade299886694fb01243d44a7790d2169c2184a47821a3d82094c1510251281e343867d0c1911ee2b187d888433d0421042eb85d611ec93a4a0586c63392464c017119127ee44381e693f31fac3e249f581e203ac0cc49e580b607b24ecc69b10bd275649d89e908aa279215bc25b056d272664686d119a1214642881ec8e770a9434545ef8e7617bc286498b92c20afc521498994920afc4b3497781ce259c14e8a4892e341ac33e91de92cb4a046b7494398ee31fc1b68c78893b275424e89d09283107420f84191e2517b62f885ed0a19207e886881e927f157434549298e764062472c5030be9235e073895b08be2992469c6010c0e1a2a464c01d0295231e1e288fe918b0c34187818f214d230e7a38f8c8a73026c8b344858a721212460c69b0cb922fe1079022899710740a991c106221d2c00384ca86430c8453348bd8a3a182c81148bb88461b42143c2870a1922e62f18784916f1a7c7b548b38d361832458c64b10d122be1da83d6915b21a428640f7835203da454d2490f8518ce08580248c2318b43198e64866f05843088336914f23e4467811f11b1196e3b5865a9127188c44948a581ce49644a548a382d6121a450c103226610dc8d186d4913f05bc0cc489d828e111244dc3f3108d22667c38360912f36e472b81f31c1122560fc81ff1b1916a62d4828c912715741b0416982d222460b28024911f147487d488d993e39a41b48e668ce719cc4c48e7906c639b2445c2e31f7d222620a8462910f017c02d8198822f045c2d7915a910b434c0a084029107145c81f474188461d047f391be910310ac795487f807e211243ec61d05fa197a3f5c35d06b61574243478b8f16300a0c8d1d710be16a43f5405d83220172405c19110151fb60c887ec90f7064490c4877832248a2439c191140d0a460c8829090db0644885486b83222ada047c191011d169e0c885a690d306449674867832229da3d5c1910f55217e0c8916082670644099485b832246d22d4c1910b51215e0c890c090a7064485548518322402a426c1911f991e160c88784909706447a8476983221da2424c1911e851a2e0c8868a833306440cc444d889a21244fd845513f1212622d92ac889b24fc4a0844d1285211e2f1860c908b06447a4405980b20844820484188b629b241ec3cb13e913be29584ee90770d2c2988546906f054c33f483589ea151a419c02d03ee463a33fc5171c3519d64ad8961089a2572265c6c10055132681182b687fb13f42eb419183220ff433a84c9099620ca0c8c67f03220c4a419c301097120c60fb81c4905b00b48638fbb105120ae20486d0905300b402781f700e1209e1079168904b082c71f48219f7600aa40fc8d511a6114c46b481d84021b420e6c5210416073240cc533110520560aa901c902314c41a0480f886e133c88790f28d0b00fc09541238072048a267c4371edd00ce01990ee899b146494d43fd8992133c408881d102a2dbc5d18377070a2e5c57e83d706860d240698b8715b60144017841507fa2c540a9806d0d821d2c863881887fb204440e8b6f070a2bf440a8ba3091a1a1433f84cd07fa2e3c28191251805133640e881116de0ddc5cb8343170e2e6c21b880f103a20442648b6f06ee2e5c1a18b87173610dc26684cb1566125c4e4481d86d60d9440e834916e920761b5837106e60d9426484cf17022dd457a8ad507ae0d0c0698b6b168e014412192ab1645206e35f802a902345c4408481984862ca240ac38306e22dba408c4cb099e3ed44088b8107122bd2408c383070a2c22407c4a3139120360079016901700f44b247f38a421fca2dfc59b0a2218bc2a685bf0f5e1c3c3938e369013154440587c310120f72405c551101636b46fe480b8b2e36146fa851b0076154460186291eba1bf43d0841b0b7d202632c8c02900f147c3048fd48fc31f84439830107b91f8640387e085eb183c17a480790de0344372882090070e2473648018d32164a3ffc4a308711ff61f484448ff7148c92745d98a3e1762030c97112fa25da02ec06100b91fe62a0853d0a191fde067802482b70fa40ad84b124751fd61e191fe8fe708540e647f18a3e10a42d186090bad09de13b91c28fdf186c32e401b892a15dc00d47098d2215ac84d46e78e121b9a3f6c5330372147c3028f51259e1fae2af850c8fd316942938983051600440ed8e3e805700ac884415781be055c039400b801647823f3c00b22511f96005900e8fbb002c82c47db801623921f9c00b07e50f3600583cc8f77002c3dd46238016188a3ecc00b25c505ae005816a8bc7))) (q (q (ReplayFast.packedGroup 6 0x46ac5d18347101a13741e38a6903f207fc3d991d300b236424a2c1af008225125d1d295128b2cec4474939940e48c2459c93912891e0e2f18783116523be8b381ae8c3f092c2b0843c86431a7c5d14041808206bc19091c5248206a407b881301823a74932855d10990c8602082cd0d4613740d787e1101a3f1c5348c0f209a182430185410a7a16a4286835f1692187c190843d18060c04189865f031a46f459987d511dd0c8626e8d7d06412e6e7f68432927f172c8494041835e24fc8e29241035203dc40980c11d3a3d1c8b384f30082092a49fc2d109ba33a41a3907a8c2f492443445a98ab224fa146c5a90512185c14648ef889a23bc4ba4a9b818e03da534cf4722ce092a3c3d2650f0d00c60188039006a31c24d9d115212523a69038a6686e733441b98efa877b0ef41e483bb11ed0ef648083bd14b90f1e4d983c7078a23a252cd19924090ee653d83b914b90efe52c8a65077e299a1d4c3a9212528ae7348da31d064ad469549e18c06092c17d8841a4e628da0d7cf8d035e210428e8a2a817f26344f089eb017e27a2515d2c50aa222568d48570908306bc4558f8d0feb46a4601468582163fe20d7c4dd035d18d630e89eb11be09bc4eb461d8c3a09ac1388a1e8c3b240413688ec8c2f1cac924445188a221020d7c1af1f19104635185e908210da65348430835f187429e87e1035e17fc302887b0f0506be7e3888d068e18742a08a9b06d232a434281ae86d30eb433e8baa835f297c35183690c1a28ac44a830f0bce1fd411d81af173638021b4c7e10d46297c2a085650a7a15443018cd31806185c45c83010ae6197c189848d03360634224863506d207cc4f58cc713d12eae1d783ad031e2eac9434a9b9f1a0e4c30e87e10bd21a8c16691d70c0e18342d287f88c3b3f1c40687e11f1a147481188ab106a40d445a87c30d3e0c0442d82471ed618741184a9785c60a3a15ec2bd12a9181e2f4887a8b2b181c66142e18b2a0b8231ac635233247d454b8a9a99d3207c1e48aba952f0ee454b4ce79c320aee15d8c9499cb384470b83731929338e25e907109711a6e34d865e99bf1ecc4614cdda43603da507d163141d336e9098060956b2ad48598ca682db05b463684b899b33a7407b4cd38aa21fe23c3c7870d152ad61b68ab4999f43fc67c8d99229236aa607d1d50f65126e24d8c0e86d30da464b836f1c3d333680387d4998b1a543b24c19a4ca3fa43454ab586ea327a4c2c09d049925ee55a897b13092ad62288ab4946f1a2c60c82e8941f3cb40b691109413112422181430e2127de7af832e906b13f441a49f38cca0f5a4cdc2470aae300a493ccc51cbd23c6493826d04e223c2477c26d04e223ba493c92704d628da470c99b1412283c39e89f2907b09c455d47f591c227dc47087f5107933262c182668063327c0188d26998b328c69581771cd2393474187411a551f362f687cc96fb140c5be4ca980224042648c433086212b42014c8b9cde39ec1b78ca8990f322c6488dcb06e6321a648c36b06de3242645cc8b1b8a0e146ee4cc38c0221ec1f94cb986ba13cc0204411859a48e218bc411062d002e591800a86cb0edc1b2474180721d023c5c5530f151c2624a87088fbb438c3ee47db89e61f6a3d5c4ab0f55077e59181de8f3b2c8c3ce48bd841e22f243ec69f10f932b61e1906680eb187c03a4b239a121f8219dc33b07f11bae18286ea938b1a5482d45f38be641ea2dbc6950b6d1c6e137871a8deb0c7437a418385f2060a3d5c2f91e7915462a887aa850706f414143699c2638441b48c94835f390477d8d5f1e1606bc70942f19e720bc44e2488d9646223473a836f19450a1e14383791d910a1e76683631da505960b2828695b7105456d494192824332631cdfb1ce6133c7424adb88362b6a5e7c03d0107441404146cd9cde39246ce86cd1a4d22565158bcf1129302e1c18e7e96eb39fc63182011bc51d9e15992370ecd225e1b28f1919d60dbc783436586ca225a5b9ccad18162dd40fd8b72995b316c7cb81fb16dd32ae6558ca720c2328a655ccab1cd20e1c7404cab87020dec73644a7894e395a650cc37040236e2605d19306ce08040f98c0a85c7092c1718250991f3d1c1254c899b721b4475e4b8f971e12f23e6d2370f9921d617f8fbf10e9129e72c83791ca90dfe55584a706fe32d263cc5a7088d31de17f823098d70db4765428787ba0a1c17941138226066262ecb6f1c4d303e7838d7308463c9a5e7ca5f03fe2c8a03cc0790f3d2ab661883871879129e5558ec085e3129c2558aac84ef095413b4287845e0a1c1784bcd8a06157c5d7c5f50d152eb60a38446822b02bc056814713ea49f422281150f3d2ea65ca912d08651fbe3f7816e973f2e7c5e6836d17a12e7e1c3836f18b9026604c8230970f16b46108df903ee369a502c8570f3d21ce42b8872912f2e7c7fb8a048bdf17bc345466f82e6366c5f981fb1b0d05ce0b9866f040207fc602409b81360d6a44ac897112a2e1a44cc8990a1921ae1b38c4c8b5b16b460781f317f90b9e173886a974f21a487b4ba38c361a2a23dc68108f524de5a8853b126d2e7e7838ff719a92e6e202844c972f123c251899690db12844364b899192066252fca5f1712321a501ca0312921154505436586fe0d941bb8cce972b10cc5c7c43108ea12e24ccc4a30936) (ReplayFast.packedGroup 6 0x9744264dd1a2064442679c095076921769558dc710ba379a483c8d9120a24048f688f688d726846848695120e11744ab892d100a259c2358958920f256c4d48a4d14d6068c483466d931a27a44f78cf313bd12a6496845f135d11662ea8459095219b420f88d698fb13e41304ac9827a290a254cc7d1a59127624e849f09522b226e5c95708be29426b6ca8b1fe931ee63d836f1ad9372600b911e8de31bc46c243fb87f61f5222cc0e711f2116447f4d9f801e38fa4a6c45308be25326cdc0e7143a26bc53d8cc511fd28ce138826b146531f65f480d918f9363e219842d021a3fd26c3cf4f1e9935e65108f2d0cc9221627e8fbd110927264e481e69adf0e947a34d63a20e0ed20f4cb7d223a07a41d44c839ec2314684a8107021227d24ebca2121460f5a1d6c9d71a99033e1d783ad019e4a825fece651a4a40cc72d49c981b227225e1cc830da2327a52fca5f20c639fa52fd19d193e0ddc65147f79786307461280351fe1165627c8264812f025c8b341e98b2a42fa0f3cbfb21fe313a02dc53b03ce07a402d83b48197032c3fb403394be19dc0194a459e0e1b446f1413f8cfa04fa266d1590a323d7487684cc93ef27dc6e58e171dee31448ac81f7148a07024fbd0ff1bd6363c5fe8dd513ee472a148c1130521038e33d80e29ac340c48b7495d9d560dbc65945bba37e145c2dd46f59b8e384c0fb8c4e8cbf14ac37a444f889e11744ae456f87ba15bc3b5865e8bdb00648af44c98bda13226aecf5500c12b1e56383d682ff0c1c0bf4d09920226c45418a53033e3422235c0a908d5275e63a836f1aa1227e4f589e911be275c3ff898c8aa3154460146018c02227a6a2ca171352299c53287ff11f134de5358a171352299c37288f8810728c425a808293a326c454182f914a519de33b91169247248c05489d099b3188c2454abf957e039a513cebd081e3b3a429c85319b2289a69ac039005e2f7a513c853144d3426054928c99d310148038ac099bb3994731862d1cc12b560468ad4997f304412a8c16941f0954476409d813a283a65ecaad178d31ae66e8c6b070a0e1c76c4c6b997e0e0c65e48d591aa33a41c18c6a91ab3b0c76c836b1d99232e0cf88d489d7069c0d088ca887f48fc825925d087e13aa682c04f104133fe2e385cf0a1933ae2188441087d33a676083711d7533767618ec1071232d263cce290a1a1f6463c4cd9845e143266ac9e913de263439e89de99a7334c0fc82051811334e60e81fd1be9330e0ff820517f532e60228fc299530fac2184ca5986e07ec7044c8f81ce31c622c8bef88ba2582143c2871d86498475e4bcf986e054c6a14baba1ea02ea5b2c36b1cf122be1a188ae95b73dec0b94aaf97e22aae87f8c1c8cdf368c60f82031cad13ae3fe84b882e713ac337817317dd2a0642d850c944f427c286443f886210cc21f8aae87c714cc1f149878bda0ac24a0ce6f1a4e3f4472448c7a48a1d6244bc02f00d921fe017803917b921ee20d841d1a9521be28f854690c31fe42ad855f10952126028885c90731f241e883c0901b221c820480b8bb647ec1fc47cf8b42190c2ec437f86fe2aac75e46778792231a1c0cadb128100ce87f803286e71f3c1b2c67715023c441c08cd481070d9444b808306e500ce6688f0b0066371a401c87b18050eee1e283bb14b5141e5b28dae8a0337842078de6894f47e44c3429b8b0a4a0a041c385255d01e621988030861010602080790fc221fc03c804106920f7412280d1101a020c41c826d10dd020e43c81bd037214040418f9525a2129c14d88388107141c4308b490ce501e603c8041179e03b40418bcf00f2147c41a91a90ba5020e3028609062901e6020803d01062eac020834710162f3c03c884910ae2ddc22587d518e20d2495c8a27243a010401e8393208608e48cf4c718082202c5e780791092215c5d5834708962ddc0898349257217dc01e8fc30faa28ac3668975078a43fc54f8d9f086e36925d5cc7106921374020803d175620341a3806120f6430c33d82d106292036056880c991b05ac2454bcf979e01025d5cbab18e3010401e808381da020a5d5c041007a202c5bb8079010521866be886090170654074880a90ff03a4076887e902f205c29d42bf89e240e215ec0e7057a039c4ee82bf12752e8e33d830e945305ec79d4113821e044a020c3490081289e226897504da256c5148455144d25ee3928272858326b44da89a7073226c215ec2c1057923866bd88e09287250c4b2c96506ea0e1c6ae497592f625d255ac8ff119e115447d4a9b94f6258c22a8a6e928b0c04128483da0f6207c41e8946913f21ec49f480388ea100a1afc5a906bd187e18482fb113d0a7e14f8c9f100639aa14fc29f07060e14653429f9d120e1c65241af956a0a7a07bc415083a34b2020c61f01ee030454d81af1972010430f8fdd035e251407b461f835e010440691ab068e187a534c5590aba213445549879b8e261c64648ef914e09c48e4461f94d2187a020c1af0aaa336440681af00820d1c8b387b30c69010602080f701823f740d788ef2356187a477c04101ee030454d88ee808332ac02091731b4606bc2aa880d1cd20d741c8904d1a5610748a787430d520d1c73887b3065e01646fb4a698f66323a4a2c0c10c3d0106020894514d24b144558cdc94d3251465581af0082)) (q (ReplayFast.packedGroup 6 0xb9a401c30f22fe0c323fbc8a524021f9613792028f871f843e188ae89d705540ac8be6834b0694275476581ce366c34b91eb08be24b44b1876512951e2e64788d689f313e42c182648ef732245138ed4887f10fc45a868580622cea21fc031061a062c1878679087e08dc17992d9039643ec121877b16fa19f40c78fdf0aca1e2c0738d9b0cee1a14457892708be495a342c28f1f7e1a143ea8d448f170c3c33c92d9025e35b46c7443fa5b2266c3bd92d916fa447418786790cf60c340c6818b1fbe44dc882823d05e60a3c15981ef04360d24647843e8ef74b645be911d061a063c2a1800a8eab0d0c1da471b9bce43fc78546f189464b5234dd02302e5182e29f850c8bbf3d648bb45ab8cf6246a2c8cd431daa36e495a8ebc8227044c14443a589560e92247ca7108ae259a1d8c48f094626b202dc5db0cca016a067c3b10a76033a0eec1dd0f7900c6018856f843201022b6c0110aa3456c27e915e89771c3c38187bf1c7a45ac6f7449d8b56110a065c0cb0765126e04e8246889f113c073416b82d63362235c22918f9116673790ff1b5510fe07386771552495c3aa91ea879b379c3688f0a875f032c1e683ae86731f8489b83cc8103020402042698bc2177a071c8f113b6283413788ea80eb10b46ea8402806300c403a8339048a280203ac0e300ea09a219ccfdf006109a601880e3116a083c3f085651fbe137485282f705f60f3c601848d0fb60ce41348d36867342942468565080a039c4d0845d1a1211ac662892c84d312b4073890705823424054819f0d2a1d9450d8903144504fe7e28c1c81c74a6401840659b5637f40fb8c24806707ec5f04031806200cc07182451fae154445e81f1048a467c60191150352147487d8b7d07ba20e42a980af048601947c087a91516375409f8c8f077e2912032c24507ba03ac1a19177015e02b40a3844500ca2812071c03100ea00cc01880e283d309841348262838319f418940e3848a0f746018551212a07a410787db22ee19dc2b28d9b1806154c89b851d250e43ec5be80e3069633ac25e849b1a6d038e1a183d7076a06540cb9081087e10042224033806603ec8e780d3006214741a18551180643ec0f882cb059e083c10a85530aae44540718435210212e419c840517522be4095802703810e9624b8ac28383321c85086d10382339437b86fb0d521c947b7827304aa38f219cc12f0702235a019c03100ea00ca0cdc271153500ce0188033042a1542019c03100661542071cc0301c6155c18582468067083c165819b080a00c4019823b06160ce41a587e10a3a159460190fb250e07a407183d713ae154c1c883b5032a420425c89f7139e366a19cc03306860c2c16581f103361014018851d21f60ce48f589c911190ce6071833514b10b864a79285129a254a0cdc031033615420e8c1fb03e62fea0cdc2cf006204bc25e8459027f3ce41788bef0939038e5be85f51005027e0978d7c80eb182c30188028067266c018c3010d3e0c4c018823d217a4414121818f031a0f742b280750066027c16690951f06098433b8635145635f4378832507ae1a6c599848d156a2a6c58f8a43143a07444f4409f8a3a40d491885310a5e0d2c1908d6307ad01d6180869f062608f485e818f031a066c1ee856d059e083c13080750c82216c3f28cff0b46167c1d2407587ba15b42b2867701ce366c22980750a7e15ba03ac0e70d2e14742b2848d09a61e4c3d3807505c228e463c4075943223ec2c88a6e80631a7c03a80310067190451a403180ea00c434f83010ade14c4189851d027e00cc071832110fa063c85e834b07ae25041da8d9f146100ce28e90230f16182434d403180ea0c0434f8313031e06340c583dd217a15b4314851d0ca6191c42d90350fca22e42fb8603059a165c01987f3046e3f0c802800d001e00440f6828904c216c42c391bd1666227c55a809f1afa2ff401887f6813f09ac1388951146500ce28e80750d3e191c42d90350ada0c041ee88b9048e027c1a58d6f00ea147434f864710b6027c81a82cd0602091c6e9856d07ba22e43f285970c0617dc329848d0626066c85e8565067212ec38d8c6d244e421c01984b48977091c2cb83dd1f8208a452c8fa3097609c4019812f12ea01241fb44bb8b2e12ec019c405006512ee09788a718f6357a19cc34b0ae60f1c19c8a390ef6223219ccfc1017d027e03a869f0c8e216c81a82cd0602091c6e9851d0ada0f7445c87e50b2e17dc3298313031e063485e862907ae476c7e083390e3631b404f8165244e00948438027096a101444f861d10122e042dd84bb18491dee47388b3198e27fa38dd11f001e007409586351afa1fdc44f8c8b1dae1f4a03ac2cf041e085403a851d0a7e0c0434f8313031a0f742b687e50ade33fc3bd85a3074b111c030407586020f7434f864710b61f9428e82470626063c0c6818b217a15b42b2871b069601d440f893122220e94429481f90b60f7428e88a90bde214c6e4881080eb091c39582291ba201d491f917680eb12d40978075009246e48bb471b891a091c10e81f107ba0f5c1a18fc105c2376c1098abb103e25f458f8bc3129e248c34a871a9bb70f7442989409bab498c2194cf3a08200347e149419f82091c88f8dd119e524c63858213111900c601889311916054c8198e2f1c920b544a04dd38eb2) (ReplayFast.packedGroup 6 0x30b2276c0a114023a442768eb7046e394c71d80d9040a021c5058a050b030814027913504aa25ec2c0872094171494750895d0aaa225446f4a0584163812500c03113ee27fe02289fb842a3f0a4fbceb709da32ca4f9c4711e59048e0a9841d02452786040843e93af221c7bd47558eaa1c2a461c3d7118519a633d8668864b0f741924947887e094249bc64d0c8621a454043fba4260fea483cc5303f6386232dcdb706da36fa1fec3fd0a4e22b22f6c4fb09e60d3432d42ab822a2112148c2ab0521174627a84f10bda456a1c6c6530ba108ee11d838c83a307447d1487390be2ca2300c20f090911ce221868b08e621ca1d9c42b21490e361e7833506aa0e341d9423b879e0cd433e8d86831341d402080fa82130d0c1fc40c1822a06a4020890701e6478c7bb80c1018618cc095810d021224dc82a4109847613444a38189008206a448380f3018e04348e780c102121fac185812f1baa18043e24907808204540d48f611eca04bc8958845021a031406380eb1142451c49b82d0831304540d4884507ba08ec26881150352030406180c50f5218cc08683130d460624168423b821242944f44189926e251a084c115035201048958845018e042407589d71141042608a8f63251204241668932821304540c4812b05a201040d48907108a031c062810923020c2c018853d0fe6180c11d824a831306a40c4811525123d541668fdf128d06260c482d093af04549448f5505a2450c095481581d620544fa41158352275c3518313007e045402182cd120e00c47bb8047001e27824ebc115006200fc0218f77008e003c4eac8ab087924ce7aa8946822b00c401f80431eee011c00790cf022a251488a843c9233433c2ea811485c7384c8368e18844b1534112423b84760b8a46bd1a92095075e29581d690e33c2477d83711e0d21061c1887085c709441718840916f0c0445b47838a3a1554601903500621e0a42ec8570e21204e01690da8e771c0c8bd44b394ee3242248cfc10b0a1cea170c94705c209b455d41e78a8a04560188115025e10140f380fb0fe624bc10781f101a6092c1e88f4719261b4449943cd8966198a0f3c11503ce0f740218f61025e06a47ef83130cf6235a0f3c11503e2034c0978f61190610140848107047e06a4185881320ba083c1dc83cd03ce21740278d8d0da2384a08ac54500620454248821504a1045601891a9042a124412480af12320f7408a81a90626496c7c086791e8e1ea454589f2822b124448c83dd041e0d0c08a9176923312447ef45879eae345a171c24b05c608b411389190b0e28da248d1a9092203ec1e882150062092c7a383d50a8a478c18581a905963ddc17d8a1113aa275a4bdd17b04aa25ec3834491841e02bc05682392146151429f8f6305960c2c8d4925b09220d0c7c88ceb0f15124624889d50f1527ce1dd83b91f5d276e34890ca89231a1c24890c322ed275e25e87c493ab10cc2188a77097211cc1f48bae835706ac06383d301f1274e6778f0d06de3c7246bc8d722ed14d629a920e8c2318c43088e8c939f3a243178e8a93932e6c796499d82ee335a4cdc8eb02a6250a0ebc25500a6075a4bac5a91d39254e59584b492a3299c2b58a6a929f20d487b494d9c3a225a32ec67d0d0619720e8c1d124992506649820111d524ce4998ce6926b013c44b493399263d5c4754931a53e371a475cb9f11d5020e25a808306e524be5518dce924f06e4031802487fb13c41fe47ef85fa1fba363c6c7024112ae28991e4877712ac1dd4897912e00bc893492397f22ffa48dcbab1e5d026e23c809a918300c41254325864a230224bcb531dd10eee4da84a314fd0ee61dd83b887630ec424b4907a39e3ddc4fd4497935e125c53947419cda3a3472887411a5d232e0ce88ca880741ec201490386ee39b2435c86b18a523c65c087d317ee07cc60448ed9c86021c66b48eb98a631341ba8bca91af00741f68bac8ef7465c4ad466da48e0c4a2e8c5230ba110fe21f830106ff19b42a2837e8ecb0c6418d8ef08b2339a420e8d2a86ff26cc1bf43cd9a662aa21bfc03106fe414433b437f80621d9433681f1087e0914120837f21ea3c2c1e6841d080a3db21bfc5910ef60dfc45ec427025d22e601890508ecb10fc018823b20a215941eb8a210ec912763ec849d0bdd1f0e26084c5098e2a52336c43f060201040189051087e1f0c1e382f70aca0bec33647c38f861474018843f048205cc33790fb019e2962337c66f10fb330c65047c38062414445a851d006210fc1208b7d21f621f41eb87c3032a063c0cb880d166622e2454c609207522461b58d40887f10fc01892d882cb00740b2823090db154c425443f887e00c467089b2892b21b4454899c874b0e944e789d3092a27321b4c36909790bbe177915711210266499892f126902561188099012a2e22255c4a1095626ba454c4a3141510fe454843e917305cc4ea48a980623382450c8110695227e47688fd11ea42ec47b488d8a7a226a43ec34313e50ea632983a8826b04c4822813514610ce68828338874b128c1d2485396463322173c67905cd20e6215922485fb0bf487047db96461f6a319c1bd0c650a5e181829687ef13d41fb41918d46064223dc68708f512662ad8bcc866f126419b481f881a228240ac18b1089202620e88148f770f743dd42e78d06))))) (q (q (q (ReplayFast.packedGroup 6 0x125e13d86a102ee027424b46a182a6040466b8c99083a013c0fd86a08e77085465c873b043e33d239dc233042a46ac4fd8027001e003465c821f18de1cec8208a21017629a41ae421f8602085445440f593f6009c10a8cb90a4246ac10f8a2701ea30ac74f8cb11436182420e817904663acc71c8657259a06cc04385d3084a165c75881031d8a3a941a1837b1d59289e10a91ab13f6009c008800d19721544513823314de33d439d8c6e94df260c17f88068e77054c78a8e2d1d1a391c20e804f01b207ec49a806d09be1cec35b4a27944e267451aceef02ee33d24cec8070c9a190c51a421f842a27ec008800d19721fcc8d5821f05ee05dc1798a1b17a2472c2a8874b19321b04027802b119707ec653421f842a27ec008800d197246ac10f841f1436311c7718ccb119615440a98e0f126a0364731421f842a32e48d5821f083e30ac74f8cb11ca2054c28b80d906f6225c756805106863a9210fc233042a46ac4fd8011001a32e42a8899d18a62f446118c17182232fc043888306f61d0c632870f0d520d0c10f8c5705a6133c7df8c68933b27ec0068011042a1544119841f004e32e48d58153129a02a44ce808700d5253664e8cd71932472c02781fb104101ae0a9841f133a29bc273806b129a3262537ce6d129a37ea4cece431be2253628b893489cf054c20f806b0a2e26744a6406b9c32241c027825500d61adc38787030446139c8bd499d883e145c1bd8343133929162118517229928de476808913e63c02519c153168d28c61ce8f9e9457014429581fb22f50d3e138834e944f289c0bd817719e1289e66581791dd9286e74981771961049e2cd8126933b3194784899d1c4d232e28885171dc516fe2df88cb1e0113be18d84ee9433148441d45938d2a164a0fec1fd1a1d28460208bda941b14543bb87011eb9282e149827e93b33144440493f927e08924aece8f016124fe1698fbe8e0b1c140ea48cb8202166c79f484189aa193425e431782a60c5a1fbc50307ed05a61ee81688f0700bc391476586f221022acc69d0f050c760d088ca85b70c743b2429785b60a5a285c5591f910ebe01e83ae87ef142c1fb41918376064227ccb2309f105b67ef816c900310742899297112d0dfe1ea837e8aaf172c960424784a2155c12347f58caa194c6ab47838c362b12305c5430c15155e2ab87f48da7460431940e581ca1b4c4004647880a33322c0c25118ee092a0b3cd670b02360c0b383871901059e0b38bed127e342c3238d670b02360c289837906da0e0c6bb8d711b022574193874b0d82276410582150f0527660b38bed127e32e468549cf842a33ca4aec40508021f5249fcd310b02360c6b38379040235dc1c386d119020db420287d5070235c4200d0fd08e2140c1d08401235e215a3c1cd1b0e46352a323cd67005e24fa2c0c0311a96191c6b385811a16146c21f80d301022fb4328c1591ecd191e2c08d0b1a62080449f4581806225746a5816717da14940db8d6706de0e146b88d8121f6191c328858110b61e0a4c3c0510d1925761218c80902705641018812927f059c5f6484983e201020b3c1672356342a0b3c0411ace34c41088d1b02ce1bdc38181f11092360c49f8c81047a348412a916b068e35aa49fcd6706920dec6bb48499ace0d241bc8d768b03090c11b820b1a6232046908d1b01b2021c2c0416b801e024c0b5472f832e0acc4f2461199ba18444e7469b87062d9232dd18122ea0b2c5d1876685df44ac1774607a04622ac4c3425f84be092a255cb49035d104e7868f1508263592198cc85178e080464d400b86860204069800b14163952005c00b080a12ac1e884f31f3e181a005c08101a60d0c202800b066203c40b981b903e203ac5bb879f110e257425583d107aa1a6c49c872f0cb608e483583e313b217a49228f651729196e1248f470c0f43fc32d44ab848a0e9a198c6d117e636d44248dc080170204075834307a2034c00584050686020406983310da22fcc6da84ab1b7d0cc628f808103e24b1434d400b8a3e446c19881f10d3625740b985c5127e1814303800b0eb10cc620286d117e636d46db802f00a2448c03784df0d6e1aa4198843706d636ec2128dbc941736cc6188eb9040201447b4499d82a624d2179c99d1ac90a460cc82f305221a2a0b4c16920092816929898c938b0014025822304a607aa1a7c34f195a3eac4e24a018d460b3465749f78fb2110a4aec53302e5220e21188828e431514073468d840249da094c2030251126e069879f009649da157ccd9097107de28c802d0406071207acea10d1a30b424d8eaf01ea381402782af1b6207dc28d87211ca51a36750868d0102126c757836306f63aac1918cb28e43038493b449b9ca6126c1a48c2c8937126c3908eb6893703d4702849b12ba095411e8e3a92bb03d470282af1b623a840b386f70e0607cc8b589f689373a8465980f5055e25741c28eb50aaa300c32c849a93ef0d0c753497b80a24b5a390c2af1b6208040168515038a1bfc3a48ea10da21c84202812f1a71229611c826481eb03d4346c68d1a711c861578db10a364702346c2af1b621a3475040f581ea30b4276c211008103d675082af1b62394c10080f50da10abe1578241047e27da157ca011d2213b465982351ca638ec65c820b1c0a09546708803055e2292276c4ed2356) (q (ReplayFast.packedGroup 6 0x20ac20d841d197633045dc8c72890b2ab427280d9090a146c1c392791d8d13966d983871b7d12167618eb90a2a261a1fac03104a10bc601283f51145033650b81a912b603440628485019a433c3518f9b00820c4c079823f01421cac8d482450472428c7c1801905e247244d48a6b149a25444ed449b8d224322178c04124120bc425e8d2d1afe2fa468385150402126a24bc88710a11216099803f008603ca066c0c50352034404080f3019a25c411c83a6819b06a406280f31f4a46a448c82d1019a1e7c42b83d51ab911ae3f18a628827179c2c28fe5066a19940a18877089507960f290d28807100c1bd83871c4d100e64c8379192d0eb6040902086bb07e4606425d84ba1fb20ddc1bb10c10c5e25281a1212e3eb40c243118b0641aa177cc3d03f6382a0fec2ef03fa2f6a177c20503f22f5a14ac1531001078e007801d08d507760ee87dc819b06a406681e30cfa428c11c8312850730746108383184509de20d841d02cd08b610485d11c7d078628f86531b5a4a1c2a9884b136505f6329851f062103d6734817d209e011c75e80f5046a08cc66892b7189e03ec85a80d91c26078474c82950cb623ca0f0d04f008e149c0db85a52306078479840f5a09e07c472080f5045a3b7c11f824119a23c2410b8c4f01b209dc0e68e1281eb390475e904f03e20a0c76f823f0482334478490b5042e384c627804f04aa03d414982951e623a62141ce411d7a413c02381b705ee45d474c82d50506200c1778a1305320e9c3f24283808e196a116d04f02fa0c5a0f0c28303c208b218bc2f71d7a011c32d82992401042e085888084631d9478d836b1e4902f66a680bd17be0c5c6ac834906b905961ee850d046218840b240bd875a33f418b8d5906da0e1c6a88c75012601144fd80bc875b349410083171ab220ac368838707060db41bc8d55080a31d46ab8d510802354a1aec3791aa50cbe1059022862f10fc0408bdf062e349410280311a750c5e21f808117be0cbc6a78051062e31d401480d300de1b043a5843f062e091c2928c7501022f7c6a683ad070a472c87d87f502cd0cbe21f831701020d0c07d4317887e02045ef80d3048635346928cfd0402146c0188f6702b234ea188cdad116a4a1c436422f8cb24b62116c22f045a1f32179c9150ad6244a0ecc23f031e27fc186417d842a413a093ca051275048628a881281eb1c148e140db8a66231a055cca701b63a0204cd0e70022260a036c92d131a01a446c406ba5c20932004d1ab042a27ec65c800d0022009c0be800918a6335c03682331cda23b406c80991e2a02ac74f855100d502ae10a800901323c5465c91ab18a601b44fd802704660bdc0be800d09cd026610f806d842a00248d580f50a4201b404c86091cda2634811890681333c447718f150cc618c44da406d85e6002410a8cb919ae46ac629817d01ea27ec013800d0fe63c5473680d900da386440c882705263a7c13f81270e5a104c3648a37015500268d580091846085465c80f5131a04840ec809911b1076606289b104da267a090c0991eea236204cc271136101b60fd898c801305f407a89fb004e1fcc036812103b2026400480d90e81026610f8609042a05f407a8fdf05a22d440a9809883b3048410a817d01ea27ec0138cb903b20c44746899d053d07664fd8011024208540be80f5004e32e40ec831181b200220ecc517062e0dec7428e81035e0a7c2388f790b5e0d0c201412180da08540be80f513f6009c0088cb91932232c027841d02a600ac26586b70d7a137c28b87030db233d40ec8121052604047128cb080db05f407a89fb001a085465c8819104e0a4c0368cb102a61074080831109c644ea036c9fb004e03d40be832f0013054c20e800900da001400386c70155002635e86bb0db21b140048120865f08544fd800d004e03d40be837b104e14cc18c8cb901b202940a9841d065e0c4409084e109ca1b54353870f00a2271471a8e731d0244040d7432f820239420bec21513f6003c65c87f30a4246ac5f58c7f065e27ec00682150fe605f468c904104a632e463f91ab17d603d4013800f1a3e021c6978a2101b202ac36189650e1e0d742a4822282fb12143f9817d02ce085465c821f049912168d587f317d6085465c8c7f13f6003c290832f9a5e03646b28385065e35fa0bec7f3042a359428b85b323562fac0278cb918fe34bc85480d903f6448a07ac21519721fcc8d580f517d631fc0be80d91a5d0bce2908215036e1824344417d8fe603d410a8cb918fe0bcc6ac817d1afe46ac5f589fb001e14842428d1f1a5e0cbe6b2896506f63d1c7f48d7507220e7c880884d1ad20cbc8118d18865f07ec197919112f5121610a8cb905e6087412642f3842a32e43f980f518fe35948d58beb13f6003c00682331a5e347c4b2837b070a35d46bf83431ad20bcc68c8485208228841858c1885e703640fd8a2b232a25ea070c0d901c233b207ac9fb004e003410a8cb90fe646ac07a827b092e16cc17986a10466139c629859b110647cc3a185f70e4e282c16844e78202054c3e88f710db20a4c3a38f7b239625347368e4311da036427346a194661a82179ca4505e5125e10a8cb90e76125c51a4689a0761a244558936892f08544fd8609004e03d48d58cb90d42148412688a92046125a454ce6302ee329a350d037188d) (ReplayFast.packedGroup 6 0x453c575804721e22c041ef83e109c6000c19341e181da2ba4199855115da2b2c10883ac828f167408283e681db2bcc0f08b0301da0e0c58340ed81da1d1c3be81e116062bcc26284c1028d03b60f08b0315e613142608383160e03b43be8147911200c40aa8aee81db051c57d875303c22c0c579803901da101408c8001098e131421785a3064e453c1c184df15d62c1c19581b70eda14c457b41e195e600e407684050002109458090770d5e1d1c0f08b070a260c9a0a3caf300020db4583814703c22c0a0a3c36b15e503b60a38b03083216d41a4834301d9051e579841d0b6a051c1a48aca83b337cc26a868a828f2bcc00084c509821de40a98b0108c6168c3be87472382144c077d145160d03b65658af700fb131426081531f261542000c147000201f4897863100fb03bc000822f00fa141407681d907060c8c1b58ba083b3000403e850501de03b41178bb706da0c8c5ce40ed800201f4076814703b208bc098cb1b07062c7203ec0ef000204c4117814715e62dfc5bd837116da024c03e86f7064602c45878045082d01f61178b7f00022dec1b88b6d02622bcc0778323028e1aa403e822f16fe00045bd837116da18b407684c7098613042a88b69073a10cc5478a8d0ab22a42076c0ef000204c411780ed15e62dfc5bd8ad306e20ce45b640ed80020b740768ae085bb01f4117838302070d2457240ef80020b7408183d300fa08bc07743d38262020456542dd87a6000403e813105ba2bcc58780f101d6010c42242dd85ba01f40a391cb0e861aa42a8838306862e3216ec22f028e2d2c8e583d90e9605643808b5d00122cbc100915481df03bc16e4505826208bc583838316050f4e08c800100fa131c260838108660f541e88a8e85bb2b841c18ae4820701f40988af301de2b4a000c07d028e130c26284c100020b7408185d1161e107c28280ef15a6054c1e9897313020fa44bc43d3898e130c1e9896b095a25a2282c14705ba1744587841f020608bc5bf80010cb22c840228235047e02c459f8b61010a024c28285bf0eba2d3c38c893e8cb300040a382dd0ba22c3c20f84c50982459437b86ff0e9a1dfc282929125b62b4a282c093012214122e8c10325260002081c00105ba040c5878c8300f9040e0a382dd0ba22de497287770dba01f408187d10a1f0d245694417a2ca2c82205cb1d06da2c4a16ec0ed000201f416e8c830816051c230841715b207645894461805e00e45664417828e106c26284c125ce46fc3a3877d08c217e420b81d916322c3487e81e714d10b76076800108160b7456c8323082f2b340a3841b007201f426284c111064b9c3a1874715be1aa43be847121fa11847da85f9073a2b4456b8333159e083c53442dd80fa051c01791cb03b21d0c97386a90aa20b7420b8b1322822c6220bc32325e5102e0a3822f081600bc0ec836d25ce143a205c22f06da2b921ecc41b098a13043a291ca85bb2e141918b10800304c40a38af300022ba40ec80ed1595076621184c509824bac8e540018262000445e8b0081db0d2403e4001826201f40a383d9000103a6213841680fb051c03e841f00aa04c42da807d0cb2051c20592930a1101f631f8659028e08bc2bd81310b6a01f42e080e90a120db4294847121fa140c97492b500a903a601d8a0d25c901f632c81310b6a08bc2bd814700fa18f401780e925ce1422074c04506da14a4049847101623ed40638f8080fb04c42da8147045e15ec0ec805505ba14240db836d0a52024c19c80e901da010442b807c85bb4b943b787af1eb608fc16e41d9826216d4022909503b203b44224659845e15ec31583830c7d04c6098822f0af60e1c31f4417821a46ea1bac4c709821f0c1f48a8e8667131c2628332826308bc0988b7f006a0d0c5c8822f028e106c8df874306921aa432c4131828e144426384c506920d0c1c38ad316d2014419687570ea61c043be837516da196c202841f0816105c8e88b0f16f22dec80a8503026246f232dc029098a130423084630bf2054c5ab8b0f0fe63d7459046598aa22b92318c41b028d179e1a18b8a868b0d2456f4001898e1314580840f25ce4b94000802f0ee22b2c3558345065a2bda282cb3f01162db2117c505045e06260c4843e845f08bc28285e68c431f6484e45e7898e130c260843f01020f441a183d523c61f0c54787fd1531154e2da862b070a18fa117c0310aa610141179051097917462058b788aa7051c20d912e8a4b100c88d4505887e091401883a689f741dc08186ac828f13ec5988147177a14141a4834315ce2e0c5c980310a3601444098b5e89f7051c5de8525087e13ec2aa889489f7051c5de824316162e941b78b82828f13ec59881b70aa62c2c5c1836d028e2e9227dcb8309f60e1c58544fb89f62d322a8c4c7098a2d9a27dc50517060db45d285510a2a080427d8b93073a3ed41c18bbb08e220ac5da45af840207122a8cae70aa22c2c2a9c387170515465c1850501de0db419c8ba489f700ec26384c5040201440e2919b0659051e11a814723562b9a0a3c505169a0e0c5dd8b43008a024c8e680b101a641ac078855117260e74518809b09f627d402e81470681154601784c7098a014419687570d6a1b04515806f167a08144e78b5e88070f4421f42e388060b8a273d2950686121602b8f2f18d6121465a8c850da2))) (q (q (ReplayFast.packedGroup 6 0xc31e834315ad042e26284c10e8a453a052c0290116170411f87f3074e4252045cc83005101f60008409082a43e45d8400386520294001857b13c20d2a001c003014a0d240458ae516fe03bc58e841d00f903be0008029008643c2045c43f08060f548d24003814a000c0148509176603bc56f85510ea21d6c0858b99011608f45a0410b8a4a00a2077c00306921422052c0a501de18fc1b685290052020419c40ef86920292076c0291626100458d40a58006000407680a5080a03bc5bc8ad3085201f458740ef8a260e0c2028003000203bc23083270e861aa42a88adf084a2b82077c001085610a45d840ed8006000431f85090c7a144c1b685a30aa214a4354874323820e0c02a91510c550296000851f000600a40528b7915a6168c2a887510eb603b45bd840116da022c59f81bb0bad03b6014800316f208bc1b88b0f16da473400085a30a3e43a423e884b0bad0296001836d014a0e0c07640a586da144c2b28003065200a4000802f0aa21aa43a18327070603bc0dc80a517322ec48e08093239a3fa458c907f1096010c1ea889d12f9029607785330372154435487430002147c01485a30a1a470405280010b4606e40148b9d1636024c2ae804307fe43a483f82f108fe03c444340ef805e15443548743064e1d5c36080290002042c8e08135080203ba09ac5510d521d0c8e087570d8200042058b370fe21e0c5ac410b8aa21aa43a18003005200045d891c113b22c62077cb1b16721fc43c181c681db00a456f8ae108022b62052c4012526102a037c02d106100d612180288007000c0148001014a101c2068b0f00de051c01a89d916f50296052806f8ee21aac001806e814b000c26184c520ee051c1f080fd014a2c3c000863f169e3cc40f09184814b00a47958b0e8007131c26184c5081202941f083df000604d2052c4c7098a1dc435786ab0e8e0cac19684df0f2d00d601480010bba042c3154029814a0f4c12780ed005200d426384c3098a102407783e107be04d600384e310460cb2077c02907a6093c052840901da00d426384c50ee21abc3558747216e0caa052c3d3049e000416e80ef02f2029426b8333026a00a458c841d00fa0d12199c47107422172127c02905ba029407683d5087e0e1c5c84179814a0b741ea836a8207107420a8b1a81df0e24076802906de0e1c5d082dd014a0004329837e814b130c26080a5139a131c54c82dd01da0f440bc40a581da02940548029070e0ccc09a8001098a130407787e1071a245c21f8335049e2c742388353150e244428f862081df03b40528029070e0ccc09a84c709820e744b68081020603bc19f8b1c81df03bc000439d87a20b72081c0ed00520e1c1b7813516262e840bb811f16c643fc1208b26814b0b7426384c1137e02941e888da814b03b401484c1070e131c4df882f098a272c199813505ba00d418c80d3014a093c21f833508e22c745d98b91150e13ec0288102871b131c26089bf0152242a199c2dd06d60f4409a802901da131c26089bf12da0ccc1c2811f16350dae21f836a866704d426384c106ea10bc5474135805203b4000813506660e341b7838707122e8432984bc871b04d4000842b071300a4076836f070a2e72199c13505ba0f54127c02901da0dbc1c3843f1741071e20a8b5a826b071c09a836a846f110c2d58444826b071c00081350852000411b82dc826b000416e8555049e148c0e383890b460ffc874833308fa11fc1ee85ef073e4994943800f02690e2600082dd038e08de2018236849f148c3258570846f15542918d610ae1071e16e81c7079e071c0008bb9085600a407684c3098a130411b8ab3153e0e1c1a98dad071108de16e81c7073a0e7c0008bb9085600a40768a09089619ec3408839071a0f741c382dd073e00a400084c309822ecc28f84090bde0d4c55341c780022ee4215823707a6071c26084c7153a2a3a0e3c00108562ee41e982dd046e3d1c504844b088a167c88c8839032e071c12743d386860b7211bc2dd01da08dc3e1438988122eca1b5c02901da0e1c1c28bb683c3000426384c3098a1304215842921b23d540f043518c0a17643e7885b0fcd0cce21485a30ff50b76076802900020e1c2bd85230aa6194c1b790fb0a5105e6054891e805303b4014863f05ba2c3c199823b07aa131c2618179137a270421f8b7f071215ac5bd84af138505e600084c702f205dc0548b7b16c2243432b843f25da243a199c001098e130c2608333153226fc0bc817716f62d8432b84bd01520fa44858b7901021de45694333898226bc1e88001098205e40bb80a916f62d84490865708064bb449242dd8c7e03b426284c1046e272c3e183d10152245a11bc4c7098a0f541e789bb01522422117c41900f9078655983cf152500a6014863e838f011c21584d7026500a60768343005103be2918dd880532da431f80010a3e01bc3ab870100522dfc0778b6d0aaa43ec6d686410caa192c1ee885b1d2e1db46b0839f116101be1998551166a13b456940298a1e000401480510aa21d5c3608b4501b216340378b2103e2413a077c7510eb61d5c38084c7098602240458351167e138411b81c7164103b657980ed15ee0d0c2da40ed81da2ba400081e1080a10542048b031602168c8a88afb06da03ba0f0c1e10d521d0c3a986af01da2ba400084c3098a) (ReplayFast.packedGroup 6 0x92a041c03300b64b242a0920b02121f840f880410d4628043068c0f0eb22cec2f1817306ae0d4c65c808309720bc202dc53d0a8200cc90581090fc207c402086a300b60c540c78b3b02fe1d54001808902e641247fe8381086623a2001c5ff0b52000a0bfc05b03e2010459d8109087e1a8c2a0803324161f84343857d0f920e7c2c28939111a169425e88ef025e036c0fe88d480b71504019920b02121f840f88041059a182401881f90f920e7c46e805b041a25040bf909506d108363f98cb906d21f120fcc0310c12180c16683430a7a1504019920b02121f840f88041109a1e143118d790eb212e41d28b870fe600243eb838105e609ac50b4109806607c402080c703524772019c1f90c0604240d48033041a07c402086a304da03cc4ba894084db07c40fc82cd0212482435181a9062614f4304829b0c061504106803303e2010405081a906260bec18080ad04721e1c8518b73076e320c0bf84bd097210c41f48a9b04da28745118a13062e267a0bfc17f23b10a6e0d489d70eb2279412982ab06022e545c783810199042610681f9006607c402085f70212134485284dd053614f4304892f11e20b6c4a08c8303e609dc01c83270e8e1df415d84670b2e054c7f890ff18010b6e6f9850b10990a6e10681f9059a042485281ad006607c402089d71ef6026c8828940821300cc14d861d05de0b6c130819703e2010408442ef853607c402080330d460c4c0c6810994b2066c08481d085b71874395829b03c60aec28186a303f21824301853d0a821f84166820d04720b6c846812f05de16c43418b0518f2066a177c503021a109c1f7816f11321f1216dc29b057607c4020803303f218240f988ef1952066a15dc7e10ff21f6c30e429b83f20b340f8853d1016066a146c8f511b223fc39e89048337066c55a41f9806607c402086a323be414452c83d710f9022635191df0fc2280430689390eb20f8c11585e2806708340f880410d463f0c008803319e610441468089001206c617781f9040a3042044c1f119e63f0c0078cb90a7a150404481b119a630c4301878711d506c60f89049197206c41c38bbe836307c46798cb9036e17dc0d8829b070e2f0214dc1f905360e1c5e9429b8c2e17fc30487f90b52098e1b68c34836345241c38bc4811307c46798fc3001e412429e8541036e17dc0fd820501123e84449884d109634446ff8e0d2292381a044c20503e233cc8248cb90bee02247978609128607ec05d85131106108c3a387a1068902260fd82ba806707c47e180270022003c00686a3209232e42a081b7041a01042fb82531eee0ccc20882630fb60a3434386830b06165c17f8609001216c419c840507d60fbc14d8361067e00cc04481fb192a03640a988ce81130b6c6048c4b18aa31346148bcb036214ac02985110a9604040449046867f144c1938743067e0d7c1b581b123e6317c62c854b09dd0dae8f98c1286bf144c19387470f4207ec1a2c36d1c0643ac711433f8a260c9c3a1870f02ce16ec31780bd04660cfc0fd8d0d0f7e345219fcbe317ca2f5c32f8bd8867307c402088ef006609dc47442ff862a0c3c0c782fe866707c43958fc3001a20648eb87e9140100ce0198d1283e7043c5ea81f317ad098e13182331ed50836351803123be10fa085c20d02150cae73687731ccd0bfe1198260818b031c062876885e310b42d3807485cb03dc20c8d2685bb082429d42978da23402147c68b0c460d7a145c5030939093e1c183791bc50386016918c815703840554231846221c211ec0e71b96262c254873d131108be7aa888b1eb106f607389af08a626aa0bfc5ad11e208040f983831821043e10081fb19ed032634e8660814b08bc2d282ff051e043c00e865724f60a2c172864f0caa19140de824f10be02942eb85ed0552149c064817f13ea08f47c483c0819316047e080c90f89093e28f85a505fe0a3c00e86571f7e0b9432a81bd0f9227e411ec5a5051e043c00c828b1f7e3d54172817f13ea0204450422f85fe461443a41e18a8a43da0bfc2ff0b4a4882094cf231bca3b4c6ba8f0902523192068c25301a2160a000c00102fd071e000829683770004815417980021baa0a3c00112dd04d600092328263000487240d580020352085c0010dd9040e00086b281df000437740ed80021e6a052c64f0c8a1a2a045c08b162e3672045c03b006e349a03ec84b174d015602a8e8112063a2202ac0551cd20df4735405586f2302a01ac6330ecd00a61e5858e8007147c4564001806a000c00083430b81000609a8055000200e420e84c50982054c231877d0e8e0c9c289802900060d0c121857a806b000c01a807d068618f203ec00100aa10740a9810a806b0d1c001c003006a2b5c1a484fe806b000c0008055083a00e426284c102a6042c2318b250efa1d1c1938513006a2e4202ac00316d20d0c31f400180022c3c000808b0c7d000603e80ef00fa000c014800100aa2c4405280f101d6215c1ea80ed080a040c898913f08ea11044fa40ed87a20dd42c540a580aa01f4000843f163a03b42468425014903b621f8130814b0db4076407d80fa000c588834300a901f6052807d229e1d0c3b78029098613140a3850907c203f47b04147814a000c8a787430ede179c26184c507c203f47b08028826b04d40018147068e13fa0a3c349026b)) (q (ReplayFast.packedGroup 6 0x230401881b1022a084c0f785610f8a3e341a1830b093204bc2138445032e0ed446141ef83b200c40218047001e10f20ecc0dd008e00fc021800d043614cc0f78f77036200fc02380dd008608349018047008610fc4a2803f008e03740d8843f00860834006821b0a6607bc1258227043a039c11e92010796262a0d8c54501bb011c01f8043001a06c48288adb16760764128824b05f6087406e92c5078e335206ecb3b20a20af40fe83b701ba03ec46f41fd91c227a20ecc1b103b22cec45a41d9a58a10fa0d8c031008e010c12882fb0496003c0d882e924e6213416841b1825e0b4430485f7080a00347bd8043008e092c11580270026003c8b187f90b2e02ec8778c9282ab0e9c0d48fa720ea490c09d91df15fe19ec1598866822f117c4ad40ff82aa3d4a02ac0ff00aa164455440ffa35639a40d880ff031232aa07fcc1f00aa34ac02289fb1cae03fc7268101048620242898e8081ff01144fd8e5700aa34ac08b8e83047e397c050851f02a6169411a824319723a040f8820b052a144c265879d033e20240b8894b01fe00020d8c0551a56307c0a985911cd2045c7418da3105a37dc0d888651cad06c628f8609117d045e02a8d2b0362368c28c8e6903b207f40ff8c1f03a2054c08b41ff909207f208bc67f254e393408b8e7c83fb39a402a8d2b036222ec6d141d99cd206c46d180551a56107c89080551a56395c0d88da3083e39a44328849183d06c68d58e690a2e0154695841f183e054c8e5867f0e861d2c726870f0d8206c46fb8783126a395c4fd804519460154695815302464a9c0bb80a31cfa397c7df888b04820b4c71982251d0106c660f91cb0e961cdc02a8d2b02a619fc726820b1f86003441388191cae0a4c2fc82c480ab015474181fd183e076473491cb0e961b043f98e570f0607346fb4055836243e402a41fda35607620d8c1b103b3076473e8aa9081239a20ecc1d9117a01520ecc031117a39fc6d18e69082a1b440f880410cdd05262758bce828707fc1018c1a8283468482b914e822317542dc81668037006c3e5870880bf0e9c67088c50fed012603a8188804b06e40c9818d1e96017c0128143009205041c98ab704a6052412e80cd02222b020a4c1410326063455b8f4b032e07f402f81411ef60e4c40c8236828309ac0a081db03b105060a08149009209ac0a180251e9620d4674846b12b509ae0a1805f1e9614cc2a281ed055a435c299805f03da0524024867508a21dea024c26b050e0124290832e809306340cb805f0a6607b40a090411e960c540fe867d00910a1e299805f04d607b415391d684d715140ec8143004a3d2c0cb905122ee150c65481de83b33d2c0c681930a66219c0a4824482873d2c02f8197031a064c0dc81d90292050c7bd881907262adc12e81fd041907660ec86051e9609168289176809313b4012805f1e96065c0c68533009203cc3de820d03d507667a584be82670f3c0ec410787ae2282012cf4b048a0eb40cb818d004a011c02180f3087e0eb412580571e5e4a54880848506622ab410084e4804b06e4083805f004a3d2c122853303da0a9c8208197031a08a4099851d0a4209ac1254133a0821ef42bf867d037214cc0f68607113604ca136c093087e0a1a122c245020e017c135c1b900864604012425d8f3e14da122c18d0422065c079820b046f3d2c106c1f1087e139a0fec315061a19f445240d18a3e09742e280d104c905fe0bf834309b907e672e8e5b06da398a0bfc1f9046e49540bf40db9bae036c6c8419d833a067c46741f9a446495421292bf209505fe21292230896412a04bc9b5023e259a03ac031087e1a145be8081080607cc45c92c5074e06a418a89b3048a05fc33d86791eea478c04b84890686112403a8cda83e710fc8d4843f010207cc45c84bd084e12e488e884f0a3a223c66c8c83239d07ce45c843f01020f4401891a9074e06a418a884f0482091433c8f75012e2a2c53e417f848a473a0b9c5f908b1058e4c8899702c6263a072c92b119a25243d5893c819f258c2b589668113069c072405b9ea61bfc003881a806734f402d8d49006631cc1b78d410d0a223a019c05b1a92022467d89e117ba348c019805b1a9207cc3688405075221ea044c17300b707e443f8bdd02fe350c1c38c7300b6348c40e8cfb01121d0c38183431a7e32e41058d111456033a0f9c1f318e6351c1c28d3c83f305fc1a48d4283e7351c69e81f31a7a351c0bf8d430806446c44841f3870635220bfc17f1a7906c6121818882ff05fc67d837b18e6348c1bc8d4913c22f7401986d106c60ddc6a08d470aaa43f41ed417f86f631cc1bc817384863522084c1e322c5036e2a781d6819f08d468e40898a26016c193406f8a2a01ba02dc4051a7a0e1c1b6838306f231cc6a08d471a8610041ed40338402081467d400382121f8401981f10082150429e805b00061a1c2be87c90b0a10fc044860907e61694477812f01b607cc0d881fd19724aca044c00302121f842a080330f9210fc7bf858500b6482c0f8804101120b343ac80cf041a2dca067c535010502260f880030a8224e2041c0410695000e29e81090fc21a8c04480030105022602d8109006607c402080cf087e3e3465c8b728107016c29e854102121f8401986a303e2020c1668603109a303c21f828f0c4a444400792dd13f6) (ReplayFast.packedGroup 6 0x197400f8e8f0cc619a427a85330c52053c8d4869f1fbe0c8405887bb12a6407c013860f080a19dc02a871b019624c4100806d13d627a44f3866b08d9053e85e910481bb147417e40cb98b64a8c4354089829e1dec0a78a6511f2053c4ad80dd0d46299c11881770532264c00180690112285c20989b901961b2c3b1839b06524a3c1fc4089816e09bc2bc83cb00d202220bbc1f5046223e4097895b030e278c0208a67000601a40d28c1b02ee28a20fac23111f2053c4ad80dd14ce08dc50b872b14d607d417c8a4c846f0a641e5869914d6425c7c589e2846323e40a7895b01ba0bec17b8a67079608c44db8301138e184c0a6423194ce256c17b81f504620c04544423194ce1a6417b849283eb0f2c34c85f7094a425c3c6878f0f321ce437187b103ea29340af8613002a1cf418b82df1f323fcc4318a3f023a046c87581470f5e02d436b41f5859a48d20a7c14f20a20b3c097929914ce08c448a88e3000607d2118c2cf025e256c0d289e283eb08b42b58d2e834b000c0348a10825b333c36641279df642647094111957e049c0b340f78c52044206ec31d034a2c22065c3c31f9502ee07b82e51cd501fe78f84ce80bb01741d5834080b714540a9805b204901ee11b812c803f007c1a484dc803f278403f807b06920104040803d043202c4049823100aa2cec25c84bd0176147c212853f003d02ee79484bd080a085c04989310122021410881f103861bdc38780dd068e1b4405d407f80821514040843f069201ec02080550432084410b80811f1a44e48b1929524be47dc3fb407b8692020452c83470f6601642b7807b048210fc171807f078e07d48d584a680ff02041a48a59068e10fc03d87b30fc201fc2a28543042e14fc65582470426032a123c01d14b21ecc516836519563fa492f821304960d54494407b8692020452c83470fc2010403d9137075d090621f9294847b13f441a8f95064a0da211bc69b065508be3b5869f1ef908b6018843e844f29ec52989b11202414c541416ba51623fa03ac0ad0102089c03a903d010202b41138075097211e411c850309e605ac11f80af045a08bc0d491151156086c57e8887006a10c2117c67b23bd08b628184f3010208b411785d303cd08be49982d0845b07c44554075895a01d2113c4f3010212f489e822703ce3fea113c3d5010220ea03ac1ab06b500c60188075010242141d3420d845a00342b641ff8526176a0a7c1ff035a431402091c91fbe0bec17b86a5253242947a6848d076e0f54453814f083e107404b856b072e1f2c3b0838f015226340368271183907fe8e48fdf05f606b435292991e9a0f54453820d029f256c0a789a9149a07fc535420d81ce025c22e892d12ae067e0cf81ff815204520fecaf5142d07ce0f981fd092907ce0f989e903fb123485241f3891a13442518b971332186c0f9855713f907ce495843f0c3611544ca83e902b6121c2418687123a14e20f7c8ab09910506204814082d72c8c188401f803e05aa0f5c5eb07ed038601685ae814b02947ea403b807603820edc6170a19076620283fa83af1a7c3f741b7836e0ff20d8c8730d1505ae00b816a8313147c49b418383520aaa0b9d2c511ad043e0878fb082c715044464157808620520a6c4a12121046689580130da504562b5849a81cb0104040929104320d2413640dd9c8a389a05dc74f1c823bcc11181d704a601645b740579b4e1b447354013808600fc05d80dd002632aa023c55b0abe2132009c043008e02ec06e824b0092003c00680e50ac23fa48ed801306161a2c30082fb1ba1004e02180bb025e03742158405008e00fc009811500ae05cc07341158a821a8c42340e5808602ec06e803f035d03760f98188817700fc021800f14be0a7c850840322cd01261238946807f012405d82cd009202ec1658049022a10fc0218047128e02ec09784050616251406e824b044e087417b803f001e055c3408687054a124413380b3032a0464246842722c6122c4a088eb1926058c46f80e501be1b440a681828233012405d8043022a10fc852811906e5055e0248047008604544a38309087e037412582270176004400781570d060b9c0d8819b05d605bc24087c48363065c15b419b84ce0a8c0cc41578092045421f8043008e251c05d830b01ba092c115800f09221a2c5b58049022a10fc023804301ba097c4a3812f080a092c113821d05ee00fc008800f02ae429425691db091a187c4a088eb1926058c09b88df01ae037c368818381b227c4578810a82af012408a80bb02330d0c41e40dd809202ec1658043008e0124007803113a9012602180490176011c02182510496046406e837320a243e41178a0122ed046602180470176004427e85f1152e14cc15840dd876e010c023824b043a094406e80bb007e0044007800d045e046421e822716763ddc828819b19a90466125850304562a5c0f592d11155037605d8047007e010c007821b03b615140248251049610f42b087c51072246a05dc1b120a206c409783b3080a00447ef82fb0512137494c811501ba07c4023803f0086009c08c843f214a0f3c125892f091a109c2568f47043a324c47580bb038a1b4437b86ff08761c9c35f84cd02ae0b040c18a53230e15ac4e941b18086076402380dd118200c408a820f03623f0446141b183b2010c02380dd07ea)))) (q (q (q (ReplayFast.packedGroup 6 0x7c40298dc700aa08b40248f2901c21bfc35f820f1c26013c0158d5f1eae036466880130a8a1bdc3b7816d09ba497c7b09189025e10d41f68e99080a43cc78240599d7a08b40248f291e16014c6e3803702da01541a3853b189e384c37a802d01c2013c37e87a100b23d5c4f584dd04de239c26c845b08be13a42de4059806e14ec70980531b8e0d1c627822d00923ca44194053806e01541a38c4f00a63af410a87f305ba357c709815303f624ea029c037068e313c0b68055040a014c0ac88b280a7082c7098037068e313c0b6805500a608fc1198cd11c820364507405385720a64187830d013a1fda01bc083069600dc10c8ebc806f0ae41a580dd1de6015402c8e130a56014c01b830f061a027402f4037842e371c0ab80591c260ae48288b3b03e205b402a82fb006e357c00991890256151484787f6806f00dc11384d904de095414640dd830e037410a81270082313a093cef300a2061c06e822d063605b402a8fc319721fcc024800d004e33446af8f0b01b2237c3ef81fb1c26083440c8e9902fa040439686b1010e337c72040dd830e05b402a8ebd024e32e46688193189e081406c8ebd209203744664193824e3f1c0c34127830e1ecc1298ef300aa07c410582171c261f6c627916b0e0e1c4c3928193046a3e7c093419380aa334406c82728317094c11480931c821efc77d41879b8e08b47848515010607c41298ef303861bdc381916b1c2608441a5417d85260a8413f8e9882af14540ab416d82da371c06980550102313c0be81871d7905f6040816f02f9061e01881830a2a3c220bfc13b1f4a2bf20bec05502da371c0208c4f040207cc783817f0a2a1464784817d1e1505fe0bf8ebd00aa05b46e38041189e034c0c1c2010ca105fe02a816d1b8e01046278201005a034c1168f090a2a0124785868d1eae001c0258e13104e3dec74c8293229505de040816f8092079a0b6c08101f6059611f89ff074d055e1168f0882a309bc511414b94a62a1453a414182223f8c647413584ee3c2c20f8d5e82233384023c6a31fae08b42a082cf008e01aa07cc7d508620222035c06b0491011e08880f9026a08b416783dd008e1fe47ef823c826b10cc1c08088826700ec7ae40f981f21fcc67041118092338207cc6a31fae08b484a8250819704bc08840c5872a14d204ec67b245902564b0811f135d02466ad8f6f1a2501de69683831a4d017628f8609117e22ac2f985470a5e48c402e83dd2076253c0c4832119062214217404980ee147c30488bf00921a7c06292550b8e01741ee90bd1fb60f5c0c5818d031e1f243aa8091200a025410a809903de0b4204ac51f00ba031402485c70d3e182445f83dd00ee495485e83d70f923f6c0c7875502a2024680c809d1ba20bb442d4077803e0124304822d0a3e01dc0ab883a80ef147c30488bf003e031402492550b8e01741ee822d217a3f6c0c78853107614fc30581412032156c21587550ce6032c52c927102a6495a024c135068601744038609057e21bc28f88bf0266027410a904b0b42007c88a80f9018a0f740248091190602547e08cb707ae2a2c0d4807704b904d602e88070c120afc28f88bf0266027400f904b222a0314116834b1f1a024404a8fa7247e44147e0834081230244889816502da3d8492e41338c120afc02e886f042a054207cc05d1fbd031630485d50c12147c2eb869f00ba182411685a30b42167c7f081330cda0182052c3d522ed02560c681c11609017610f86090a3e0c24180830b09b60afc2e985d5222a2b8c2d0859f00ba0204062905f01f2060c2a380f307a2473492e820f047202bc0ed8a8b18f90176304851f06020afc2a382cb041e08641858ae30ae6174c2cf85a3222a136c17d830905ee08b42d98095032a065c223805d0696142c1d18cd903b60f5c12f90a50142123407382c1091e09a40ce868f066e04d452740958c12147c18082bf0a8e0b2c107821903e20c2c57185d5080a174c2cf85a3222a136c17d8309014a08b40bb925d02fe061c04a824b226e44140a58199011e05bc2569176830f042413082391336324c4a186710da210ea0bfc9f7088e28e40bf819302120aba0bbc0131089055e1808b3b042a09220a8c22d0491053e2388711003a0d6a0a0c7e10a3e08b429f876b144904ce9668fde81e33ccc63240dd989e05446af40cd8af2164a012c22d187a03341a18c31155a30cc1c1836d178e30ec61a8093239a3fa442580dd1872009421b80f102661a2c3268abb0ad62af44bf845f157103c611680cd068630cc5568bc7187a30c41c18c3b06da30d406e8c39004a47340498fe91096147c2cf85f501e20aa4613814117e6011441240f1845a03345568bc7187a30c41b68c35239a0e0c61d80931fd2212c2cf80250bea0a4c29783431866037461c8437180a1b9c0f8886e804b08b40668c31155a2f1c61e838318760db461a80dd187210248e680931fd2212c1a18c330a3e282433d852f125211140c9818d032e0094602880f184e029414840dd884a1002066cc37187a0de4618406d8602150c03692d90a3a14841288663049213cc06e911304b6094c74786690cba14cc0dc8f4b029e07b40ab80cd226e03c426b83d70eaa272419084b481e319740eb819a819b1474290825101e21e7c42b8b770faa03320abc157212901b6290851d04a2) (ReplayFast.packedGroup 6 0x2c0168037037e00c436892a301e210144f98471029e09240d584b6806f0204018800b18ce001407892b525262f9a016c0810032002c630802d000a002c633840f21fd00b60df800b010200b4024866e805b020400c800b18c220ac0024019801600b40258019006e0014040803101a60d2c0298931102e146c7ab8c5c80a7002c040804b00a622ac74e8f8080a7002c040834b0a62006401b924316aa3e4201bca4700550066025802d0056002c02a8005005e02b40188019006e01247948277064e1d2c38080e11bca24c4127804d94d246f201bc019005a002c0028081006219bc0268f29006d01362d18172806f052401b4019809600b400580810276490c002803101a63e9c7c081a9101a030c06381d100320124794804d11563a7449885870da101365aa88a0803300b400580810352012c09d8fa7101a07448d48019006204a42b589ee809700b400580810276015401580ad0062151429f854302de3e9c7c081a9074e496c8d491df02aa084c061817f05f608e433c8fbf050a158c03a87ea806f002c06980731ece1b046818de70e96220a016c1650055006601580af0102002c01689eb00323f0c3374019803200b44f5800b000a00ac0188055040200dc68189311bca29a4024824f1f12379c87e8469110637843a1876f0c4d00de05789fa803300b44f5800b000a00bc01580af0062006402a820113f6002c00289311bca29a40248513049e3e2494984691eca378428085071b5e04141f28326803300b44f5802b0102002c02a866f003208fc2908111204500b601580af005a05dc29f8081001646240aa402d82ee002c02a81f10102034c0a480730d761c9413c402b8102002c07d4021805e0c9a009c4b5064212f2005c1a9001617dc9628f9b219e0444024801301d632e4641802100060bec6be8113025900868d4800b219e27ac96280490026320c1a183d10c060f540f9801d097a12e484e8a030ad602fa00ec4330702278a009c01300164b143518603035202040798975219e00c400180c1133624ea009c00b258a06a404080f30d46180c4ba8031035d002e0d48081002622ac1a1800b23c603cc7bb8e9d00420b448ef867b08920072010c1a90102002c0098f77115603cc74e834320f6007601883d505c206ba005c01d0026002c015805d004240ea015c01306860074005907b01d621e441a81a916ee3d8403c89f5028a1e7a005ccb905a20af40054013810205bc2a1834323be19ec00984430149004e00e91df0cfa19e4040924b00420e9c018802b07e20fbc305801308ea11c42b1888b0472477c33d8081249606a48f180f31eee0acc3d481c915f9004e0d4808124ba320c07980130e6500ae040924b004206a4015925d1906043407980130f5100ae01083d5097100761ea878a802f37cc04d835b145e0e840cc8017003a06c200ccca5040a0d72006c08713da470a002c037045a01540028347189e014c1298531001a28644378dc71e163ca40168201038a039c37b85f90e063af400c8e13009e45f40ea4019806e0014298800d10de3c2c02a8347189e28646e3820101ce17e475e822d1e5200b40e286f70e4e1c3c02980630bb63edc149817d1d32357c8a5801301fa1ef4493818b236d00360028053006e14c42a0800d181e28842c28190801b17dc01b805302da1f8400688110032004c02581cd0055012e0f187db03d61fe2015c5f71b8e001401b802b1d7a0b342ed402b80aa00dc0028347189e08041168f090a2a00b40e286fd0e6a1bfc35f81590e46384c0ff82c6803310d401b822d1e1201540028347189e357c0a980191b8e080428a91c710661bfc37e8e130efe1cd42ed8465052604d416380491d79006602a8037000a0d1c6278d5f02a608b40b68019009227ec09a800f008a23a47c68add07d229a41b0401980aa00dc0028347189e357c0a9816d1d7a32e41028fff19a1003601b822d1e1201541a38c4f00960cf40318e1303f600346af802b0d721be403780591b8d00360258037045a3c241a38c4f001a3c2c02480f51d7a04846e3400d80aa00dc1a38c4f00c6384c0fd8053001a00643ee867d0fb631f42a0804b045a3c240b687e10b66144442389fb1b8e49dc06c8cd104720442003c0130c650016003803700a60d1c6278055000a3af411680491e5208546e380e10dfe1afc10787db03c6384c0b687e10c1620a40f58153007e357a003c053000a3af41078e13045a012479482151b8e07c402a8037068e313c0278fc10a6205b41a084f7001a49dc06c8cd104722572002c03700a60d1c62781f104a605b43f0805516e20ae4041820b1b8e055c01680e10dee1bf43938735000a2884115822d0306182c78480d901be035c2cb815910263344003804d04723b7c16182c904ea17842fc85fb0b123c2c2d28e9905020b6416b81ba800b00dc0298347189e015415c80830416371c0ab80e10dfe1b6c37b870f005a07c48178543030603644098cd1000a001c0c5809d03d600fc6af913301fe3c142d18134813b00dc0298347189e01541058dc702ae038437b870f04a614c40b687e103be143412d854904463902041c03700a60d1c298816d0fc2086c7e081e30fb646c40e4850d03d6016611680530fb6078c01b853109ee08d45b5405380a600dc0b68055068e313c0ac925680a73af402c8219189e)) (q (ReplayFast.packedGroup 6 0xfc8959181000d006e550806f0291001e299801b1ef6001c2f4872e803709841328f830d0e00d200cc307016e03ba005d0a509ba12b41e7807900ea0bdc00d8062800b001400581f101fe08fc11680490432083c4978019009233e46ce8dab17e236146828882803335f43688020800b0c04005853f0a8608e411f80ff0032003c01e830b05f6009c184802b000a083c024822d059e07c40258343007600740788449032e0984109811102761a2c06b81d902a60a5a025c4dd07760414026804a800b083c16781f10a86013c26e81050009013e1168049086a24bc1a1803b01e2016c2248133032e1bdc13086a9022202440a98c148077039c08481110076117c0aa403b814208ec8528fb508e212b43ea803a80570b3c027917709ba0b2c167822d0092030c8bb80e7125e083c0f880a10a8614fc1e783430056123c02d844f00a600ec12982130965016e6e18d951b1248346e24053826609d437b856b09763c0201dc03b0225013e16780d3009e041c510810c809f083c02482cb045a0b3c0f885430a7e3d341e78343005624bc00e844f0da20c9c14b8d8b104100ee4ad8a67149a29ac4d481a3022900ae3c388e51f3d0076491802b21fd006617d80b10016006418482cb1192023a00cc0b1003a012415c80e501fe00ec00581f1047e0bdc050822d125e071437d87250612023c09b804f0032016c0a2805280b701cc137899e80a7014c05681150149014e1378a13022a288a027c92f007607c4050827904ea0c1c05b89b1009e0514029404f891a013a029c10b02be294a027c4330702299a00ec0b100160234184830b047e08b404991d9091a0b3c04281f101fe08e4024820f0a86338c026826101e208ec1db8343042600742398dcd024e013c2b58150809f287c52e8a53217629d200ecd9701b6377a00cc20f03c5002e18080c305f603fc00e804f0032015c41a8049091a0284168907b0c8e002c029805b14ce324455d405b84e215ac348808300e638ac0564053818603fc00e804905f608e402780410696015c41a82d120f6191c0718a2100de014c6488add1562115c55240578006002a029c041009e0d2c02480ff018620d48f38052809f03fc00c801d00920d0c298823901e613dc026c30109ba338a010cc1d1bea04fc419401d803a00841168049162a03fc11f808b038a1bfc3a48019008201346be914f183a01241168b150116071437f87491afa453c02d8e6c809b01241168d2f1a4e0db43688d29009a3a1a010c01d008203fc11f80d317e233e40248dab1b3a00846c28827106e3662010cd9d17e2013c0248dab1042220a00ec23f003a00840248daa804308fc020801d01a6006411c8d9301fe33e402b822d1b523674010929d009b29a487e40219b3a0c642d98bf1009a36141168da90a2215340d98da50b32008438b86f303a61efc6d081090862285a010cd9d17e21d240104057845a36a42a6848d0572073c82088271ef6081c1298d9905261c3413f873f0e5a1ca43ba87130f7e088c1108da1150a021480f862708e2369200ec0d3047e03fc02080490039013608788f10846019200ecd7d155635f400e822d162a04cc37f86db011643fc0a988f1024a209c0808e48803b43fc6934019808203fc11f80d3003a01341168057003236a41c18d9c803308b403088f10092209c00c4061817643fa02bc0bb1cd643fc6d3404d803a03fc11f80bb03e6015a00ec049009a010407f823f0472034c2198381003a16b48208f7b144242940018061077e41ec1a18b74809b429418083ba80330a0c00c8e8d1cda34bc95a8da88033013400c8076809b39bc1c18e8a8033006473588371c9d00660f983830fa639247bd82930031002e005804c82c7002c4ae40f9801603e20abc00b115d0226005808882ab002c0b5405d80ba08ba0a7c00b158d041e0058106828b002c0ce4143801609b209dc05d051504d602e8350825b0174305412b80ba0622094c05d02c5049e005889e82430174646411380162682088c00b24ad0436005925e81c7002c0714105801619da07fc00b212903f602e8cfe81f7002c47440f580160ef2079c00b0c6903c602e847a81d701742f740e18016229a06fc00b0645037602e833a81b301741f940d780ba188a069c00b2209031e02e87c88187002c89b40c180ba1f0205fc05d0ed502c600580b0817b002c46840af801623e2056c00b11e902960058904813b002c47d4087801623fa041c00b119d020602e850c80f3002c47b407580162402039c00b11b101be00583d680c7002c47e405d80161f8200cc59b084209fa005c00b010206a48398f630772006202cc9eb078a27a2026c9eb13de237c4c6819f13bd00c6026800b00622fd4620805900ba30bc0a1915d017a10fc747907e80bb01640268c4100622fd4005804918924ad484a80bc806301340058031212a0162018c05d00c601341a18c43045a311c10a80bd0416301c6208d35083a144c19387430d5200c2031c54500bb32e402ccc41179208b41c38c4680a7401c0058c9107ad01366208c45045a0de4623404b9bc63c9c95a8d72806f0d340db40319ede10d4122402d8aea3e3a015c27718aa107c5f04019801602040158019005a05945fd402d8056002c00c80ad010200c40df802d006e07c4002866f2546013407840378016001401580190102) (ReplayFast.packedGroup 6 0x2dc2bc830702aa25840d18037007a073c22b80cd14da1e943d187ad23ee1cc47d98a4304ae17849088147043a071c076827b02ba0bd4528403d94f6039c0438a1d0af205544b082590e3a1cc414e8a430232177a019c033004a054c4b04037806e039c0018104806f0f2401b809d08ae020a01bc037020900e600e80a4803f0c040254017819e0022002d2990006101400280e1008e0292002d299000600148288fdf080a0bec17b80e7057209c406582cb002e16e44b389b514ae292409e811f01a9005e94c80050d2a0bdc15c840502ce005c2f085fd0f6e1ee43d88039003e025a01cc957023e269200fc6130262162431b4017a42e2552002c405003d000e0d686a5062a000c0028fde80070b3c85284dd2416000c11681ad0d4a00e401e8017035d00f6256812e80730b3c85284dd24160b340d686a5253200e400b847108ee026c25680f911a6125c596850a80730b3c001822d035d004e009824c806f08ec07a40358c1a17142e680d110a5007e8e48047150500762b58008803300d4258801d069a193432b84790032190c329801f21ee01f42d28037130a0e549334037812603141a540359e5a195c329824d012600d200cc019005e195c32982490ac204aa00cc019006e195c329824c806f00bc32686571e5a12c401b4035809a0932017c39f145e12bc037401186020042013c06700ad004e000824880233f7c116804b002212c485c815b22ed004659d801109e6173c01a822d0cba000417e88b7257500460098043007a00447ef822d009620ec037805d0d3e0b440a7804914ee2902009c22d02c6000665c804f047e00bc009824300020f3406485c70c3204b2000c243047e0114009802f004e072c02c80b1011a000401c8055077201743854039808a02c4025806f00ba2b5419a81bc8003028407f8243047e011411a8013005e009c02c80c301620214069816903f200240008d2906da349a000c04b080a05d40bd810501ce00047188e770a9a12c402f869709a61e343c787810ebe052c1c5856900720c9c3a1870f044608943ff8a8500c5017e5288b3b05960b541448e4a8003012c073836702e205d402f808712c2287459d82cb1592000202fc17b08be258c4a586df0105017693780c6804f00bc061805d01e608fc022823500b2004c121805f004d01760178013046a01142ca80c12315009e02581cb004e13e493781dc804f009c02e85c7007d017e11a804509e2030c27e84f90a7e03ca02ec0bf0ac60202027ccb9046a0114061820b18f900be4ff823f061e19ec186818d009e08d465c802f0532009c7ef80450162023402c820b02ae0ad402f8142809f090c022823f00c2013c1218009046a011411f80a100b201ec02e848d00de12e40288a2122da27442b580a50dbe288a028ca7f0ad629ea027c04500b20192009c051008a0164032805d0486004c2938235008a01ec25e84b51082190c03780c301a6048402791310b46031c0754065848619ca030c05903f1017611f8fde80270174121823f00a2004c030861114d50186121823f00263f7c25e405d81fe35f4028c23f046a32e402889ff0281004e331865d0cd23f7c009405194ce00bc50b826f015d00be0f4820910050026004801f1845002673680091b52146c0288d2f23821d2c3808da90a3600bc0e292b504063a340248e5880a30144746805d01be19cc4ec807a80bb014474690f9053d014673680091b52472c20d87430e961aa43b7870103ee396407f8cab035e0a7c02e8e850b320d0c7398c6300a210dc107832d07be29a41ac405d93e6092a004ce6d00ba03fc65581af053e01840328e8d23961d1c3be800901d23a12004c0090686396473981590bf24002032c02f209e07c45dc8e8500120d0c85a8e591ce637ec0ac807e80c3106c2048e8d17723a1202ec05d00c232aa02ec06b1a5e019402e406b9a5e054c736841d017a01ac02ec05d068639ca035cd2f02a639b401785171d1a0d0c739806b194e0a7c18f84251d0901967368d2f02a6145c7468065005e0d0c739806b194e06bc14f831f1d0a168c4f9842521620932035c3431ce6002472c8e6d0a2e3a342718d2f083a011440f8e8500b201ec212895a80cb02ac030c0190ce5017602881531cda00bc20e83270e961b0403881f1112e32e47368ca70152048a01bc869006e012c2f2405b92ce029403489ee80af007c012cc31004a08b461e402580ae009406f82628033024c00c4025804a30c41c38bc7008a0db461a8059812602c2012c03317e630c401292b5187d015e2b28cbc809f15f42b1404d8492006602280b0801b12947ec878f0f621b8c3c687390f320f2c34983030c760b7c0af81850c261cf405186390b3604e400c8103016a0032025c01d045a0c9200ec01d00961514001804d017500762e185cb003a170c2e4804f0ca6195c2e5855b03c201aa029c0030f6a27aa027c643109501362e5812e8097172c0444047880a03da01fc22d00b900ee1168944804b012401240358a3e01b2015c22d144900a611688dc801308b40044027842603ca010c3c50299007609a90f6803709c4014400787860d3a001c0f30006011c395830100ad000e00387db0d46000c8288315031a063c133852d140e147c06c80dd0899001e59d872b00064144003821d00b23352003d05100060104510893b0036))) (q (q (ReplayFast.packedGroup 5 0x292400f830116763f6c168818f005a00a410788b6805b173c2e381de802b009c4aa801512aa47a40004015804e268c00080191fb2009c016885910aa1e3c37181a70e560a6451d82f7002a046c006402d8f261b3c00081a7003200dc4ee827112aa01a43708fcb016628f43958585147609942b389a2804f009c016802f003e0b4459d402f803227bc13889b50002016c378402d804e0064116802d005e2632016c0270e56000400c8253004a00dc116802d13be00be138801c805b3f643c787b10dc61e3439c81a70d32184c0c2863b002a1cf416f82f91f323fcc0538101238609f438b87150db61e84092845f0b79009e00080191fb21e3c3d886e30f221cc43c681a7005e009c0168720801b3f643c786e3034e003408e8014805b00042f0845f100a006401b85f70e56372c1298001095200b44bb820f167500b639c8699030a184c16f863b02620be439e85b71fe6166c0164027800200647ec878d004a009c07380310111009e1828027000100c63ed86a3006100be01281cf0fb600bc351808900630b3c094402f839e0c1400080191fb21e3407380278bc2117c7e0872b004a000400c8699045a255c4ad89590aee04c407689670c2a0c0445b926b12bd0096000802508b624b2012c001004a000424f802708720062013c001093e101400c822d025e00bc25e802703fa288c2b58d7e805f31c400f80e6804f009c202812f0002068400c8037093e4b4c3c7875f0dc612f4054802f12ce1cac0c0815f14ad00be11680a90ad60e3c20e8d7e804f0004012c45b01050066082800100320c040128a828033000400c80750532007c4f5896300d201040188027016e287c39589d0804f000400f8a8312c60a6403a81a700a61b3c3c990971361009603a82fb14a6414c4d84019a3e2039a007c45f0003000415c800f167629fa007c9af14f6021c372819f143a1cac52840018002009400780510a86012429f803e801f26bc01280010596290c16780e712c229ec01b8087045a00240aa872b14a2057c0cf8a7f0602003c52d820f1f81003e09e83050bc21a540d1822d072215dc05c806f037605e416c8eea800329ec04389e904e208b4004802f13d229ec0138001010e09c4012822d00a206bc14f8019135e02a464f88ab13f6412413b800f09562992017c033004e000453d808713d209c4012822d00a206bc14f804b0c9200bc426403394f6021c4f48271006e0152013ca7b010e27a4138896100d2009c116800900a22abc01d809501fe2f6a013c56f004b009c0198a7b004a021c3958b3b135e29440cf8a7e804b009c012808712c201a44f4854514f6039c34a8087143a) (ReplayFast.packedGroup 4 0x3f7c17d8a5720a200145358a830016000c07382cb1492178485283cf091a12b4530802314f100160009299000a000c20285d5013d00160008003253210142ea812f0009002e26e80008013000400180e70012000494c80a50016044a004cfdf0003000400f800e8003002400c822d007200240008011003e0032008c0090002004439582fb01e60a64006c00d01cd004600480a50032000403981a1015a184c17c8020801f039c0048001001b117c0414009801a0004004830112ce003c22f8720801f0034017400980120064000822d0026087412b80110e3d002600680090002288c00f80e708be252a006c019045a002400680f300390036004800100321a6401b800f01ce0a6417b82fb002a20fc421894b133e284c252815f001a046c0da40158002006434c8037002a09bc2bc87c6802b006400080118f2a00447ec400f8c520024116800f0222005a004c009002312341dd83b10c3600aa004c0150012004435185e91f360b340c780348023009c00080e71af6039c008800100323f643c987a708be033c00d40098022009c012822d01f625440044011804a0004008801f022e039a008c02700220054116872b06021a7c01d80131fb608ac0c6818f005a199c0148f2d02ae3e32016c0fd01320792013ca55002b00940138a3f002a)) (q (ReplayFast.packedGroup 2 0xc00486e5033e001c50a872b1495001e004800d0006067c0038001214a12b47ef82f720ca0bec527400d800e000485284ad00160f3c00189a7073226b2003c0050002000c0048fdf13520bec0cf8a4c8007000494c800d13de00145358a830016000c0738009214a0f3c2568a61000e29e2006c0012532) (ReplayFast.packedGroup 1 0xe00040058003079e2972001c007000a299c0018001001242944d8848d095a29d423781610f121ba496590de800f0034000800b079e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26632 : (runProg 6 (evenMask 217) (s26632,get4 s26632 0) p26632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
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
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h44 h76 h78 h86 h88 h90 h96 h98 h100 h102 h108 h116 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s26632 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4064 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z982,Z5301,Z982,Z982⟩,⟨Z2134,Z6763,Z2134,Z2134⟩,⟨Z3101,(R Z7322 u98 98),Z3101,Z3101⟩⟩,⟨⟨(R u100 Z186 100),Z4468,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1260 u26 26),(R (R (R Z5584 u26 26) u90 90) u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2341,Z6900,Z2341,Z2341⟩,⟨(R u127 Z3253 127),(R Z7550 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4823 u26 26) u90 90) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z6079,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u113 Z2533 113),Z7045,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3496,(R Z7746 u98 98),Z3496,Z3496⟩⟩,⟨⟨Z693,(R Z5047 u76 76),Z693,Z693⟩,⟨(R u38 Z1940 38),(R Z6564 u98 98),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2849 127),Z7169,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4134 u26 26) u78 78) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1045 u22 22),(R (R Z5429 u26 26) u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2155,(R Z6802 u88 88),Z2155,Z2155⟩,⟨(R u127 Z3163 127),Z7375,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z247,Z4660,Z247,Z247⟩,⟨Z1369,(R Z5840 u120 120),Z1369,Z1369⟩,⟨(R u38 Z2362 38),(R Z6951 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3296 127),(R Z7596 u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z481,(R Z4898 u120 120),Z481,Z481⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6195 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z7081,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3545,Z7817,Z3545,Z3545⟩⟩,⟨⟨(R u15 Z762 15),(R Z5100 u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2007,Z6623,Z2007,Z2007⟩,⟨(R u113 Z2943 113),(R Z7207 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4314 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1120 86),(R (R Z5515 u26 26) u90 90),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2230,(R Z6829 u98 98),Z2230,Z2230⟩,⟨Z3208,(R Z7446 u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z328 79),(R Z4712 u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1414,Z5864,Z1414,Z1414⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6981,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3359,(R Z7648 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z550 79),(R Z4931 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1817,Z6327,Z1817,Z1817⟩,⟨(R u116 (R u100 Z2687 100) 116),Z7110,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,Z3620⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z5169 u78 78) u120 120),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2039,Z6715,Z2039,Z2039⟩,⟨(R Z2991 u26 26),Z7237,(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4394 u26 26) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5565 u26 26) u90 90),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6863,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3227,(R Z7518 u88 88),Z3227,Z3227⟩⟩,⟨⟨Z372,Z4776,Z372,Z372⟩,⟨Z1471,Z6015,Z1471,Z1471⟩,⟨(R u49 Z2510 49),Z7009,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3451,(R Z7691 u98 98),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4975 u26 26) u76 76) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1923,(R Z6495 u98 98),Z1923,Z1923⟩,⟨(R u113 Z2745 113),(R Z7131 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3677⟩,⟨⟨Z951,(R (R Z5227 u26 26) u90 90),Z951,Z951⟩,⟨Z2105,(R Z6738 u98 98),Z2105,Z2105⟩,⟨(R u63 Z3025 63),Z7272,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z3994 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4072 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z998,Z5308,Z998,Z998⟩,⟨(R u44 Z2138 44),(R Z6769 u98 98),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u116 Z3112 116),Z7336,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u1 Z201 1),Z4500,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1282 u90 90),Z5692,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2345,Z6908,Z2345,Z2345⟩,⟨(R u127 Z3260 127),(R Z7562 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4877,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1644 96),Z6096,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2537 113),Z7051,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3505,(R Z7752 u98 98),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z741 15),(R Z5053 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1944 38),Z6575,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2863,(R Z7178 u98 98),Z2863,Z2863⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4164 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1052 86),Z5490,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2172,(R Z6808 u98 98),Z2172,Z2172⟩,⟨Z3177,Z7387,Z3177,Z3177⟩⟩,⟨⟨(R u38 Z262 38),Z4676,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1382,(R Z5847 u120 120),Z1382,Z1382⟩,⟨Z2367,(R Z6958 u88 88),Z2367,Z2367⟩,⟨Z3318,Z7606,Z3318,Z3318⟩⟩,⟨⟨(R Z485 u26 26),Z4903,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1765,Z6204,Z1765,Z1765⟩,⟨(R u49 Z2608 49),(R Z7087 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3557,Z7832,Z3557,Z3557⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R (R Z5108 u26 26) u78 78) u90 90),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2019,Z6639,Z2019,Z2019⟩,⟨(R u113 Z2953 113),(R Z7213 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3830⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4344,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R (R u86 Z1124 86) u88 88),(R (R Z5520 u26 26) u90 90),(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨(R Z2240 u108 108),Z6838,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3213,(R (R Z7491 u88 88) u98 98),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z340 79),Z4732,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5871,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6986,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3378,Z7660,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z557 79),(R Z4936 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z6388 u88 88),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2700,Z7116,Z2700,Z2700⟩,Z3639⟩,⟨⟨(R u86 Z902 86),(R Z5178 u78 78),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R u38 Z2046 38),Z6720,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3002,(R Z7251 u98 98),Z3002,Z3002⟩,Z3876⟩⟩,⟨⟨⟨Z158,(R (R Z4404 u26 26) u90 90),Z158,Z158⟩,⟨(R Z1181 u95 95),(R (R Z5570 u26 26) u90 90),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2295,Z6872,Z2295,Z2295⟩,⟨(R u63 Z3234 63),(R (R Z7524 u88 88) u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z380,(R Z4781 u120 120),Z380,Z380⟩,⟨Z1482,Z6031,Z1482,Z1482⟩,⟨(R u49 Z2515 49),Z7015,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3458,Z7710,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z658 79),(R Z5029 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u38 Z1928 38),(R Z6535 u98 98),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u38 Z2765 38),Z7143,(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3686⟩,⟨⟨Z965,(R (R Z5231 u26 26) u90 90),Z965,Z965⟩,⟨Z2110,Z6744,Z2110,Z2110⟩,⟨(R u127 Z3051 127),Z7288,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4098 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1006 116),(R (R Z5418 u26 26) u90 90),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2145,Z6777,Z2145,Z2145⟩,⟨(R u63 Z3127 63),(R Z7354 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4636,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1287,Z5822,Z1287,Z1287⟩,⟨Z2351,Z6913,Z2351,Z2351⟩,⟨(R u63 Z3266 63),Z7577,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4885,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6135,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2546 49),Z7056,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3519,(R Z7764 u98 98),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z746 79),(R Z5065 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1977,Z6595,Z1977,Z1977⟩,⟨Z2883,Z7186,Z2883,Z2883⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4176 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1075,Z5499,Z1075,Z1075⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z6819 u98 98),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3196,(R Z7403 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4688,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1389 u95 95),Z5852,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2380,Z6969,Z2380,Z2380⟩,⟨Z3325,Z7621,Z3325,Z3325⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4916 u76 76) u78 78),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1789 u36 36),Z6231,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7094 u88 88),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R (R Z5112 u26 26) u78 78) u90 90) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2027,Z6659,Z2027,Z2027⟩,⟨Z2961,Z7226,Z2961,Z2961⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4356,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u86 Z1128 86) u88 88),(R (R Z5528 u26 26) u90 90),(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨(R u44 Z2246 44),(R Z6844 u98 98),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3217,(R Z7499 u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z346 79),(R Z4744 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5983,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2454,(R Z6994 u98 98),Z2454,Z2454⟩,⟨Z3397,Z7669,Z3397,Z3397⟩⟩,⟨⟨Z579,(R (R Z4963 u76 76) u120 120),Z579,Z579⟩,⟨Z1897,(R Z6412 u98 98),Z1897,Z1897⟩,⟨(R u113 Z2727 113),Z7120,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3645⟩,⟨⟨Z922,(R Z5188 u78 78),Z922,Z922⟩,⟨(R u100 Z2063 100),Z6729,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z3012,Z7257,Z3012,Z3012⟩,Z3881⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z4412 u26 26) u90 90) u120 120),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1201,(R (R Z5576 u26 26) u90 90),Z1201,Z1201⟩,⟨Z2326,(R Z6887 u88 88),Z2326,Z2326⟩,⟨(R u63 Z3239 63),(R Z7532 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z394,Z4812,Z394,Z394⟩,⟨(R Z1496 u95 95),(R Z6061 u98 98),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2525 113),Z7032,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3464,(R Z7733 u98 98),Z3464,Z3464⟩⟩,⟨⟨Z677,(R Z5036 u76 76),Z677,Z677⟩,⟨(R u38 Z1932 38),(R Z6541 u98 98),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7151,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3699⟩,⟨⟨Z970,Z5253,Z970,Z970⟩,⟨Z2116,(R Z6750 u88 88),Z2116,Z2116⟩,⟨(R u127 Z3062 127),Z7305,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4108 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1016 116),(R (R Z5425 u26 26) u90 90),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u44 Z2149 44),(R Z6794 u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3152 127),(R Z7360 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4648,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1356,Z5828,Z1356,Z1356⟩,⟨Z2358,Z6930,Z2358,Z2358⟩,⟨(R u63 Z3272 63),(R Z7590 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z459,(R Z4891 u120 120),Z459,Z459⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6147,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),Z7066,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3525,Z7799,Z3525,Z3525⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5069 u78 78),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2001,Z6607,Z2001,Z2001⟩,⟨(R u49 Z2920 49),(R Z7202 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4198 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1110 86),Z5508,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 Z2193 44),Z6823,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3200,Z7421,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z309 15),(R Z4700 u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1394,Z5859,Z1394,Z1394⟩,⟨(R (R Z2398 u78 78) u102 102),Z6975,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3352,(R Z7643 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z513 15),(R Z4922 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u100 Z1798 100),Z6279,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2635 113),Z7106,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5165 u78 78),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z2032 38),Z6696,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2977,Z7231,Z2977,Z2977⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4371 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,(R (R Z5559 u26 26) u90 90),Z1154,Z1154⟩,⟨(R u44 Z2254 44),Z6855,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3223,(R Z7510 u88 88),Z3223,Z3223⟩⟩,⟨⟨Z365,(R (R (R Z4754 u26 26) u78 78) u90 90),Z365,Z365⟩,⟨Z1454,Z5999,Z1454,Z1454⟩,⟨(R Z2501 u108 108),(R Z7000 u98 98),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3417,Z7683,Z3417,Z3417⟩⟩,⟨⟨(R u44 Z585 44),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1918 u102 102),Z6463,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2738 113),Z7126,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3661⟩,⟨⟨Z941,Z5218,Z941,Z941⟩,⟨Z2083,Z6733,Z2083,Z2083⟩,⟨(R Z3016 u90 90),Z7265,(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4454,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z5580 u26 26) u90 90),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2330,Z6893,Z2330,Z2330⟩,⟨(R u127 Z3248 127),(R Z7544 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4819 u26 26) u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1510,Z6069,Z1510,Z1510⟩,⟨(R u113 Z2529 113),(R Z7039 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3489,(R Z7739 u98 98),Z3489,Z3489⟩⟩,⟨⟨Z689,(R Z5043 u76 76),Z689,Z689⟩,⟨(R u38 Z1936 38),(R Z6547 u98 98),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u63 Z2815 63),Z7159,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3725⟩,⟨⟨Z975,Z5292,Z975,Z975⟩,⟨Z2128,Z6756,Z2128,Z2128⟩,⟨(R u44 Z3087 44),(R Z7316 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4066 u26 26) u76 76) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z984,Z5302,Z984,Z984⟩,⟨Z2135,(R Z6765 u88 88),Z2135,Z2135⟩,⟨(R u116 Z3106 116),Z7324,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z188 u76 76),Z4484,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1273,(R (R (R Z5585 u26 26) u90 90) u120 120),Z1273,Z1273⟩,⟨Z2342,(R Z6903 u88 88),Z2342,Z2342⟩,⟨(R u127 Z3254 127),(R Z7551 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4824 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6087,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z7046,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,(R Z7747 u98 98),Z3498,Z3498⟩⟩,⟨⟨Z694,(R Z5050 u76 76),Z694,Z694⟩,⟨(R u38 Z1941 38),(R Z6567 u98 98),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2850 127),Z7172,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4136 u26 26) u78 78) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1046 u22 22),(R (R Z5430 u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2156,(R Z6804 u88 88),Z2156,Z2156⟩,⟨(R u127 Z3164 127),Z7376,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z249,(R Z4664 u120 120),Z249,Z249⟩,⟨Z1375,Z5841,Z1375,Z1375⟩,⟨(R u38 Z2363 38),(R Z6952 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7597,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4899,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6196 u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2572 113),(R Z7083 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3546,Z7821,Z3546,Z3546⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5102 u26 26) u78 78) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2013,Z6624,Z2013,Z2013⟩,⟨(R u113 Z2946 113),(R Z7208 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4315 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1121 86),(R (R Z5517 u26 26) u90 90),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2236 u108 108),Z6830,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3209,(R Z7451 u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z331 79),Z4716,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1415 u26 26) u32 32),Z5865,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6982 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3372,(R Z7650 u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z551 79),(R Z4933 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6347,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 (R u100 Z2689 100) 116),Z7111,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,Z3632⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5171 u78 78),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2040,(R Z6717 u88 88),Z2040,Z2040⟩,⟨Z2992,(R Z7248 u98 98),Z2992,Z2992⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4395 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5566 u26 26) u90 90),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6865,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3228,(R Z7520 u88 88),Z3228,Z3228⟩⟩,⟨⟨Z377,Z4777,Z377,Z377⟩,⟨Z1478,Z6016,Z1478,Z1478⟩,⟨(R u49 Z2511 49),Z7010,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3452,(R Z7695 u98 98),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z1925 38),Z6503,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2750,(R Z7133 u98 98),Z2750,Z2750⟩,Z3680⟩,⟨⟨Z960,(R (R Z5228 u26 26) u90 90),Z960,Z960⟩,⟨Z2107,Z6739,Z2107,Z2107⟩,⟨(R u127 Z3045 127),Z7274,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z3996 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4076 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 Z1000 116),Z5309,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u44 Z2139 44),Z6771,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u116 Z3115 116),Z7341,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u1 Z213 1),Z4624,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1283 u90 90),Z5700,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2347,Z6909,Z2347,Z2347⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7563 u88 88),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4879,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1645 96),Z6099,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2538 113),Z7052,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3506,(R Z7753 u98 98),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5054 u76 76) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1946 38),Z6579,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2875,Z7179,Z2875,Z2875⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4168 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1053 86),Z5495,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2181,Z6816,Z2181,Z2181⟩,⟨Z3184,Z7393,Z3184,Z3184⟩⟩,⟨⟨(R Z268 u22 22),Z4678,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1383,Z5848,Z1383,Z1383⟩,⟨(R u38 Z2368 38),(R Z6961 u98 98),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3320,Z7611,Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z4904 u76 76) u78 78),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R Z1786 u36 36),Z6207,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2610 49),(R Z7088 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3559⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5109 u26 26) u78 78) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2022,Z6640,Z2022,Z2022⟩,⟨(R u113 Z2955 113),(R Z7214 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3831⟩⟩,⟨⟨⟨Z88,Z4348,Z88,Z88⟩,⟨(R (R u86 Z1125 86) u88 88),(R (R Z5524 u26 26) u90 90),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2241,(R Z6839 u98 98),Z2241,Z2241⟩,⟨Z3214,(R Z7493 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4733 u76 76) u78 78),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u96 Z1425 96),Z5955,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6990,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3392,Z7663,Z3392,Z3392⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4952 u26 26) u76 76) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),(R Z6395 u88 88),(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨(R u49 Z2706 49),Z7117,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3641⟩,⟨⟨(R u86 Z903 86),(R Z5179 u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2050,(R Z6721 u98 98),Z2050,Z2050⟩,⟨Z3003,(R Z7253 u98 98),Z3003,Z3003⟩,Z3878⟩⟩,⟨⟨⟨Z162,(R (R Z4406 u26 26) u90 90),Z162,Z162⟩,⟨Z1188,(R (R Z5571 u26 26) u90 90),Z1188,Z1188⟩,⟨Z2317,Z6879,Z2317,Z2317⟩,⟨(R u63 Z3235 63),(R (R Z7527 u88 88) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z383,Z4783,Z383,Z383⟩,⟨Z1483,Z6035,Z1483,Z1483⟩,⟨(R u49 Z2518 49),Z7018,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3460,Z7716,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z659 79),(R Z5031 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1929 38),(R Z6536 u98 98),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2767 38),Z7144,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3688⟩,⟨⟨Z966,(R (R (R Z5232 u26 26) u90 90) u120 120),Z966,Z966⟩,⟨Z2112,Z6746,Z2112,Z2112⟩,⟨(R u127 Z3056 127),Z7289,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4100 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1010,(R (R Z5419 u26 26) u90 90),Z1010,Z1010⟩,⟨Z2146,Z6778,Z2146,Z2146⟩,⟨(R u63 Z3128 63),(R Z7355 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4638 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1341,Z5823,Z1341,Z1341⟩,⟨Z2352,Z6915,Z2352,Z2352⟩,⟨(R u63 Z3267 63),Z7586,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4886 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),Z6139,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u49 Z2547 49),(R Z7058 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3521,(R Z7765 u98 98),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z747 79),(R Z5066 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1989,Z6599,Z1989,Z1989⟩,⟨(R Z2884 u52 52),(R Z7188 u88 88),(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4180 u78 78) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1107 86),(R Z5503 u120 120),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R (R Z2188 u98 98) u108 108),Z6820,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3197,(R Z7404 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z300,Z4692,Z300,Z300⟩,⟨(R Z1390 u95 95),Z5853,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2386,Z6970,Z2386,Z2386⟩,⟨Z3327,Z7628,Z3327,Z3327⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4917 u76 76) u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1791,Z6247,Z1791,Z1791⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7097 u98 98),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3578⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5113 u26 26) u78 78) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2028,Z6667,Z2028,Z2028⟩,⟨Z2965,(R Z7228 u98 98),Z2965,Z2965⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4364,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1129,(R (R (R Z5529 u26 26) u90 90) u120 120),Z1129,Z1129⟩,⟨(R u44 Z2248 44),(R Z6846 u98 98),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3220,(R Z7500 u88 88),Z3220,Z3220⟩⟩,⟨⟨Z353,(R Z4745 u76 76),Z353,Z353⟩,⟨Z1447,(R Z5991 u98 98),Z1447,Z1447⟩,⟨Z2478,(R Z6995 u98 98),Z2478,Z2478⟩,⟨Z3399,Z7671,Z3399,Z3399⟩⟩,⟨⟨(R u44 Z580 44),(R Z4964 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1911,Z6423,Z1911,Z1911⟩,⟨(R u113 Z2731 113),Z7121,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3647⟩,⟨⟨Z924,(R Z5189 u78 78),Z924,Z924⟩,⟨Z2065,Z6730,Z2065,Z2065⟩,⟨(R Z3013 u90 90),Z7259,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3882⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4418 u26 26) u90 90),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5577 u26 26) u90 90),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2327,Z6889,Z2327,Z2327⟩,⟨(R u63 Z3241 63),(R Z7537 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4813 u26 26) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1497 u95 95),(R Z6063 u98 98),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2526 113),Z7033,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,(R Z7734 u98 98),Z3465,Z3465⟩⟩,⟨⟨Z679,(R Z5038 u76 76),Z679,Z679⟩,⟨(R u38 Z1933 38),(R Z6543 u98 98),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2806,Z7154,Z2806,Z2806⟩,Z3703⟩,⟨⟨Z971,Z5256,Z971,Z971⟩,⟨Z2121,Z6752,Z2121,Z2121⟩,⟨(R u127 Z3063 127),(R Z7308 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4112 u76 76) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1017 u88 88),(R (R Z5426 u26 26) u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u44 Z2150 44),(R Z6795 u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3153 127),(R Z7361 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4652,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1364,(R Z5832 u120 120),Z1364,Z1364⟩,⟨(R u38 Z2359 38),(R Z6947 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3291 127),(R Z7591 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z460,Z4892,Z460,Z460⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6155,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),Z7067,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3536,Z7801,Z3536,Z3536⟩⟩,⟨⟨Z758,(R Z5071 u78 78),Z758,Z758⟩,⟨Z2002,Z6608,Z2002,Z2002⟩,⟨(R u49 Z2921 49),(R Z7203 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4224,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1111 86),(R (R Z5509 u26 26) u90 90),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u44 Z2197 44),Z6825,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3201,Z7422,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z315 15),Z4704,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1402,(R Z5860 u120 120),Z1402,Z1402⟩,⟨(R (R Z2399 u78 78) u102 102),Z6976,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3353,(R Z7644 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u100 Z1799 100),Z6280,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2636 113),Z7107,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3595⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5166 u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z2033 38),Z6699,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2986,Z7232,Z2986,Z2986⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4372 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R (R Z5562 u26 26) u90 90),Z1167,Z1167⟩,⟨(R u44 Z2255 44),Z6856,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3224,(R (R Z7512 u88 88) u98 98),Z3224,Z3224⟩⟩,⟨⟨Z366,(R Z4764 u78 78),Z366,Z366⟩,⟨Z1464,Z6000,Z1464,Z1464⟩,⟨(R Z2503 u108 108),Z7001,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3418,(R Z7688 u98 98),Z3418,Z3418⟩⟩,⟨⟨Z586,(R (R (R Z4972 u26 26) u76 76) u90 90),Z586,Z586⟩,⟨(R Z1919 u102 102),Z6479,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2739 113),(R Z7128 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3665⟩,⟨⟨Z948,Z5221,Z948,Z948⟩,⟨Z2084,(R Z6734 u88 88),Z2084,Z2084⟩,⟨(R Z3017 u90 90),Z7266,(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4456,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1235,(R (R (R Z5581 u26 26) u90 90) u120 120),Z1235,Z1235⟩,⟨Z2331,Z6894,Z2331,Z2331⟩,⟨(R u127 Z3249 127),(R Z7545 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4820 u26 26) u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z6071,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u113 Z2530 113),Z7041,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3491,(R Z7741 u98 98),Z3491,Z3491⟩⟩,⟨⟨Z690,(R (R Z5044 u76 76) u120 120),Z690,Z690⟩,⟨(R u38 Z1937 38),(R Z6555 u98 98),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u63 Z2826 63),Z7161,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3726⟩,⟨⟨Z976,Z5294,Z976,Z976⟩,⟨Z2130,Z6757,Z2130,Z2130⟩,⟨(R u44 Z3090 44),(R Z7318 u88 88),(R u44 Z3090 44),(R u44 Z3090 44)⟩,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4067 u26 26) u76 76) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z987,Z5303,Z987,Z987⟩,⟨Z2136,Z6767,Z2136,Z2136⟩,⟨(R u116 Z3108 116),Z7331,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z194,Z4488,Z194,Z194⟩,⟨Z1277,(R (R Z5586 u26 26) u90 90),Z1277,Z1277⟩,⟨Z2343,Z6905,Z2343,Z2343⟩,⟨(R u127 Z3255 127),(R Z7555 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4825 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6088,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),Z7047,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3500,(R Z7748 u98 98),Z3500,Z3500⟩⟩,⟨⟨Z695,(R (R Z5051 u76 76) u120 120),Z695,Z695⟩,⟨(R u38 Z1942 38),Z6571,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2852 127),(R Z7174 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4140 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1048 u22 22),Z5452,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2168,(R Z6805 u88 88),Z2168,Z2168⟩,⟨(R u127 Z3165 127),Z7379,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u38 Z251 38),Z4668,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1376,Z5842,Z1376,Z1376⟩,⟨Z2364,(R Z6955 u88 88),Z2364,Z2364⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7603,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4900,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6199,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2574 113),(R Z7084 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3547,Z7828,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5103 u26 26) u78 78) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2015,Z6627,Z2015,Z2015⟩,⟨(R u113 Z2947 113),(R Z7209 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4320,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1122 86),(R (R (R Z5518 u26 26) u90 90) u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2237 u108 108),Z6832,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3210,Z7472,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z334 79),Z4720,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1417 u26 26) u32 32),Z5868,(R (R Z1417 u26 26) u32 32),(R (R Z1417 u26 26) u32 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6983,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3375,(R Z7651 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4934 u76 76) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u100 Z1851 100),(R (R Z6363 u88 88) u98 98),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u116 (R u100 Z2693 100) 116),Z7112,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,Z3633⟩,⟨⟨(R Z887 u22 22),(R Z5174 u78 78),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u38 Z2044 38),Z6718,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2994,(R Z7249 u98 98),Z2994,Z2994⟩,Z3874⟩⟩,⟨⟨⟨Z139,(R (R Z4396 u26 26) u90 90),Z139,Z139⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5568 u26 26) u90 90),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6867,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3229,(R Z7521 u88 88),Z3229,Z3229⟩⟩,⟨⟨Z378,Z4778,Z378,Z378⟩,⟨Z1479,Z6023,Z1479,Z1479⟩,⟨(R u49 Z2513 49),Z7012,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3454,Z7697,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u38 Z1926 38),Z6507,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2753,(R Z7135 u98 98),Z2753,Z2753⟩,Z3682⟩,⟨⟨Z961,(R (R Z5229 u26 26) u90 90),Z961,Z961⟩,⟨Z2108,Z6740,Z2108,Z2108⟩,⟨(R u127 Z3049 127),Z7276,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4092 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1004,(R Z5311 u120 120),Z1004,Z1004⟩,⟨(R u44 Z2140 44),Z6772,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3120 u108 108),Z7342,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z4628,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1285 u90 90),Z5818,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2348,Z6910,Z2348,Z2348⟩,⟨Z3264,(R Z7566 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z441 65),(R Z4880 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z6123,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u113 Z2540 113),Z7053,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3514,(R Z7757 u98 98),Z3514,Z3514⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5059 u26 26) u78 78) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1948 38),Z6587,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2880 u52 52),Z7181,(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4172 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1057 86),(R Z5496 u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2183 u98 98) u108 108),Z6817,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3194,Z7397,Z3194,Z3194⟩⟩,⟨⟨(R u86 Z276 86),Z4680,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1387,Z5849,Z1387,Z1387⟩,⟨Z2375,Z6962,Z2375,Z2375⟩,⟨Z3323,Z7616,Z3323,Z3323⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R (R Z4907 u26 26) u76 76) u78 78) u90 90),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1787 u36 36),Z6220,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7091 u88 88),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3560⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R (R Z5110 u26 26) u78 78) u90 90),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2024,Z6647,Z2024,Z2024⟩,⟨(R u113 Z2956 113),(R Z7217 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4352,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z5525 u26 26) u90 90),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u44 Z2243 44),(R Z6840 u98 98),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3215,(R Z7494 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z343 79),(R Z4734 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u96 Z1427 96),Z5959,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6992 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3393,Z7665,Z3393,Z3393⟩⟩,⟨⟨(R u44 Z574 44),(R Z4960 u76 76),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1871,(R Z6399 u88 88),Z1871,Z1871⟩,⟨(R u49 Z2707 49),(R Z7118 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3642⟩,⟨⟨(R Z914 u90 90),(R Z5183 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z2055 u36 36),Z6723,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3005,(R Z7255 u98 98),Z3005,Z3005⟩,Z3879⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4408 u26 26) u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1189,(R (R Z5573 u26 26) u90 90),Z1189,Z1189⟩,⟨Z2318,Z6880,Z2318,Z2318⟩,⟨(R u63 Z3237 63),(R (R Z7529 u88 88) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z390,(R (R Z4799 u26 26) u90 90),Z390,Z390⟩,⟨Z1491,Z6039,Z1491,Z1491⟩,⟨(R u49 Z2522 49),Z7020,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3462,Z7728,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z660 79),(R Z5032 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1930 38),(R Z6539 u98 98),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u86 Z2788 86),Z7145,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3690⟩,⟨⟨Z967,(R (R Z5233 u26 26) u90 90),Z967,Z967⟩,⟨Z2113,Z6747,Z2113,Z2113⟩,⟨(R u127 Z3057 127),Z7292,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4104 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1011 116),(R (R Z5423 u26 26) u90 90),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R u44 Z2147 44),(R Z6783 u98 98),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3140 63),(R Z7356 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4640 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1343,Z5824,Z1343,Z1343⟩,⟨(R u38 Z2356 38),(R Z6922 u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3269 63),(R Z7588 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4888,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z6140,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u49 Z2548 49),Z7060,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3522,(R Z7768 u98 98),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z748 79),(R Z5067 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1990,Z6603,Z1990,Z1990⟩,⟨(R Z2885 u52 52),(R Z7192 u98 98),(R Z2885 u52 52),(R Z2885 u52 52)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4184 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1108 86),Z5504,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2189,Z6821,Z2189,Z2189⟩,⟨Z3198,(R Z7409 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z305 15),Z4694,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1392 u95 95),(R Z5857 u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6972 u98 98),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3328,Z7629,Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z4919 u76 76) u78 78),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u100 Z1796 100),(R Z6255 u98 98),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2632 113),Z7098,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3585⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5114 u26 26) u78 78) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,Z6671,Z2029,Z2029⟩,⟨Z2971,Z7229,Z2971,Z2971⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4369 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1130,(R (R Z5530 u26 26) u90 90),Z1130,Z1130⟩,⟨(R u44 Z2249 44),(R Z6847 u98 98),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3221,(R (R Z7502 u88 88) u98 98),Z3221,Z3221⟩⟩,⟨⟨Z356,(R Z4747 u76 76),Z356,Z356⟩,⟨Z1452,(R Z5992 u98 98),Z1452,Z1452⟩,⟨Z2494,(R Z6997 u98 98),Z2494,Z2494⟩,⟨Z3412,Z7672,Z3412,Z3412⟩⟩,⟨⟨(R u44 Z581 44),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1912,Z6447,Z1912,Z1912⟩,⟨(R u113 Z2732 113),Z7122,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3649⟩,⟨⟨Z938,(R Z5192 u78 78),Z938,Z938⟩,⟨(R u100 Z2074 100),Z6731,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z3014 u90 90),Z7261,(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z3884⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4420 u26 26) u90 90),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R Z1204 u22 22) u32 32),(R (R (R Z5578 u26 26) u90 90) u120 120),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2328,Z6890,Z2328,Z2328⟩,⟨(R u63 Z3242 63),(R Z7539 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z401,(R (R Z4814 u26 26) u90 90),Z401,Z401⟩,⟨(R Z1499 u95 95),(R Z6064 u98 98),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2527 113),Z7036,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3467,(R Z7735 u98 98),Z3467,Z3467⟩⟩,⟨⟨Z683,(R (R Z5039 u76 76) u120 120),Z683,Z683⟩,⟨(R u38 Z1934 38),(R Z6544 u98 98),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2811 63),Z7156,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3704⟩,⟨⟨Z972,Z5288,Z972,Z972⟩,⟨Z2122,Z6753,Z2122,Z2122⟩,⟨Z3068,(R (R Z7310 u88 88) u98 98),Z3068,Z3068⟩,(R Z4038 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4116 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z5427 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u44 Z2151 44),(R (R Z6796 u88 88) u98 98),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3154 127),Z7368,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4656,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1366,Z5833,Z1366,Z1366⟩,⟨Z2360,(R Z6948 u88 88),Z2360,Z2360⟩,⟨(R u127 Z3293 127),(R Z7593 u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z470,Z4893,Z470,Z470⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6163,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z7070,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3539,Z7806,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z759 15),(R Z5072 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2004,Z6615,Z2004,Z2004⟩,⟨(R u49 Z2932 49),(R (R Z7205 u88 88) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4238,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1112 86),(R (R Z5513 u26 26) u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u44 Z2198 44),Z6827,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3202,(R Z7444 u98 98),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z318 15),Z4708,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1403,Z5862,Z1403,Z1403⟩,⟨(R (R Z2400 u78 78) u102 102),Z6978,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨Z3355,(R Z7645 u98 98),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z518 15),(R Z4925 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u100 Z1800 100),Z6291,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u116 (R u100 Z2681 100) 116),(R Z7108 u98 98),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,Z3596⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5167 u78 78),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z2034 38),Z6711,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z2989 u26 26),Z7234,(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4376 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1168,(R (R (R Z5563 u26 26) u90 90) u120 120),Z1168,Z1168⟩,⟨(R u44 Z2258 44),Z6861,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3225,(R Z7514 u88 88),Z3225,Z3225⟩⟩,⟨⟨Z369,(R Z4766 u78 78),Z369,Z369⟩,⟨Z1465,Z6003,Z1465,Z1465⟩,⟨(R Z2505 u108 108),Z7002,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3420,(R Z7689 u98 98),Z3420,Z3420⟩⟩,⟨⟨Z618,(R (R (R Z4973 u26 26) u76 76) u90 90),Z618,Z618⟩,⟨(R Z1920 u102 102),Z6487,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2743 113),(R Z7129 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3670⟩,⟨⟨Z949,(R (R Z5222 u26 26) u90 90),Z949,Z949⟩,⟨Z2096,Z6736,Z2096,Z2096⟩,⟨Z3018,Z7268,Z3018,Z3018⟩,Z3992⟩⟩,⟨⟨⟨Z179,(R Z4460 u120 120),Z179,Z179⟩,⟨Z1248,(R (R Z5582 u26 26) u90 90),Z1248,Z1248⟩,⟨Z2338,Z6897,Z2338,Z2338⟩,⟨(R u127 Z3250 127),(R Z7546 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z406,(R (R Z4821 u26 26) u90 90),Z406,Z406⟩,⟨(R u96 Z1530 96),Z6072,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2531 113),Z7042,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3493,(R Z7742 u98 98),Z3493,Z3493⟩⟩,⟨⟨Z691,(R Z5045 u76 76),Z691,Z691⟩,⟨(R u38 Z1938 38),(R Z6556 u98 98),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2846 127),Z7162,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3729⟩,⟨⟨Z978,Z5299,Z978,Z978⟩,⟨Z2131,Z6760,Z2131,Z2131⟩,⟨(R Z3093 u52 52),(R Z7319 u88 88),(R Z3093 u52 52),(R Z3093 u52 52)⟩,(R (R Z4052 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4068 u26 26) u76 76) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z992 u52 52),(R Z5307 u120 120),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u44 Z2137 44),Z6768,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3110,(R Z7333 u98 98),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z200 1),Z4492,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1280,Z5643,Z1280,Z1280⟩,⟨Z2344,(R Z6907 u98 98),Z2344,Z2344⟩,⟨(R u127 Z3257 127),(R Z7556 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4847,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6095,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),Z7049,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3501,(R Z7750 u98 98),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z732 15),(R Z5052 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1943 38),Z6572,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2855 u120 120),Z7176,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3739⟩⟩,⟨⟨⟨Z35,(R Z4160 u78 78),Z35,Z35⟩,⟨(R u86 Z1051 86),Z5488,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2169,Z6806,Z2169,Z2169⟩,⟨(R u127 Z3166 127),Z7381,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z258,Z4672,Z258,Z258⟩,⟨Z1381,Z5843,Z1381,Z1381⟩,⟨(R u38 Z2366 38),(R Z6957 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3317,Z7604,Z3317,Z3317⟩⟩,⟨⟨(R Z484 u26 26),(R Z4902 u120 120),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1736 u36 36),Z6203,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2576 113),(R (R Z7085 u88 88) u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3553,Z7829,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5107 u26 26) u78 78) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2016,Z6631,Z2016,Z2016⟩,⟨(R u113 Z2952 113),(R Z7211 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4340,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u86 Z1123 86) u88 88),(R (R Z5519 u26 26) u90 90),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨(R Z2238 u108 108),Z6837,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3211,Z7488,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z335 79),(R Z4724 u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1419 u32 32),(R Z5869 u120 120),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6984,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3376,Z7658,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z556 79),(R Z4935 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z6364 u88 88) u98 98),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R (R u116 Z2695 116) u120 120),Z7114,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,Z3637⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5177 u78 78),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u38 Z2045 38),Z6719,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2997,(R Z7250 u98 98),Z2997,Z2997⟩,Z3875⟩⟩,⟨⟨⟨Z141,(R (R Z4400 u26 26) u90 90),Z141,Z141⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R (R Z5569 u26 26) u90 90) u120 120),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6868,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u63 Z3232 63),(R (R Z7523 u88 88) u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z379,Z4780,Z379,Z379⟩,⟨Z1480,Z6027,Z1480,Z1480⟩,⟨(R u49 Z2514 49),Z7014,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3456,Z7706,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1927 38),Z6531,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2764,(R Z7136 u98 98),Z2764,Z2764⟩,Z3684⟩,⟨⟨Z964,(R (R Z5230 u26 26) u90 90),Z964,Z964⟩,⟨Z2109,Z6741,Z2109,Z2109⟩,⟨(R u127 Z3050 127),Z7277,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4096 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 Z1005 116),Z5312,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2144,Z6775,Z2144,Z2144⟩,⟨Z3124,Z7351,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z225 65),Z4634,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1286 u90 90),Z5819,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u38 Z2350 38),Z6911,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3265 63),(R Z7568 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4882,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R Z6131 u98 98),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨Z2541,(R Z7054 u88 88),Z2541,Z2541⟩,⟨Z3517,(R Z7758 u98 98),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z744 79),(R Z5061 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1950 38),Z6588,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R Z2882 u52 52),Z7184,(R Z2882 u52 52),(R Z2882 u52 52)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4173 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1058 86),Z5497,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2184 u98 98) u108 108),Z6818,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3195,(R (R Z7401 u88 88) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u86 Z285 86),(R Z4684 u120 120),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1388 u95 95),(R Z5850 u120 120),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2377,Z6965,Z2377,Z2377⟩,⟨Z3324,Z7617,Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R Z4915 u76 76) u78 78),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R Z1788 u36 36),Z6227,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7093 u88 88),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5111 u26 26) u78 78) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2025,Z6651,Z2025,Z2025⟩,⟨(R u113 Z2958 113),Z7220,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4354,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1127 86),(R (R Z5527 u26 26) u90 90),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u44 Z2245 44),(R Z6841 u98 98),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3216,(R Z7497 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u96 Z1438 96),Z5967,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6993 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3395,Z7667,Z3395,Z3395⟩⟩,⟨⟨(R u44 Z578 44),(R Z4962 u76 76),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u38 Z1873 38),(R Z6411 u98 98),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2719 49),Z7119,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3644⟩,⟨⟨Z917,(R Z5186 u78 78),Z917,Z917⟩,⟨(R u100 Z2061 100),Z6724,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3008,(R Z7256 u98 98),Z3008,Z3008⟩,Z3880⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4410 u26 26) u90 90) u120 120),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1192,(R (R (R Z5574 u26 26) u90 90) u120 120),Z1192,Z1192⟩,⟨Z2319,Z6883,Z2319,Z2319⟩,⟨(R u63 Z3238 63),(R (R Z7530 u88 88) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z392,Z4806,Z392,Z392⟩,⟨(R Z1494 u95 95),Z6055,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2524 49),Z7025,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3463,Z7732,Z3463,Z3463⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z5033 u76 76) u120 120),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u38 Z1931 38),(R Z6540 u98 98),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u86 Z2797 86),Z7150,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3697⟩,⟨⟨Z969,(R (R Z5234 u26 26) u90 90),Z969,Z969⟩,⟨Z2115,Z6748,Z2115,Z2115⟩,⟨(R u127 Z3061 127),(R Z7297 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4106 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 Z1012 116),(R (R Z5424 u26 26) u90 90),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u44 Z2148 44),Z6791,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3151 127),(R Z7358 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4644,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1355,(R Z5825 u120 120),Z1355,Z1355⟩,⟨(R u38 Z2357 38),Z6925,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3270 63),(R Z7589 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4890,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1659,Z6143,Z1659,Z1659⟩,⟨(R u49 Z2549 49),Z7062,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3524,Z7774,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z751 79),(R Z5068 u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1998,Z6604,Z1998,Z1998⟩,⟨Z2912,Z7200,Z2912,Z2912⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4188 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1109 86),(R Z5507 u120 120),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u44 Z2191 44),Z6822,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3199,(R Z7413 u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z308 15),Z4696,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1393 u95 95),Z5858,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2397 u78 78),Z6974,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3351,Z7632,Z3351,Z3351⟩⟩,⟨⟨Z512,(R (R Z4920 u76 76) u78 78),Z512,Z512⟩,⟨(R u100 Z1797 100),Z6263,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2633 113),Z7101,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3587⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5131 u78 78),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2030,Z6695,Z2030,Z2030⟩,⟨Z2976,Z7230,Z2976,Z2976⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4370 u26 26) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1153,(R (R Z5531 u26 26) u90 90),Z1153,Z1153⟩,⟨(R u44 Z2252 44),Z6854,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3222,(R Z7505 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z359,(R Z4749 u76 76),Z359,Z359⟩,⟨Z1453,Z5995,Z1453,Z1453⟩,⟨Z2495,(R Z6999 u98 98),Z2495,Z2495⟩,⟨Z3413,Z7677,Z3413,Z3413⟩⟩,⟨⟨(R u44 Z583 44),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1913,(R Z6455 u98 98),Z1913,Z1913⟩,⟨(R u113 Z2733 113),Z7124,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3651⟩,⟨⟨Z940,(R (R Z5208 u26 26) u90 90),Z940,Z940⟩,⟨(R (R Z2080 u102 102) u120 120),Z6732,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R Z3015 u90 90),Z7263,(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z3885⟩⟩,⟨⟨⟨Z173,Z4444,Z173,Z173⟩,⟨(R Z1205 u22 22),(R (R Z5579 u26 26) u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2329,(R Z6891 u98 98),Z2329,Z2329⟩,⟨(R u63 Z3247 63),(R Z7542 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4818 u26 26) u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1500,Z6067,Z1500,Z1500⟩,⟨(R u113 Z2528 113),Z7037,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,(R Z7737 u98 98),Z3488,Z3488⟩⟩,⟨⟨Z688,(R Z5040 u76 76),Z688,Z688⟩,⟨(R u38 Z1935 38),(R Z6545 u98 98),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u63 Z2814 63),Z7157,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3706⟩,⟨⟨Z973,(R Z5289 u120 120),Z973,Z973⟩,⟨Z2125,(R Z6754 u98 98),Z2125,Z2125⟩,⟨Z3071,(R Z7313 u88 88),Z3071,Z3071⟩,(R Z4040 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4120 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1044 u22 22),(R (R (R Z5428 u26 26) u90 90) u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u44 Z2152 44),(R Z6799 u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3162 127),Z7370,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z244,Z4658,Z244,Z244⟩,⟨Z1367,Z5839,Z1367,Z1367⟩,⟨Z2361,(R (R Z6949 u88 88) u98 98),Z2361,Z2361⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7595 u98 98),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z472,Z4894,Z472,Z472⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6167,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7080,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3542,Z7813,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5088 u26 26) u78 78) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2006,Z6616,Z2006,Z2006⟩,⟨(R u113 Z2940 113),(R Z7206 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4313 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1119 86),(R (R Z5514 u26 26) u90 90),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2229,Z6828,Z2229,Z2229⟩,⟨Z3203,(R Z7445 u98 98),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z320 15),(R Z4710 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1404,(R Z5863 u120 120),Z1404,Z1404⟩,⟨Z2401,Z6980,Z2401,Z2401⟩,⟨Z3357,(R Z7646 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z519 15),(R Z4930 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1808,(R Z6311 u98 98),Z1808,Z1808⟩,⟨(R u116 (R u100 Z2683 100) 116),Z7109,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,Z3613⟩,⟨⟨Z864,(R Z5168 u78 78),Z864,Z864⟩,⟨Z2038,Z6713,Z2038,Z2038⟩,⟨(R Z2990 u26 26),Z7236,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4392 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1171,(R (R Z5564 u26 26) u90 90),Z1171,Z1171⟩,⟨(R u44 Z2261 44),Z6862,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3226,(R Z7515 u88 88),Z3226,Z3226⟩⟩,⟨⟨Z370,(R (R Z4770 u26 26) u90 90),Z370,Z370⟩,⟨Z1470,Z6007,Z1470,Z1470⟩,⟨(R u49 Z2509 49),Z7007,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3434,(R Z7690 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1922 u102 102),Z6491,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2744 113),(R Z7130 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3672⟩,⟨⟨Z950,(R (R Z5223 u26 26) u90 90),Z950,Z950⟩,⟨Z2104,Z6737,Z2104,Z2104⟩,⟨(R u63 Z3024 63),Z7270,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z3993 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4464,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1259 u26 26),(R (R Z5583 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2339,Z6899,Z2339,Z2339⟩,⟨(R u127 Z3251 127),(R Z7548 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4822 u26 26) u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u86 Z1535 86),Z6075,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2532 113),Z7044,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3495,(R Z7744 u98 98),Z3495,Z3495⟩⟩,⟨⟨Z692,(R Z5046 u76 76),Z692,Z692⟩,⟨(R u38 Z1939 38),(R Z6563 u98 98),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2847 127),Z7168,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3730⟩,⟨⟨Z981,(R Z5300 u120 120),Z981,Z981⟩,⟨Z2133,Z6762,Z2133,Z2133⟩,⟨(R u116 Z3099 116),Z7320,(R u116 Z3099 116),(R u116 Z3099 116)⟩,(R Z4056 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26632 ok26632)
