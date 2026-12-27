import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s35733 : Store4 := (node (node (node (node (node (node (lf 1161964988953346054) (lf 3244397) (lf 1098999263142838332) (lf 1161964988953346054)) (node (lf 8486285992611741450374) (lf 981863889644453904) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129757137633420) (lf 1098983321566609416) (lf 129757137633420) (lf 129757137633420)) (node (lf 8121131093) (lf 1062926485121794060) (lf 8121131093) (lf 8121131093))) (node (node (lf 1155085) (lf 107214866432024) (lf 1155085) (lf 1155085)) (node (lf 7583834161) (lf 1117012562409111576) (lf 7583834161) (lf 7583834161)) (node (lf 47834326425623) (lf 860285396771553322) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615707) (lf 9002956945263654748180) (lf 8389615707) (lf 8389615707))) (node (node (lf 5704425491) (lf 864791194952532022) (lf 5704425491) (lf 5704425491)) (node (lf 1116998273120780456) (lf 963875884648546368) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827035) (lf 122608834625596) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 891810587452260400) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506840682645) (lf 138551552344176) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 9150512907644345892928) (lf 1630403) (lf 1630403)) (node (lf 1117020816129425576) (lf 1099008066416705644) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3359035) (lf 828760193340211250) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 9002983993249698086980) (lf 10000343173)) (node (lf 7181033515) (lf 85767544340504) (lf 7181033515) (lf 7181033515)) (node (lf 8781650092016033906830) (lf 1004418175020449804) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 891794094777827348) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301985295) (lf 819744752848519196) (lf 5301985295) (lf 5301985295)) (node (lf 3825623061) (lf 7600842270470639566876) (lf 3825623061) (lf 3825623061)) (node (lf 66526426882133) (lf 14965768240) (lf 66526426882133) (lf 66526426882133)) (node (lf 70926889558109) (lf 990883183661023270) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5838921751) (lf 102265520816186) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078634) (lf 1135024765116842070) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925349) (lf 1004418178778546244) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 1098979471933243440) (lf 3350935) (lf 3350935))) (node (node (lf 516111) (lf 6715317483540607893520) (lf 516111) (lf 516111)) (node (lf 15503909063) (lf 1135020364117213262) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 828737102253850632) (lf 1941613) (lf 1941613)) (node (lf 3260741) (lf 9003074055346641010738) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355835527) (lf 734172510832263184) (lf 8117540285406610391122) (lf 13355835527)) (node (lf 7315365931) (lf 864786790262095896) (lf 7315365931) (lf 7315365931)) (node (lf 133605361344659) (lf 1004403881905946644) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528306077753) (lf 828743700665794580) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 26939175837705) (lf 1135014318951071772) (lf 26939175837705) (lf 26939175837705)) (node (lf 65424633258023) (lf 927827290783072284) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626206978123) (lf 134155384815664) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445872513900345131228) (lf 93462515286058) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 84628054252196339615170568) (lf 105564055928896) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362575901) (lf 9298023799943902789678) (lf 4362575901) (lf 4362575901)) (node (lf 16443580645) (lf 1099000917913403462) (lf 16443580645) (lf 16443580645)) (node (lf 3473689) (lf 1098986069003108400) (lf 3473689) (lf 3473689))) (node (node (lf 8191210140627507527822) (lf 6715398548333900709904) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1044953874094915720) (lf 981902374027870294) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1076488969238724782) (lf 8559955859918876213260) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3539279) (lf 8117513249515194957880) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11342520453) (lf 963877532305375248) (lf 11342520453) (lf 11342520453)) (node (lf 91277957943850287122137102) (lf 105560632983576) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51133264076869) (lf 1004400584578973734) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303956283609) (lf 8707745989688981749780) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3422724115) (lf 819750800632234030) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 95668786823214) (lf 1515577) (lf 1515577)) (node (lf 6241869909) (lf 122607895019576) (lf 6241869909) (lf 6241869909)) (node (lf 2105567) (lf 990885382684377130) (lf 2105567) (lf 2105567))) (node (node (lf 1286173) (lf 119859854393428) (lf 1286173) (lf 1286173)) (node (lf 96716463925156082222497824) (lf 927841586313281590) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040911015) (lf 1004423677276291154) (lf 16040911015) (lf 16040911015)) (node (lf 3326247) (lf 134148203872304) (lf 3326247) (lf 3326247))) (node (node (lf 1368227) (lf 837748701165731856) (lf 1368227) (lf 1368227)) (node (lf 8634058124478159274122) (lf 1004400582565707784) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896979) (lf 1098955282677366796) (lf 7986896979) (lf 7986896979)) (node (lf 3318163) (lf 1062958370958917692) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 8117459212916736180292) (lf 1335429)) (node (lf 128105521160359) (lf 963849492611383312) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028331806791) (lf 1004393985764278284) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104933028069) (lf 8117540246923703418892) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731940491) (lf 13086916632) (lf 9731940491) (lf 9731940491)) (node (lf 1466419) (lf 1135043453861691416) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713690646) (lf 891817740988891178) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980599027) (lf 9003001981259928535060) (lf 16980599027) (lf 16980599027))) (node (node (lf 5704491029) (lf 107214598209590) (lf 5704491029) (lf 5704491029)) (node (lf 136352328261800) (lf 1135012670488936512) (lf 136352328261800) (lf 136352328261800)) (node (lf 8657805393) (lf 122609640030268) (lf 8657805393) (lf 8657805393)) (node (lf 1056881) (lf 1062947375842476080) (lf 1056881) (lf 1056881))) (node (node (lf 8117288054694580748428) (lf 92368640606224) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 21743837250) (lf 1116998268757901376) (lf 21743837250) (lf 21743837250)) (node (lf 8255266891) (lf 7748299118475156291592) (lf 8255266891) (lf 8255266891)) (node (lf 3522875) (lf 945853783786094642) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 9002920943954426413126) (lf 13221666949)) (node (lf 837765199679471754) (lf 1134992876326060056) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7583965201) (lf 1044957718492545036) (lf 7583965201) (lf 7583965201)) (node (lf 16712130743) (lf 972858889278455828) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892722831) (lf 864780749122306076) (lf 13892722831) (lf 13892722831)) (node (lf 958515) (lf 819740899725983772) (lf 958515) (lf 958515)) (node (lf 66526426882073) (lf 122608834625584) (lf 66526426882073) (lf 66526426882073)) (node (lf 68726792364093) (lf 882796790993616934) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642887) (lf 981891933633462330) (lf 14429642887) (lf 14429642887)) (node (lf 4362575931) (lf 136350717116528) (lf 4362575931) (lf 4362575931)) (node (lf 1925351) (lf 1062957277017636932) (lf 1925351) (lf 1925351)) (node (lf 3260681) (lf 5369200688) (lf 3260681) (lf 3260681))) (node (node (lf 1319055) (lf 7895909104260166680592) (lf 1319055) (lf 1319055)) (node (lf 15637995717) (lf 9298140911126400680014) (lf 15637995717) (lf 15637995717)) (node (lf 16980484331) (lf 1062924286098374664) (lf 16980484331) (lf 16980484331)) (node (lf 3211591) (lf 945857082320977976) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7305658333200028598407) (lf 783715955024183312) (lf 9003002015344788996178) (lf 7305658333200028598407)) (node (lf 892977) (lf 1116988373152940056) (lf 892977) (lf 892977)) (node (lf 1089990970752647314) (lf 1004411578487455764) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643749955258445950943288) (lf 882786895388966932) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 82209907356971112272592904) (lf 102265857007674) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93696104730989123407757334) (lf 981870486714220572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765561280206010400794) (lf 122607492366386) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1139548161054703836) (lf 1044928579018031146) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3959660571) (lf 1135014321366990912) (lf 3959660571) (lf 3959660571)) (node (lf 1024061) (lf 95665028497454) (lf 1024061) (lf 1024061)) (node (lf 16443547845) (lf 1004423676739420234) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 1062958370958917680) (lf 3391773) (lf 3391773))) (node (node (lf 4362346525) (lf 7895990169053459496976) (lf 4362346525) (lf 4362346525)) (node (lf 58829174300683) (lf 1135043453861691504) (lf 58829174300683) (lf 58829174300683)) (node (lf 62129722695761) (lf 765688905688498188) (lf 62129722695761) (lf 62129722695761)) (node (lf 3424597) (lf 9003002001051137835064) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2885787659) (lf 1116982327450206224) (lf 2885787659) (lf 2885787659)) (node (lf 855780147877691534) (lf 981897974504865816) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972254741) (lf 1004410480183771174) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641107641) (lf 9002902902068126203924) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10134659219) (lf 878307492130979886) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 100066833104950) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294557) (lf 1004418177973239864) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056415) (lf 8707746001783609655338) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569877) (lf 981902379597906006) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268019740704) (lf 963870383332311094) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9076870068535266164902) (lf 1004423677678944344) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457325) (lf 1098993765584617520) (lf 3457325) (lf 3457325))) (node (node (lf 1324087980348203014) (lf 7896071233846752313360) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 15906611403) (lf 891817738707189768) (lf 15906611403) (lf 15906611403)) (node (lf 16846332147) (lf 882782497342455820) (lf 16846332147) (lf 16846332147)) (node (lf 3473761) (lf 118753162035260) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597575) (lf 3178869) (lf 1098986069003206724) (lf 1597575)) (node (lf 127555698237606) (lf 1116971880479064080) (lf 127555698237606) (lf 127555698237606)) (node (lf 12322920481182758551566) (lf 122604942131212) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 136355885498596) (lf 8707908114877520871436) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10537279629) (lf 10939662360) (lf 10537279629) (lf 10537279629)) (node (lf 133602945163411) (lf 864783497901375516) (lf 133602945163411) (lf 133602945163411)) (node (lf 118211661586583) (lf 1044957720505810986) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 765703199339659302) (lf 16846315739) (lf 16846315739))) (node (node (lf 10470203538) (lf 107214598438966) (lf 10470203538) (lf 10470203538)) (node (lf 67623924949035) (lf 1135020367070330958) (lf 67623924949035) (lf 67623924949035)) (node (lf 1585337443753328672) (lf 122610311200828) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 17249050817) (lf 891813885987192880) (lf 17249050817) (lf 17249050817))) (node (node (lf 990879889489035404) (lf 927820693310210064) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1630279) (lf 981890279399964736) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 765686707470549000) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 1098976173398392882) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617319431) (lf 3539325) (lf 8117513259410799607882) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 105564391079960) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63227757764691) (lf 860278798225293332) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577781943) (lf 1098959680723877908) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 89620667334684) (lf 13892706439) (lf 13892706439)) (node (lf 958521) (lf 8043618171436002656284) (lf 958521) (lf 958521)) (node (lf 8120901657) (lf 12818448432) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672121417788) (lf 1098969576328626214) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 48929945346057) (lf 1116999922454822970) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094124061) (lf 819750795330633774) (lf 4094124061) (lf 4094124061)) (node (lf 1990891) (lf 122608834707526) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 127550328635440) (lf 3375377) (lf 3375377))) (node (node (lf 1269903) (lf 783718703803252752) (lf 1269903) (lf 1269903)) (node (lf 15637995657) (lf 117655261069396) (lf 15637995657) (lf 15637995657)) (node (lf 7584211023) (lf 9002956938666584981512) (lf 7584211023) (lf 7584211023)) (node (lf 3342663) (lf 1062950674377441336) (lf 3342663) (lf 3342663)))) (node (node (node (lf 145136608681990) (lf 837759150552727568) (lf 9003056064037875679324) (lf 145136608681990)) (node (lf 892989) (lf 963870381587218456) (lf 892989) (lf 892989)) (node (lf 64327403610195) (lf 972882532805312532) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955257345633878072) (lf 972858889278554132) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 88520417976457) (lf 13087604820) (lf 88520417976457) (lf 88520417976457)) (node (lf 135802102669491) (lf 963856089681149980) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 972882534818578482) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056879) (lf 9002812842170206535722) (lf 1056879) (lf 1056879))) (node (node (lf 10537361547) (lf 981897981551394894) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 9150548926545760272430) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 1099000918181838922) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 990902974870536240) (lf 3359007) (lf 3359007))) (node (node (lf 270361) (lf 9297942718657935556624) (lf 270361) (lf 270361)) (node (lf 12175328513094792527882) (lf 122609103093823) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 111225898279995991999184976) (lf 8707628891700623392780) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3424599) (lf 107757508788284) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10403029131) (lf 89620666875928) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 119852807913496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045589) (lf 1004418176765280294) (lf 64327672045589) (lf 64327672045589)) (node (lf 136904835801273) (lf 945837291111841812) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013723795) (lf 981891932828155950) (lf 12013723795) (lf 12013723795)) (node (lf 8120705081) (lf 1135007172930797622) (lf 8120705081) (lf 8120705081)) (node (lf 8389369885) (lf 1044940129259290680) (lf 8389369885) (lf 8389369885)) (node (lf 2023615) (lf 8117540263416377835562) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280084) (lf 1135024766928781398) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 140750441922720) (lf 864793388674187322) (lf 140750441922720) (lf 140750441922720)) (node (lf 197920146923622) (lf 1099000919121363032) (lf 197920146923622) (lf 197920146923622)) (node (lf 3309873) (lf 1098997064119550000) (lf 3309873) (lf 3309873))) (node (node (lf 96218610196615) (lf 9298023783451228373008) (lf 96218610196615) (lf 96218610196615)) (node (lf 14832672909) (lf 105012487913480) (lf 14832672909) (lf 14832672909)) (node (lf 16577880243) (lf 945832893065166860) (lf 16577880243) (lf 16577880243)) (node (lf 3162467) (lf 972892974139195452) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 8707809066472044118084) (lf 1335443)) (node (lf 127555698237576) (lf 783712100156669976) (lf 127555698237576) (lf 127555698237576)) (node (lf 1071978770998051014) (lf 1004410478438940684) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147479) (lf 801722100888240148) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154255887) (lf 138549404860440) (lf 3154255887) (lf 3154255887)) (node (lf 1089971177395601554) (lf 1116985077034582044) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002144061472918) (lf 122607492284464) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846119099) (lf 91263492030502) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 864793393975787578) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 136350717116500) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 129757338239036) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 972878680487821360) (lf 3187075) (lf 3187075))) (node (node (lf 221207) (lf 1116971880478343184) (lf 221207) (lf 221207)) (node (lf 12027736550504384708614) (lf 963883575726997582) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250187) (lf 1044909887320358920) (lf 16846250187) (lf 16846250187)) (node (lf 3547567) (lf 8707836078174203740210) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 972892974139195472) (lf 10134560903)) (node (lf 499755) (lf 119858042454040) (lf 499755) (lf 499755)) (node (lf 102158438020455122562727954) (lf 122605479002132) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528440393833) (lf 8560090972305744085012) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 26939175854093) (lf 981891931620196380) (lf 26939175854093) (lf 26939175854093)) (node (lf 958485) (lf 8043645193033766928412) (lf 958485) (lf 958485)) (node (lf 1794139) (lf 122610311200816) (lf 1794139) (lf 1794139)) (node (lf 139105067180253) (lf 1062940778772955174) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 48932092846089) (lf 107215269298240) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723570860061) (lf 864786791604420654) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 1044957722384859206) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 945863679390810160) (lf 3326229) (lf 3326229))) (node (node (lf 1564823) (lf 92368641097744) (lf 1564823) (lf 1564823)) (node (lf 15638143113) (lf 1117012562409111636) (lf 15638143113) (lf 15638143113)) (node (lf 16040943791) (lf 666609716033650700) (lf 16040943791) (lf 16040943791)) (node (lf 3342667) (lf 9002893914660080746552) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9731907719) (lf 878307490117713936) (lf 9731907719) (lf 9731907719)) (node (lf 1433647) (lf 1116994970222805016) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 1062972117538930708) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775456473) (lf 7305793440084505690132) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 87970662170764) (lf 11275624560) (lf 87970662170764) (lf 87970662170764)) (node (lf 9076653869361651925158) (lf 1134992876326748188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 1044957721042681906) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093889000144529899582) (lf 891806189405831210) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 14698111123) (lf 1135020366734786638) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 864791189650931766) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 127558314950736) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 118753162035248) (lf 3490079) (lf 3490079))) (node (node (lf 10805813393) (lf 819734304535265296) (lf 10805813393) (lf 10805813393)) (node (lf 13893197963) (lf 1004384089891045384) (lf 13893197963) (lf 13893197963)) (node (lf 111225898279995991730552880) (lf 972854491231944716) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3359067) (lf 1044942872669356092) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11476885643) (lf 95668450738200) (lf 11476885643) (lf 11476885643)) (node (lf 35737416622097) (lf 117655261069336) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762974726248130400632852) (lf 1098983323579875366) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9187586568371679461560) (lf 1098959680724140052) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14161436819) (lf 1135002774548742190) (lf 14161436819) (lf 14161436819)) (node (lf 136902151184567) (lf 102265856589882) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853149) (lf 1099000916973879352) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 8707908131370195288106) (lf 2105473) (lf 2105473))) (node (node (lf 86322065875085) (lf 1135026965952036954) (lf 86322065875085) (lf 86322065875085)) (node (lf 581699) (lf 981886979388637242) (lf 581699) (lf 581699)) (node (lf 15638257833) (lf 1062977068226936936) (lf 15638257833) (lf 15638257833)) (node (lf 3359031) (lf 1062977062656868400) (lf 3359031) (lf 3359031))) (node (node (lf 100617059360903) (lf 927820695592353808) (lf 100617059360903) (lf 100617059360903)) (node (lf 120959836651660) (lf 1004423672310235144) (lf 120959836651660) (lf 120959836651660)) (node (lf 9224480056519836713138) (lf 1062926485121630220) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3211625) (lf 1062968266563715132) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 1106053) (lf 3285391) (lf 1062977062656868412) (lf 1106053)) (node (lf 8486322021408760414342) (lf 79172354080784) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695823) (lf 1099000913752653832) (lf 1695823) (lf 1695823)) (node (lf 8389566549) (lf 7969939272735994298380) (lf 8389566549) (lf 8389566549))) (node (node (lf 1946296333) (lf 107215269134360) (lf 1946296333) (lf 1946296333)) (node (lf 7583703057) (lf 1135026961187029016) (lf 7583703057) (lf 7583703057)) (node (lf 12618104419557713788998) (lf 860288695306485802) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8389615675) (lf 8117540251321749930004) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946361877) (lf 878307492667850806) (lf 1946361877) (lf 1946361877)) (node (lf 136352328261814) (lf 981890283158061120) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827031) (lf 122609103093820) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 97861903990832) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506840682637) (lf 1135043456478969976) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 963875879145603136) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 6789032397843495747592) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 7969822200036403380274) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 8560280149878373056580) (lf 13221568645)) (node (lf 102816082649227) (lf 981870486713761816) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583965263) (lf 1004421473555382284) (lf 7583965263) (lf 7583965263)) (node (lf 16712130803) (lf 909808493555744788) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956875) (lf 878301993364799516) (lf 9731956875) (lf 9731956875)) (node (lf 499763) (lf 783712102706954268) (lf 499763) (lf 499763)) (node (lf 48934106603545) (lf 107764957872176) (lf 48934106603545) (lf 48934106603545)) (node (lf 68727329366109) (lf 1062940778772693030) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159251) (lf 107214866645050) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078618) (lf 119858042634330) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990885) (lf 1004421477313478724) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 107756703416368) (lf 3178761) (lf 3178761))) (node (node (lf 10551816850932691550222) (lf 7084252365015470014480) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 14430036103) (lf 8043744299713359953998) (lf 14430036103) (lf 14430036103)) (node (lf 7584194667) (lf 8707691939896383438856) (lf 7584194667) (lf 7584194667)) (node (lf 3293509) (lf 882806686598266936) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208417415) (lf 878287698908119056) (lf 8707836095766389784658) (lf 11208417415)) (node (lf 7315218445) (lf 95663149137944) (lf 7315218445) (lf 7315218445)) (node (lf 1089990970954113218) (lf 105013293056020) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528305946681) (lf 7748461254658811691028) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 44531361882121) (lf 95668787241006) (lf 44531361882121) (lf 44531361882121)) (node (lf 93694038668630720082395158) (lf 8043708243428550230044) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398212635) (lf 860288695843356722) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606975724) (lf 93463857463338) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 84628054252200188107210760) (lf 107215269527616) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389140541) (lf 927837186387722286) (lf 8389140541) (lf 8389140541)) (node (lf 15638241477) (lf 122609103142986) (lf 15638241477) (lf 15638241477)) (node (lf 3490073) (lf 108857020432432) (lf 3490073) (lf 3490073))) (node (node (lf 1318945) (lf 7084333429808762830864) (lf 1318945) (lf 1318945)) (node (lf 127557845958792) (lf 1117010363386036310) (lf 127557845958792) (lf 127557845958792)) (node (lf 62129856946281) (lf 9002677717688710758412) (lf 62129856946281) (lf 62129856946281)) (node (lf 3244369) (lf 9002956965054864048184) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11342585993) (lf 981891930814890000) (lf 11342585993) (lf 11342585993)) (node (lf 96218744414351) (lf 1116998268757737496) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672078421) (lf 1004403883113906214) (lf 64327672078421) (lf 64327672078421)) (node (lf 141303956283577) (lf 9002893894868871446548) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5570207763) (lf 878301994572759086) (lf 5570207763) (lf 5570207763)) (node (lf 4362543159) (lf 1116988376374771758) (lf 4362543159) (lf 4362543159)) (node (lf 8389369947) (lf 1004410481391730744) (lf 8389369947) (lf 8389369947)) (node (lf 2105535) (lf 1044928579018129450) (lf 2105535) (lf 2105535))) (node (node (lf 51129505521677) (lf 13087146068) (lf 51129505521677) (lf 51129505521677)) (node (lf 96718788228421268288241712) (lf 9150512902146787754038) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577781959) (lf 1044957723190165586) (lf 16577781959) (lf 16577781959)) (node (lf 3375405) (lf 972892974139195440) (lf 3375405) (lf 3375405))) (node (node (lf 1400995) (lf 837748703044780048) (lf 1400995) (lf 1400995)) (node (lf 14832722117) (lf 1004403881100640264) (lf 14832722117) (lf 14832722117)) (node (lf 8255332435) (lf 828739301277106188) (lf 8255332435) (lf 8255332435)) (node (lf 3375457) (lf 1098987168514752572) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 9002902928456405270596) (lf 1597573)) (node (lf 128104447402121) (lf 9150548910053085855760) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523106831) (lf 860280996711710732) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135043461982863588) (lf 8560262104693537964044) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537246859) (lf 117658683621400) (lf 10537246859) (lf 10537246859)) (node (lf 3959873587) (lf 783718704608559132) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 1004418177033715754) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599019) (lf 8707908119275567382548) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981046451145187346) (lf 963877534855512118) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1531963) (lf 113260972638286) (lf 1531963) (lf 1531963)) (node (lf 6241787937) (lf 118760074313788) (lf 6241787937) (lf 6241787937)) (node (lf 8657969217) (lf 1098976173398310960) (lf 8657969217) (lf 8657969217))) (node (node (lf 990879889489084564) (lf 783705503086870544) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 178126521409602) (lf 1135012667535818816) (lf 178126521409602) (lf 178126521409602)) (node (lf 7181262891) (lf 8117233999950018412552) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 972875381952970802) (lf 3350935) (lf 3350935)))) (node (node (node (lf 882786900221427845) (lf 3416479) (lf 9002956972751445442630) (lf 882786900221427845)) (node (lf 1053944579064422562) (lf 95668786282520) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1513271052884099088) (lf 1062972117002059788) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577880279) (lf 990873288056373268) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 878307490923020316) (lf 11745222795) (lf 11745222795)) (node (lf 7852154901) (lf 819740901605031964) (lf 7852154901) (lf 7852154901)) (node (lf 8120901717) (lf 111063492804656) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658419804) (lf 972868784883204134) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429905047) (lf 102265521045562) (lf 14429905047) (lf 14429905047)) (node (lf 4362575931) (lf 138549740404848) (lf 4362575931) (lf 4362575931)) (node (lf 1990887) (lf 1062972120760156228) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 115454224334896) (lf 3293449) (lf 3293449))) (node (node (lf 1564833) (lf 8043483056850111528976) (lf 1564833) (lf 1564833)) (node (lf 13356277897) (lf 1117005965339525198) (lf 13356277897) (lf 13356277897)) (node (lf 16980484325) (lf 1098953083654209544) (lf 16980484325) (lf 16980484325)) (node (lf 3227975) (lf 972878680487854136) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 878297594512916496) (lf 9003056058540317540434) (lf 1122313)) (node (lf 4094042125) (lf 864791188308672536) (lf 4094042125) (lf 4094042125)) (node (lf 8929206034056095482002) (lf 1004413777510744084) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950812216) (lf 909808493555843092) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 82209907429036952849072140) (lf 105564391891008) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93696104730988573316399126) (lf 85769423847452) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765696388745191374874) (lf 882810542271004722) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1153060609204256988) (lf 1062942977795948586) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 6107144219) (lf 113262784577614) (lf 6107144219) (lf 6107144219)) (node (lf 8389107741) (lf 1116988373153251374) (lf 8389107741) (lf 8389107741)) (node (lf 1892455) (lf 1044957722653294666) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 1098987168514752560) (lf 3440925) (lf 3440925))) (node (node (lf 270365) (lf 8043564121643404345360) (lf 270365) (lf 270365)) (node (lf 58829979607051) (lf 122605479125012) (lf 58829979607051) (lf 58829979607051)) (node (lf 62129722695729) (lf 6789167508031340363788) (lf 62129722695729) (lf 62129722695729)) (node (lf 3490133) (lf 8707908139066776682552) (lf 3490133) (lf 3490133)))) (node (node (node (lf 5033271307) (lf 1116999919636250640) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664260774) (lf 113257214492696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610133) (lf 1004411579695415334) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303956185305) (lf 7748542319452104507412) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10403094675) (lf 927848737299611694) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023607) (lf 963870387090407478) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 972882535221231672) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 8707755008982864412714) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569869) (lf 117658683834454) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115624272032) (lf 981884781841825846) (lf 106115624272032) (lf 106115624272032)) (node (lf 1908841) (lf 1044957723592818776) (lf 1908841) (lf 1908841)) (node (lf 3506477) (lf 990910671452045360) (lf 3506477) (lf 3506477))) (node (node (lf 1324114368627269638) (lf 8043645186436697161744) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 14832722061) (lf 1004411577682149384) (lf 14832722061) (lf 14832722061)) (node (lf 16443662547) (lf 891789696731414540) (lf 16443662547) (lf 16443662547)) (node (lf 3490145) (lf 120952453726268) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 7969939303522319876164) (lf 1204363)) (node (lf 127554691580040) (lf 1134986279256981520) (lf 127554691580040) (lf 127554691580040)) (node (lf 12322920481182758518798) (lf 1004400582834143244) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 138554908754148) (lf 747678905225494548) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10537246853) (lf 13087146008) (lf 10537246853) (lf 10537246853)) (node (lf 133603213598867) (lf 927833892684677148) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571270) (lf 1062954526829281322) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315707) (lf 765703200144965670) (lf 16846315707) (lf 16846315707))) (node (node (lf 10000416900) (lf 1116999922186387510) (lf 10000416900) (lf 10000416900)) (node (lf 94905178124558541550665770) (lf 117659019165780) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1585337443753263136) (lf 127556167467068) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 17249018049) (lf 909828284765110320) (lf 17249018049) (lf 17249018049))) (node (node (lf 270363) (lf 79170474541072) (lf 270363) (lf 270363)) (node (lf 56630687948871) (lf 9298140903429819285568) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726059) (lf 828737101985349640) (lf 15906726059) (lf 15906726059)) (node (lf 3473729) (lf 9002893911361545863218) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 9002956974950468698186) (lf 4764803079)) (node (lf 401451) (lf 113260972589080) (lf 401451) (lf 401451)) (node (lf 47834460741651) (lf 1004393986301149204) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577650871) (lf 801722101559345172) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892968591) (lf 107212853379100) (lf 13892968591) (lf 13892968591)) (node (lf 499733) (lf 9297996768450533867548) (lf 499733) (lf 499733)) (node (lf 12691900403601495457816) (lf 14965932080) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 114852675792886373586534460) (lf 7748524314949199642662) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 31337759285257) (lf 1135009371618508858) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107771) (lf 819750797209681966) (lf 8389107771) (lf 8389107771)) (node (lf 1925315) (lf 1004418178912763974) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 129749620326448) (lf 3457297) (lf 3457297))) (node (node (lf 1564827) (lf 819747500822282256) (lf 1564827) (lf 1564827)) (node (lf 15638143173) (lf 1117010363385823316) (lf 15638143173) (lf 15638143173)) (node (lf 7584210991) (lf 8707836055084459556872) (lf 7584210991) (lf 7584210991)) (node (lf 3162443) (lf 1098979471933276216) (lf 3162443) (lf 3162443)))) (node (node (node (lf 145137145552902) (lf 878304191582781456) (lf 145137145552902) (lf 145137145552902)) (node (lf 892941) (lf 100063074762776) (lf 892941) (lf 892941)) (node (lf 48933972369429) (lf 1004421474092253204) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775554793) (lf 990873288056471572) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 720655664502898824) (lf 117659019796566) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107859607) (lf 981870488190664732) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139083) (lf 1004421476105519154) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056831) (lf 828755793951522858) (lf 1056831) (lf 1056831))) (node (node (lf 12550643867) (lf 113260637323342) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 1116988373153480750) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 122609640030288) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 1062960569982206000) (lf 3408159) (lf 3408159))) (node (node (lf 4362346513) (lf 7084369458605781860368) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519691862294538) (lf 14965932095) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 111225898279995991999184944) (lf 828739301008605196) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3490135) (lf 945863679390810172) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11476770955) (lf 107212852920344) (lf 11476770955) (lf 11476770955)) (node (lf 4362477615) (lf 7516880920) (lf 4362477615) (lf 4362477615)) (node (lf 64327135043605) (lf 1004421475300212774) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445854497302812360920) (lf 972858889278717972) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14161207443) (lf 95668451278894) (lf 14161207443) (lf 14161207443)) (node (lf 8120639513) (lf 864793394311331898) (lf 8120639513) (lf 8120639513)) (node (lf 68725718556701) (lf 1044957721445335096) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958111) (lf 8560262121186212380714) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280076) (lf 119857707090010) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231119008) (lf 8043645209526441345082) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 197920146980969) (lf 1044957723861254236) (lf 197920146980969) (lf 197920146980969)) (node (lf 3326257) (lf 1044956066809086000) (lf 3326257) (lf 3326257))) (node (node (lf 127005338443943) (lf 927820693713305616) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906414733) (lf 122604673957896) (lf 15906414733) (lf 15906414733)) (node (lf 16846315731) (lf 972854491232043020) (lf 16846315731) (lf 16846315731)) (node (lf 3195235) (lf 1062964968028782652) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597587) (lf 3424633) (lf 9002956971651933814852) (lf 1597587)) (node (lf 1400875) (lf 819740897712504856) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 1004411577950584844) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147447) (lf 828743699055116308) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301739535) (lf 138551552344088) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376418857106) (lf 1134999475544096796) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798001593970114710) (lf 105015708942384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 891803990382477350) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691192343) (lf 878307492936286266) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 138549740404820) (lf 138001260109995) (lf 138001260109995)) (node (lf 843843) (lf 134155384815676) (lf 843843) (lf 843843)) (node (lf 3195139) (lf 990893079265738800) (lf 3195139) (lf 3195139))) (node (node (lf 221199) (lf 1134986279256260624) (lf 221199) (lf 221199)) (node (lf 14430101703) (lf 981897974504915022) (lf 14430101703) (lf 14430101703)) (node (lf 16846250155) (lf 1062924286098276360) (lf 16846250155) (lf 16846250155)) (node (lf 3178821) (lf 9002983983354093436978) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 1044953867785797712) (lf 11208302727)) (node (lf 352269) (lf 11275206680) (lf 352269) (lf 352269)) (node (lf 133605361377491) (lf 860285395295158292) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440295481) (lf 9002812830075578630164) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 44531361898509) (lf 89620667564060) (lf 44531361898509) (lf 44531361898509)) (node (lf 11363716799950966112276) (lf 864776897878818844) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 51133398278219) (lf 129755190755376) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719085) (lf 8117540261217354580006) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84626873552489231146975240) (lf 963877535526600768) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 532541) (lf 7896071250339426730030) (lf 532541) (lf 532541)) (node (lf 1597603) (lf 1062972120894373958) (lf 1597603) (lf 1597603)) (node (lf 3375385) (lf 972885277557686320) (lf 3375385) (lf 3375385))) (node (node (lf 1826967) (lf 92368641327120) (lf 1826967) (lf 1826967)) (node (lf 127557845958852) (lf 1135026961187029076) (lf 127557845958852) (lf 127557845958852)) (node (lf 16040911055) (lf 7748299120674179547148) (lf 16040911055) (lf 16040911055)) (node (lf 3359055) (lf 1044936275599687736) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11342520455) (lf 927831143100301328) (lf 11342520455) (lf 11342520455)) (node (lf 26941189349415) (lf 927847081589604376) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158341) (lf 1099000914557960212) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775456441) (lf 7748515297854340235284) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 87970662170760) (lf 13087604848) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653869361651925142) (lf 864786797241565230) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 1062972119552196658) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 909820588183748650) (lf 2105595) (lf 2105595))) (node (node (lf 12550627467) (lf 1135020368882270286) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 864791191529979958) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 129757338239056) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 120952453726256) (lf 3522847) (lf 3522847))) (node (node (lf 12953329821) (lf 9150404794865009737744) (lf 12953329821) (lf 12953329821)) (node (lf 15772377291) (lf 1004393985495842824) (lf 15772377291) (lf 15772377291)) (node (lf 111225898279994892218925104) (lf 990868890009862156) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3391835) (lf 1062957271447273532) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13624369291) (lf 107214061027352) (lf 13624369291) (lf 13624369291)) (node (lf 62126769446959) (lf 1117010363385823256) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 1099000915765919782) (lf 1761367) (lf 1761367)) (node (lf 9445854497302006923448) (lf 7969939277134040809492) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7748434236364146507923) (lf 1135014320159031342) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297257) (lf 1116994973444538426) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103053766813) (lf 107764957872188) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067577) (lf 828760191729549360) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230805) (lf 136350381572208) (lf 121506572230805) (lf 121506572230805)) (node (lf 614467) (lf 1116994970223247418) (lf 614467) (lf 614467)) (node (lf 16712016101) (lf 1062977070374420584) (lf 16712016101) (lf 16712016101)) (node (lf 3424567) (lf 1099005860212703280) (lf 3424567) (lf 3424567))) (node (node (lf 127005875364007) (lf 9150512881256066826256) (lf 127005875364007) (lf 127005875364007)) (node (lf 129755929673868) (lf 1044957718224109576) (lf 129755929673868) (lf 129755929673868)) (node (lf 2007157) (lf 1098955282677465100) (lf 2007157) (lf 2007157)) (node (lf 3228009) (lf 1098997064119550012) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 1138821) (lf 3375473) (lf 1099005860212703292) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1116971880478834704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523139655) (lf 860268902083624972) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936103172250681428) (lf 8117513225325939146764) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1206980094371930122) (lf 113262784528408) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 62126769446929) (lf 136347495825432) (lf 62126769446929) (lf 62126769446929)) (node (lf 12617969311018801217558) (lf 882810541734133802) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 8255266907) (lf 8707836061681529323540) (lf 8255266907) (lf 8255266907))) (node (node (lf 46731190542357) (lf 927841589735833654) (lf 46731190542357) (lf 46731190542357)) (node (lf 136351858475176) (lf 105564391473216) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827023) (lf 14965932092) (lf 1827023) (lf 1827023)) (node (lf 1056889) (lf 972875381952888880) (lf 1056889) (lf 1056889))) (node (node (lf 121506572181645) (lf 1135043458626453624) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 981890277923520576) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 630578718649188360) (lf 7315742795) (lf 7315742795)) (node (lf 3440955) (lf 9002839868166017318962) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 9003002007648207601732) (lf 10000375941)) (node (lf 129204361715851) (lf 85769423388696) (lf 129204361715851) (lf 129204361715851)) (node (lf 5436465169) (lf 1004423672578670604) (lf 5436465169) (lf 5436465169)) (node (lf 16712130791) (lf 81369229557780) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956871) (lf 837759151358033948) (lf 9731956871) (lf 9731956871)) (node (lf 4094058517) (lf 783712104586002460) (lf 4094058517) (lf 4094058517)) (node (lf 8120901719) (lf 122608700391472) (lf 8120901719) (lf 8120901719)) (node (lf 68727329366077) (lf 1098969576328527910) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642899) (lf 963877535123947578) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998013082) (lf 1117012565630582874) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876163) (lf 1004423676336767044) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 108856349261872) (lf 3211529) (lf 3211529))) (node (node (lf 1319067) (lf 7600761199080276983824) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 963883577471844430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389533805) (lf 882780298319200264) (lf 8389533805) (lf 8389533805)) (node (lf 3342661) (lf 891813885987225656) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355901063) (lf 92369916657680) (lf 9002984000946279481426) (lf 13355901063)) (node (lf 499761) (lf 963865983540641816) (lf 499761) (lf 499761)) (node (lf 981902380672499858) (lf 122605479100436) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66527500640313) (lf 8707691946493453205524) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 44533509398541) (lf 100066833752118) (lf 44533509398541) (lf 44533509398541)) (node (lf 93696104730989123407855654) (lf 927827292662120476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 67626072694859) (lf 1004403883919212594) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606975708) (lf 972870983906361386) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 84628054252200188107194376) (lf 1116999922857476160) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723839311901) (lf 963865983540953134) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443613413) (lf 1004418179181199434) (lf 16443613413) (lf 16443613413)) (node (lf 3522841) (lf 972886377069330480) (lf 3522841) (lf 3522841))) (node (node (lf 2214830105) (lf 7600842263873569800208) (lf 2214830105) (lf 2214830105)) (node (lf 127557845942408) (lf 1135024762163953750) (lf 127557845942408) (lf 127557845942408)) (node (lf 62129856913489) (lf 747674507984289804) (lf 62129856913489) (lf 62129856913489)) (node (lf 3162451) (lf 8707836081472738623544) (lf 3162451) (lf 3162451)))) (node (node (node (lf 756683911430455428) (lf 89619862257680) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384971431) (lf 113255335444504) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133264076821) (lf 105014501015590) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905641238745) (lf 7748524305053594992660) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5570256915) (lf 837765199141748782) (lf 5570256915) (lf 5570256915)) (node (lf 3825655833) (lf 864791195288076342) (lf 3825655833) (lf 3825655833)) (node (lf 6241869853) (lf 1004411580903374904) (lf 6241869853) (lf 6241869853)) (node (lf 2056439) (lf 1062942977796046890) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 136352529055828) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788228421268288241696) (lf 100063075008566) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 1062972121699680338) (lf 16577781927) (lf 16577781927)) (node (lf 3391789) (lf 990907372917112880) (lf 3391789) (lf 3391789))) (node (node (lf 1466531) (lf 7600923328666862616592) (lf 1466531) (lf 1466531)) (node (lf 15906463941) (lf 105012487749640) (lf 15906463941) (lf 15906463941)) (node (lf 7718199347) (lf 7969822179145682452492) (lf 7718199347) (lf 7718199347)) (node (lf 3408225) (lf 972888576092618812) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 8117477227315245695044) (lf 1138823)) (node (lf 128105521160329) (lf 981863891120898064) (lf 128105521160329) (lf 128105521160329)) (node (lf 12322920481182758551622) (lf 1004396184787566604) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1135043461982863588) (lf 8707836057283482812428) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 86321394720901) (lf 117660831105048) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816619585683) (lf 819747501627588636) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748119) (lf 1004421475568648234) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599003) (lf 9003056024455457079316) (lf 16980599003) (lf 16980599003))) (node (node (lf 85771907383428) (lf 981891933365026870) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064487979) (lf 113260972867662) (lf 33539064487979) (lf 33539064487979)) (node (lf 1585337443753328720) (lf 122610042732604) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 1056833) (lf 101159096746032) (lf 1056833) (lf 1056833))) (node (node (lf 990879889489084556) (lf 819734300642705424) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1876165) (lf 963875880890449984) (lf 1876165) (lf 1876165)) (node (lf 16040960235) (lf 8707529810309797806088) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 990889780730888242) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3441021) (lf 8560262136579375169606) (lf 1105927)) (node (lf 1053937981793255562) (lf 100066832859160) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 1098983321835044876) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 1044916484390125588) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 927831143905607708) (lf 13892706443) (lf 13892706443)) (node (lf 499769) (lf 7084387479601361141788) (lf 499769) (lf 499769)) (node (lf 5973385241) (lf 122609103093808) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658419772) (lf 990883183661121574) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 963870385950048390) (lf 107214866874426) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311931) (lf 1135043456814514296) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892547) (lf 1099000917779185732) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 118753161871408) (lf 3326217) (lf 3326217))) (node (node (lf 1826977) (lf 702640714223419408) (lf 1826977) (lf 1826977)) (node (lf 15638143175) (lf 1135020364117442638) (lf 15638143175) (lf 15638143175)) (node (lf 138554371817700) (lf 1098953083654373384) (lf 138554371817700) (lf 138554371817700)) (node (lf 3260743) (lf 990893079265771576) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13745036271623) (lf 819744752043212816) (lf 9003002018643323879512) (lf 13745036271623)) (node (lf 7315365937) (lf 927841584031383576) (lf 7315365937) (lf 7315365937)) (node (lf 51133264076883) (lf 122605479264276) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643491687329514818043960) (lf 81369229656084) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 82209907429036952849072136) (lf 107215269986368) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101717107957927) (lf 1116978477548601372) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696388745191309338) (lf 1004410480989077554) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1056891) (lf 1098971775351783466) (lf 1056891) (lf 1056891))) (node (node (lf 6107389979) (lf 963883583041880142) (lf 6107389979) (lf 6107389979)) (node (lf 8389107741) (lf 1135002771931168814) (lf 8389107741) (lf 8389107741)) (node (lf 7449944167) (lf 1062972121162809418) (lf 7449944167) (lf 7449944167)) (node (lf 3490077) (lf 111056043720752) (lf 3490077) (lf 3490077))) (node (node (lf 2214797329) (lf 783705507516235792) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519692063694914) (lf 122606687084582) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129722499121) (lf 765688906493804556) (lf 62129722499121) (lf 62129722499121)) (node (lf 3359063) (lf 891820483057057852) (lf 3359063) (lf 3359063)))) (node (node (node (lf 5033517067) (lf 1134996725959720976) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664260750) (lf 1117005965339246616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045637) (lf 1004413778718703654) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956185273) (lf 8117477200926966628372) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013707411) (lf 107214061338670) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 100066833334326) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369941) (lf 1004421476508172344) (lf 8389369941) (lf 8389369941)) (node (lf 2023663) (lf 972870983906623530) (lf 2023663) (lf 2023663))) (node (node (lf 85835946946058649289785356) (lf 117660831318102) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 140750441922744) (lf 1116992771199991862) (lf 140750441922744) (lf 140750441922744)) (node (lf 1621361844068098150) (lf 1062972122102333528) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3359023) (lf 1044953867785797680) (lf 3359023) (lf 3359023))) (node (node (lf 1324114369164140550) (lf 864770300809052176) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 15906463885) (lf 909832137216704520) (lf 15906463885) (lf 15906463885)) (node (lf 16443662515) (lf 909804095509331980) (lf 16443662515) (lf 16443662515)) (node (lf 3514795) (lf 129749620490300) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3309941) (lf 8117513256112264724548) (lf 1335435)) (node (lf 1044936279962468488) (lf 9298275985030361579536) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717255) (lf 1004403881369075724) (lf 131405532717255) (lf 131405532717255)) (node (lf 138555110105316) (lf 6789167512429386874900) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 702640716170477700) (lf 136350381572120) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 837769598262853778) (lf 92369446404124) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8191327264458147414166) (lf 1098983323848310826) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846250203) (lf 8707628905994274553894) (lf 16846250203) (lf 16846250203))) (node (node (lf 85771907383428) (lf 1135007172595253302) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550665754) (lf 119858042454100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585337443484827680) (lf 127558314950716) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 141304157634752) (lf 101160438923312) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 270359) (lf 963849490866044944) (lf 270359) (lf 270359)) (node (lf 47834057990151) (lf 1116998268758130752) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 74770817613832) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 1098976173398556722) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 9002983996548232970314) (lf 4765048839)) (node (lf 4094042155) (lf 11274977304) (lf 4094042155) (lf 4094042155)) (node (lf 50033618214931) (lf 860280997248581652) (lf 50033618214931) (lf 50033618214931)) (node (lf 9150697582724241866934) (lf 801722102901522452) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7600842263877932630150) (lf 963877533110681628) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 958525) (lf 7600923335263932383260) (lf 958525) (lf 958525)) (node (lf 16711885015) (lf 122609640030256) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245805) (lf 7969885243834116915238) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 48929945329673) (lf 1135014320964337722) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094124061) (lf 837765193840148526) (lf 4094124061) (lf 4094124061)) (node (lf 1925283) (lf 1004421477447696454) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 134148203708464) (lf 3490065) (lf 3490065))) (node (node (lf 1826971) (lf 864783497096069136) (lf 1826971) (lf 1826971)) (node (lf 14564237449) (lf 1135024762163740756) (lf 14564237449) (lf 14564237449)) (node (lf 7449731119) (lf 9003001974662858768392) (lf 7449731119) (lf 7449731119)) (node (lf 3195211) (lf 7748515317645549535288) (lf 3195211) (lf 3195211)))) (node (node (node (lf 145137145610249) (lf 864780748316999696) (lf 145137145610249) (lf 145137145610249)) (node (lf 7315365901) (lf 1116992771199516696) (lf 7315365901) (lf 7315365901)) (node (lf 51132995625029) (lf 1004423673115541524) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775554777) (lf 1062930883168141332) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 720655664502898824) (lf 117660831776854) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669479) (lf 9298140883638609985564) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 1004423675128807474) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 8707691958588081111082) (lf 1007735) (lf 1007735))) (node (node (lf 14698127515) (lf 113262784806990) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 1135002771931398190) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 122610042732624) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 1098989367538040880) (lf 3440927) (lf 3440927))) (node (node (lf 270353) (lf 7600878292670588829712) (lf 270353) (lf 270353)) (node (lf 14698537163) (lf 127558314950719) (lf 14698537163) (lf 14698537163)) (node (lf 111225344864161882050265136) (lf 76969840869388) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3539287) (lf 972885277557686332) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13624254603) (lf 11275624472) (lf 13624254603) (lf 13624254603)) (node (lf 3288719377) (lf 136347495596056) (lf 3288719377) (lf 3288719377)) (node (lf 102762974726248130400632900) (lf 1004423674323501094) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445854497302812360888) (lf 1044916484390387732) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013756563) (lf 107214061568046) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023577) (lf 927843789094633530) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839492372788973043740) (lf 1062972119954849848) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1958079) (lf 8707836073776157229098) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663780156267462668) (lf 119859854573658) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1597507) (lf 864793390553235514) (lf 1597507) (lf 1597507)) (node (lf 16712016103) (lf 1062972122370768988) (lf 16712016103) (lf 16712016103)) (node (lf 3375413) (lf 1062970465587003440) (lf 3375413) (lf 3375413))) (node (node (lf 100616656707719) (lf 7896134284241535614992) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906611341) (lf 1004418174752014344) (lf 15906611341) (lf 15906611341)) (node (lf 16846315699) (lf 990868890009960460) (lf 16846315699) (lf 16846315699)) (node (lf 3309923) (lf 1098993765584617532) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 8117540277710028996676) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 864776894657298456) (lf 3959808043) (lf 3959808043)) (node (lf 1071978770998050958) (lf 1004413776973873164) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986896951) (lf 81367887380500) (lf 7986896951) (lf 7986896951))) (node (node (lf 5301723147) (lf 107213659275292) (lf 5301723147) (lf 5301723147)) (node (lf 8929061901273685835922) (lf 6715398554930970476572) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777753) (lf 122607894986800) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 91264834207782) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 927843788759089210) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109979) (lf 981902377785966678) (lf 138001260109979) (lf 138001260109979)) (node (lf 1594336947366314050) (lf 1004411581708681284) (lf 1594336947366314050) (lf 1594336947366314050)) (node (lf 3219847) (lf 1044936275599491120) (lf 3219847) (lf 3219847))) (node (node (lf 188431) (lf 756690508969115664) (lf 188431) (lf 188431)) (node (lf 15503843527) (lf 113257214541902) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 1098953083654111240) (lf 15772246187) (lf 15772246187)) (node (lf 3195205) (lf 9003001997752602951730) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355786375) (lf 89619861536784) (lf 1062968266563715152) (lf 13355786375)) (node (lf 892971) (lf 136350717116440) (lf 892971) (lf 892971)) (node (lf 120410953375891) (lf 1004400583371014164) (lf 120410953375891) (lf 120410953375891)) (node (lf 70926621122665) (lf 828743699323617300) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 26939175854089) (lf 107212853608476) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499191) (lf 9150449837458353291292) (lf 1499191) (lf 1499191)) (node (lf 67626206978131) (lf 129757338239024) (lf 67626206978131) (lf 67626206978131)) (node (lf 141304224653533) (lf 8560262118987189125158) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 84628054144109948558278664) (lf 981890282822516800) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 4362575901) (lf 864786793483468846) (lf 4362575901) (lf 4362575901)) (node (lf 8929278100447367282850) (lf 1098987168514752575) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408153) (lf 990899676335603760) (lf 3408153) (lf 3408153))) (node (node (lf 1564815) (lf 1116985076229275664) (lf 1564815) (lf 1564815)) (node (lf 118760544960648) (lf 136347495825492) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040911023) (lf 7969660049559096819724) (lf 16040911023) (lf 16040911023)) (node (lf 3457359) (lf 1062950674377605176) (lf 3457359) (lf 3457359)))) (node (node (node (lf 92918464454789) (lf 927848735286345744) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026049810471) (lf 105558753935384) (lf 61026049810471) (lf 61026049810471)) (node (lf 46734814781461) (lf 122606686961702) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775325369) (lf 7969876226739257507860) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 87970662154376) (lf 136352529449080) (lf 87970662154376) (lf 87970662154376)) (node (lf 9076653869361651826838) (lf 927837192024866862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 1099000916571226162) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 93463857561642) (lf 2105591) (lf 2105591))) (node (node (lf 14698111115) (lf 117660831105108) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 9150449851752004452406) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 134155384815696) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 127550328799280) (lf 3162407) (lf 3162407))) (node (node (lf 12953329809) (lf 9297978747454954586128) (lf 12953329809) (lf 12953329809)) (node (lf 14698504331) (lf 860280996443275272) (lf 14698504331) (lf 14698504331)) (node (lf 1990771) (lf 1044912086343614476) (lf 1990771) (lf 1990771)) (node (lf 3490139) (lf 1098986069003108412) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13624500363) (lf 107214597963800) (lf 13624500363) (lf 13624500363)) (node (lf 62125695688721) (lf 1135024762163740696) (lf 62125695688721) (lf 62125695688721)) (node (lf 48934106587207) (lf 105014769352746) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854496202495295672) (lf 8117513229723985657876) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1220629) (lf 837769597188259894) (lf 1220629) (lf 1220629)) (node (lf 136902151184553) (lf 927847087629516864) (lf 136902151184553) (lf 136902151184553)) (node (lf 16980353181) (lf 122608700391484) (lf 16980353181) (lf 16980353181)) (node (lf 8658067569) (lf 97860561813552) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572230797) (lf 136352529055856) (lf 121506572230797) (lf 121506572230797)) (node (lf 680003) (lf 927847081992372288) (lf 680003) (lf 680003)) (node (lf 15638241449) (lf 1099005865245966440) (lf 15638241449) (lf 15638241449)) (node (lf 3506487) (lf 1099008059235991600) (lf 3506487) (lf 3506487))) (node (node (lf 6715398561535624495238) (lf 9298086833846011674640) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129757137682572) (lf 1062954524547579912) (lf 129757137682572) (lf 129757137682572)) (node (lf 68727597867093) (lf 8707745985290935238668) (lf 68727597867093) (lf 68727597867093)) (node (lf 3309929) (lf 1044956066809086012) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 1204357) (lf 3408241) (lf 1099008059235991612) (lf 1204357)) (node (lf 101716168335497) (lf 1134986279256752144) (lf 101716168335497) (lf 101716168335497)) (node (lf 61028331806795) (lf 1004384090159480844) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104933028083) (lf 9002956940865608237068) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86321394720907) (lf 10939432984) (lf 86321394720907) (lf 86321394720907)) (node (lf 11216124835161333678096) (lf 138546787516440) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12618104419557713788950) (lf 1004410480452206634) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8255135803) (lf 9002983966861419020308) (lf 8255135803) (lf 8255135803))) (node (node (lf 5704458261) (lf 927848737836482614) (lf 5704458261) (lf 5704458261)) (node (lf 1116998273120780456) (lf 1116998271979421760) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6241853521) (lf 115461539381308) (lf 6241853521) (lf 6241853521)) (node (lf 8658034753) (lf 1044932977064558640) (lf 8658034753) (lf 8658034753))) (node (node (lf 720662262378037388) (lf 702640708586242064) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 105560633147456) (lf 1613893) (lf 1613893)) (node (lf 7449960523) (lf 666607514862911496) (lf 7449960523) (lf 7449960523)) (node (lf 3506491) (lf 97861904072754) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 9003056050843736145988) (lf 13221601413)) (node (lf 129205167022219) (lf 1116978477548142616) (lf 129205167022219) (lf 129205167022219)) (node (lf 62127843434513) (lf 1044940126306500620) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130775) (lf 945837291111579668) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745239183) (lf 878304192388087836) (lf 11745239183) (lf 11745239183)) (node (lf 417813) (lf 7084369465202851627036) (lf 417813) (lf 417813)) (node (lf 5973401625) (lf 108864469516336) (lf 5973401625) (lf 5973401625)) (node (lf 68727329235005) (lf 8707691956389057855526) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159239) (lf 981886984287633466) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 1135026964140097626) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 1044957722250641476) (lf 1876131) (lf 1876131)) (node (lf 3227913) (lf 111055640952880) (lf 3227913) (lf 3227913))) (node (node (lf 1319063) (lf 702640712344371216) (lf 1319063) (lf 1319063)) (node (lf 14564253893) (lf 981897975981359182) (lf 14564253893) (lf 14564253893)) (node (lf 1639378441600868458) (lf 74772159889416) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3162439) (lf 101160438956088) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13356032135) (lf 107213659176976) (lf 8560280157574954451026) (lf 13356032135)) (node (lf 401421) (lf 95665028186136) (lf 401421) (lf 401421)) (node (lf 1089988771729391762) (lf 1004410478975811604) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955258445950943320) (lf 9002839851673342902292) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 44533509398537) (lf 107214598897718) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730989123407855638) (lf 963856087936303132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 50033349713947) (lf 105015306321970) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606910172) (lf 990885382684278826) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1269787) (lf 1135012670153392192) (lf 1269787) (lf 1269787)) (node (lf 499741) (lf 981880382318870574) (lf 499741) (lf 499741)) (node (lf 15906676933) (lf 1004421477716131914) (lf 15906676933) (lf 15906676933)) (node (lf 3375389) (lf 990900775847247920) (lf 3375389) (lf 3375389))) (node (node (lf 2214830097) (lf 783705505637187600) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 1135026961187209306) (lf 1663051) (lf 1663051)) (node (lf 62129856913457) (lf 8707610877302113878028) (lf 62129856913457) (lf 62129856913457)) (node (lf 3277139) (lf 9002983986652628320312) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1812045835) (lf 107212048302096) (lf 1812045835) (lf 1812045835)) (node (lf 131403384971407) (lf 963883575726948376) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610181) (lf 122606687060006) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641238713) (lf 8117459186528457113620) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5570453523) (lf 864786796906020910) (lf 5570453523) (lf 5570453523)) (node (lf 8120639543) (lf 927841590071377974) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605909) (lf 1004413779926663224) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056431) (lf 1098971775351881770) (lf 2056431) (lf 2056431))) (node (node (lf 51129237020685) (lf 138551552344148) (lf 51129237020685) (lf 51129237020685)) (node (lf 96718788228421268288176160) (lf 1116992771199762486) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15503777959) (lf 1099000918718709842) (lf 15503777959) (lf 15503777959)) (node (lf 3440941) (lf 1062964968028782640) (lf 3440941) (lf 3440941))) (node (node (lf 1368103) (lf 864770298930003984) (lf 1368103) (lf 1368103)) (node (lf 13624713357) (lf 122604673794056) (lf 13624713357) (lf 13624713357)) (node (lf 16577896691) (lf 8707691942095406694412) (lf 16577896691) (lf 16577896691)) (node (lf 3440993) (lf 1062960569982206012) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 9002920942854914785348) (lf 1204359)) (node (lf 101166412513416) (lf 9298140877041540218896) (lf 101166412513416) (lf 101166412513416)) (node (lf 12322785372643846045710) (lf 105012756086796) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 138555110105330) (lf 9003001976861882023948) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 9731940485) (lf 119859854393368) (lf 9731940485) (lf 9731940485)) (node (lf 133603213631667) (lf 837761900137103388) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441649815) (lf 1044940128319766570) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980598971) (lf 9003074038853966594068) (lf 16980598971) (lf 16980598971))) (node (node (lf 85771907383428) (lf 100066497790006) (lf 85771907383428) (lf 85771907383428)) (node (lf 32439015923739) (lf 1117005968560816206) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585317652275527712) (lf 120959097602108) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 17249050873) (lf 882806686598234160) (lf 17249050873) (lf 17249050873))) (node (node (lf 990878240020267148) (lf 864770297587499024) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613957) (lf 9150548936441364922432) (lf 1613957) (lf 1613957)) (node (lf 16846266603) (lf 765686706665242632) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 1062947375842558002) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543577607) (lf 3506557) (lf 9003002008747719229510) (lf 1543577607)) (node (lf 1053944578863022218) (lf 102265856147480) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033618231379) (lf 1099000914021089292) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781975) (lf 1062930883168043028) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 927848736091652124) (lf 11745222791) (lf 11745222791)) (node (lf 466965) (lf 837755298235498524) (lf 466965) (lf 466965)) (node (lf 66526426865689) (lf 5369225264) (lf 66526426865689) (lf 66526426865689)) (node (lf 114852675792889672658288700) (lf 1062940778772791334) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 48929945346069) (lf 1116994973108994106) (lf 48929945346069) (lf 48929945346069)) (node (lf 499771) (lf 7084369475098456277038) (lf 499771) (lf 499771)) (node (lf 1892515) (lf 1004413780866187334) (lf 1892515) (lf 1892515)) (node (lf 3326221) (lf 120952453562416) (lf 3326221) (lf 3326221))) (node (node (lf 1269911) (lf 9150287701274697891856) (lf 1269911) (lf 1269911)) (node (lf 14564253833) (lf 981902372551442516) (lf 14564253833) (lf 14564253833)) (node (lf 1957999) (lf 8117513223126915891208) (lf 1957999) (lf 1957999)) (node (lf 3293511) (lf 1044936275599523896) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188963496839159814) (lf 878301992559493136) (lf 8707908156658962727000) (lf 1188963496839159814)) (node (lf 499725) (lf 100061195714584) (lf 499725) (lf 499725)) (node (lf 48933972369477) (lf 1004418175557320724) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445145505848) (lf 945837291111677972) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 79724190736521) (lf 11275624532) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957911) (lf 1134992876326518812) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 1004411580500721714) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056887) (lf 801734196187250730) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 981897979403911246) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 963865985285799982) (lf 532543) (lf 532543)) (node (lf 7986815079) (lf 1098989367538040895) (lf 7986815079) (lf 7986815079)) (node (lf 3522845) (lf 972888576092618800) (lf 3522845) (lf 3522845))) (node (node (lf 4362346521) (lf 9150368766067990708240) (lf 4362346521) (lf 4362346521)) (node (lf 12175256455500754599946) (lf 122608834625599) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129454063665) (lf 765688907835981836) (lf 62129454063665) (lf 62129454063665)) (node (lf 3408215) (lf 909834881834975292) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9597722763) (lf 1135014318145765392) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664227982) (lf 117653516222488) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995510293) (lf 122606687223846) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956054201) (lf 9002920916466635718676) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161191059) (lf 963877534318641198) (lf 14161191059) (lf 14161191059)) (node (lf 4362543129) (lf 1116992774421282870) (lf 4362543129) (lf 4362543129)) (node (lf 6241820701) (lf 1004423675531460664) (lf 6241820701) (lf 6241820701)) (node (lf 2023647) (lf 1062942977796210730) (lf 2023647) (lf 2023647))) (node (node (lf 85837127537679366701088780) (lf 1117010366271782998) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1153027620231119008) (lf 1135007169977909302) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 197919610052710) (lf 1098997069152944216) (lf 197919610052710) (lf 197919610052710)) (node (lf 3178801) (lf 1062968266563715120) (lf 3178801) (lf 3178801))) (node (node (lf 100617059377319) (lf 9150449830861283524624) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906611397) (lf 1004413776705437704) (lf 15906611397) (lf 15906611397)) (node (lf 16577880275) (lf 76971183144972) (lf 16577880275) (lf 16577880275)) (node (lf 3539297) (lf 134148203872316) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 8560235113882099269700) (lf 1597579)) (node (lf 1044936279962468488) (lf 92369445945368) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 113813078204559) (lf 122604942229516) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 9002776801278559600660) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 136352529055768) (lf 1171471) (lf 1171471)) (node (lf 1089973376620322978) (lf 92369446633500) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798002144061571222) (lf 105015306240048) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250171) (lf 828753594659766310) (lf 16846250171) (lf 16846250171))) (node (node (lf 10470203524) (lf 1135014320695902262) (lf 10470203524) (lf 10470203524)) (node (lf 94905178124558541550600218) (lf 11275206740) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 129755190755388) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 945857082320945200) (lf 3162371) (lf 3162371))) (node (node (lf 270351) (lf 79172353589264) (lf 270351) (lf 270351)) (node (lf 12027736546106338197510) (lf 1135012667536048192) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943787) (lf 990866690986606600) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 9002956961756329164850) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 3408255) (lf 9003002010946742485066) (lf 9597689991)) (node (lf 7315267627) (lf 117659019165720) (lf 7315267627) (lf 7315267627)) (node (lf 102158438002440724053245970) (lf 105013292957716) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2039929) (lf 7969795161945964691476) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 981874339434151964) (lf 1187857) (lf 1187857)) (node (lf 7852236821) (lf 864776895999770652) (lf 7852236821) (lf 7852236821)) (node (lf 16644776150) (lf 122610042732592) (lf 16644776150) (lf 16644776150)) (node (lf 139105067245789) (lf 8117459196424061763622) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 48932092846101) (lf 927848738507571264) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107771) (lf 837765195719196718) (lf 8389107771) (lf 8389107771)) (node (lf 1990851) (lf 1004423676470984774) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 107757508788272) (lf 3522833) (lf 3522833))) (node (node (lf 1237135) (lf 927833891879370768) (lf 1237135) (lf 1237135)) (node (lf 15637979273) (lf 119854284357716) (lf 15637979273) (lf 15637979273)) (node (lf 16040943823) (lf 666609713886167052) (lf 16040943823) (lf 16040943823)) (node (lf 3244363) (lf 8117450199120411656248) (lf 3244363) (lf 3244363)))) (node (node (node (lf 92918464454791) (lf 864770297789153296) (lf 92918464454791) (lf 92918464454791)) (node (lf 11068532865974057385996) (lf 102260219002904) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 64327672045651) (lf 1044957719029415956) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554745) (lf 1098959680723976212) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 79724123619464) (lf 119859855032410) (lf 79724123619464) (lf 79724123619464)) (node (lf 7010591510958326464662) (lf 1116978477548830748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191345281055680184474) (lf 1044940128856637490) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 882798990016872490) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 1117005970372755534) (lf 12550627475) (lf 12550627475)) (node (lf 1581247) (lf 7600923349557583544374) (lf 1581247) (lf 1581247)) (node (lf 16040927463) (lf 122610311200848) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 115454224498736) (lf 3473695) (lf 3473695))) (node (node (lf 532513) (lf 819734302656217104) (lf 532513) (lf 532513)) (node (lf 15772278987) (lf 1004379691844468744) (lf 15772278987) (lf 15772278987)) (node (lf 111225898279995991998988336) (lf 76971183046668) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3277145) (lf 990899676335603772) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11476787339) (lf 13087604760) (lf 11476787339) (lf 11476787339)) (node (lf 7583703087) (lf 138546787287064) (lf 7583703087) (lf 7583703087)) (node (lf 102762089264516544363790356) (lf 1062972118746890278) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445854497302812229816) (lf 1062930883168305172) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14161240211) (lf 1116999921649516590) (lf 14161240211) (lf 14161240211)) (node (lf 106115288719529) (lf 102265856360506) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353243) (lf 1098983324787834936) (lf 16980353243) (lf 16980353243)) (node (lf 9445859000902036996286) (lf 9003001993354556440618) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663781805736230924) (lf 1117012567442522202) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 565315) (lf 9298023806540972556346) (lf 565315) (lf 565315)) (node (lf 136904835915945) (lf 1099000919389798492) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424565) (lf 1098999263142838320) (lf 3424565) (lf 3424565))) (node (node (lf 127005875314855) (lf 8043708236831480463376) (lf 127005875314855) (lf 127005875314855)) (node (lf 129757137682628) (lf 1004421473286946824) (lf 129757137682628) (lf 129757137682628)) (node (lf 16309182643) (lf 1044912086343712780) (lf 16309182643) (lf 16309182643)) (node (lf 3178857) (lf 990910671452045372) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 9463472261) (lf 3506553) (lf 8707836088069808390212) (lf 9463472261)) (node (lf 3154468875) (lf 927827290380009496) (lf 3154468875) (lf 3154468875)) (node (lf 1071978770998018190) (lf 122604942393356) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986798647) (lf 882786895388868628) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301723143) (lf 783715955829489692) (lf 5301723143) (lf 5301723143)) (node (lf 466995) (lf 7084333436405832597532) (lf 466995) (lf 466995)) (node (lf 5973401685) (lf 12818284592) (lf 5973401685) (lf 5973401685)) (node (lf 68727732084829) (lf 972868784883105830) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3691175955) (lf 927848738104918074) (lf 3691175955) (lf 3691175955)) (node (lf 855786745484361882) (lf 117659019378774) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892581) (lf 122608700489796) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 1062950674377408560) (lf 3285391) (lf 3285391))) (node (node (lf 516119) (lf 6420169578360718196752) (lf 516119) (lf 516119)) (node (lf 13893165191) (lf 1117005965339295822) (lf 13893165191) (lf 13893165191)) (node (lf 9224444023324234301610) (lf 8707664918298619166728) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227973) (lf 9003056040948131495986) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208351879) (lf 107212047581200) (lf 1098997064119550032) (lf 11208351879)) (node (lf 4093992973) (lf 138549740404760) (lf 4093992973) (lf 4093992973)) (node (lf 133605092909203) (lf 860288693830090772) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306077785) (lf 7231952420594004721684) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 18143082815497) (lf 1116999920441557020) (lf 18143082815497) (lf 18143082815497)) (node (lf 30239992635415) (lf 9298023790048298139676) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278171) (lf 134153237332016) (lf 51133398278171) (lf 51133398278171)) (node (lf 139104664527069) (lf 828755793683021866) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 84628054252200188107210772) (lf 981891934036115520) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389140541) (lf 9150449847353957941294) (lf 8389140541) (lf 8389140541)) (node (lf 15906709733) (lf 1098987173548294214) (lf 15906709733) (lf 15906709733)) (node (lf 3424537) (lf 1062957271447273520) (lf 3424537) (lf 3424537))) (node (node (lf 1826959) (lf 1134999474738790416) (lf 1826959) (lf 1826959)) (node (lf 127556637982856) (lf 138546787516500) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040714415) (lf 8117234002149041668108) (lf 16040714415) (lf 16040714415)) (node (lf 3490127) (lf 7969939296925250109496) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9731907717) (lf 107212048072720) (lf 9731907717) (lf 9731907717)) (node (lf 91277957943850287122169870) (lf 963875879145439256) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135158293) (lf 860285396503117862) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283625) (lf 8117450179329202356244) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1204243) (lf 138551552704636) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 95668786593838) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 105015708975160) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 972870983906459690) (lf 2105583) (lf 2105583))) (node (node (lf 14698373275) (lf 119857706909780) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 7896134305132256542774) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 1004421478253002834) (lf 16040911047) (lf 16040911047)) (node (lf 3309863) (lf 129749620490288) (lf 3309863) (lf 3309863))) (node (node (lf 105563922071696) (lf 7084387473004291375120) (lf 105563922071696) (lf 105563922071696)) (node (lf 15772246155) (lf 105012487651336) (lf 15772246155) (lf 15772246155)) (node (lf 7852679251) (lf 1062926485121531916) (lf 7852679251) (lf 7852679251)) (node (lf 3244381) (lf 972886377069330492) (lf 3244381) (lf 3244381)))) (node (node (node (lf 7453250302387237781643) (lf 102265520603160) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362477585) (lf 119854284357656) (lf 4362477585) (lf 4362477585)) (node (lf 65426781003847) (lf 122606955397162) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 8707809040083765051412) (lf 2056315) (lf 2056315))) (node (node (lf 46730922074131) (lf 878304194132918326) (lf 46730922074131) (lf 46730922074131)) (node (lf 105565532897448) (lf 105564391243840) (lf 105565532897448) (lf 105565532897448)) (node (lf 138553297944732) (lf 108864469516348) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056893) (lf 882803388063301680) (lf 1056893) (lf 1056893))) (node (node (lf 88521223348365) (lf 138549404860528) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 927847083871420480) (lf 1614019) (lf 1614019)) (node (lf 16712016041) (lf 1099005867393450088) (lf 16712016041) (lf 16712016041)) (node (lf 3522871) (lf 828760191998033970) (lf 3522871) (lf 3522871))) (node (node (lf 8486322024707362447522) (lf 963849490866536464) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1062970471896088716) (lf 1062972116733624328) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8389599349) (lf 972854491232206860) (lf 8389599349) (lf 8389599349)) (node (lf 3342697) (lf 1062970465587003452) (lf 3342697) (lf 3342697)))))))
set_option maxRecDepth 524288 in
private def p35733 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x136e28084daa2630e048b4511f870a447a887c1e3221d14ee29d9130a303076c87c50ab8a0642aa85cc1e5217142be1ad90aea2ff1504306517d812243ea8bdc0db007e08028bcc13f22ef1f9c39fc81d0e7d09b60fe82030ac209b23a9c753034545d6295860ca2e700a408647d38fda1f4a3bdc81d0ef545c60a98186902b1e8c40a516f822245b60ed8370a2d700fc8b38200a2d3011c2b383a4a2cf02bc055801c87170ddc1c551658a5a004410051638e1a14428b0ce2b1e5e05946ed515fa2be114423584671cb5457e8af845f08b639728afce7b08e6404a8aec68d09f61b12223c385088d456e1a084ef2265456622f9014a2af1c148a8842f0fb21f6c41a882b0fc61f3c8808195090d455638284ab09de45240e587ef02e21d3e3cc874ea2a705c412a816ea267075c8995151829a1a1c8a7c42f0995453634783208c8f1c14880864722971f9c40dc81d103545260e584ef0a21451e8a38a3105d628b28a3c2f505da2b928a2c87705ea23328a1c55d0b01450601d802100c944fe731902108a6406a89ece89204a1174824513b8dba1b9436044478bee111a89cc5030c5e0e8424c513798b6359c22e8d2c9feb395c7fa845d1fb944d67a08e3108ba3da2223c0f9088d44ce386851121861852898c52d0022080a191c359064544be01d8064a25b03bc224512b8016004403251298aca4482893c00f00c9449628184b6a2471b7c2c686c6a24300ec101511f8a02140c22145658aca158437b511d84fa2cfa88dc38501de111a88cc68f06450dbe388836ea22f0e1422350978aa200cc2b880530fc31ff4395c7e10e5540467a58f55080a3d82805d00b201e101480841ff83c215740ff476da12e1db288ac1d909fa4442192c3590649444e1ac868f064944460a9818ca21f167403e822ea21b1bec2ff86ae84df0d74137510b86ae076c1b5510984d6441e2de85b90a79360e6c18d930186374a6c1c0c5018e360a882c6e50db619ea6d8c3590bd217b419047a38fc21e8a39cc78b0e7136be6d7847108b236c26d7cdaf08be36d2843c567210d440e0848170a20312ac28850ff8e221b1a87ec5b306aa09f404c825ea1f7029c06c50f98e220dc21b3c6ff069e075c1a18366a1ef16cc2d285d6a1eb1c041b250f38e1210a428950f183ba0dc21c4c377071143be86c870f0ded43b61c085050a060e9206ec65b0cda1bda06bc0dd0352035a875c0a901a943a607c844a858f0d4c16347258e4a1e7285fc34f217d439e1c0804101660e92864c3810a0a432463750e5859a421a871c49f094e29da870c01d21160a4416d50df8a06423400e814f0381437641a876ca1b71f943a4c82b0e91428625890a0a1b31a2c344853ca1af077486ac0a701b508060f08200a10f0784843437386ae1c4c17c8372a1a70d5c1b950d18a82199c2c050cf8d1a13ec36350cd8702077406d804101520e92865c1dd01b9426e28280b3213510761c0826f083a432602383a4a18f075c85f90c58a26430e3ca87eb8fda1faa860c1dd01b542fe0eb8368a17b0094408801ca1771a1c0a68314a17317dc07c8298a16f029c0ee80d29f8f179c29e81918c4a18420c7c18f034a0642412c555006a0e62392c8250e493eae7e382b51f5519f63cd87f7071618042b846798cfa1b7433c50b58f9a20d439d50b38e321e6a858c09502f205fc0e04801902e2002857c63302560b6a3d9c7b310461e6a856c5f50d320a6a855c6330256125a854c1cb034614443a888350fc5429e329865f0ded42963a187ed103d428e0d481a704de1bb416e50a186a6046c30d82c90c9e1de441a8818822f1a3426c4111822e001c088466b80e6025232cc6590cd61bda84fc8110219427629e85c10bd21bda408c0eb01d207023aec8110eb9426e2df841ca1330d7413646cb8a0a16fc21046c98d921b6c365507d83ca41f23b0c50508391c8639087608f5f1f843d75097906a20123d3c8230f651c6638c87a6a12b1e9c408c8230fed1ed63d487b48f8f1fdc40885188e3f1c7c3e347f98aa20e5a38ec71d0ff114662b885190c091ea638e87a884d30d74134509390461d72848c0ef0229423e3f4873390161cca846c12502520072845c127024600721b8c35706e14226346815509b1421e0238202a10b076c1b841a18342066c34183170d621e0441a88268c2b0d3c1b3405d81da0a6202bc05700ba0072307c6150a46183a577d08505e20b8c5775085960e0b9c5725083a106421417982e7149542168418b5d05ca298a841c2f105c60bbc52a50819ba237241298eca9ba3092412382331ba129ee25684ab093e29ea5b9c33b20fe0cbc2708b72a0ff0cbc5b84fcb8b9e17347e5507d81da17b414c507b834e06bc0c65079835206c40c6507788da11547e15075859a0c0a833c1e10a560a3c1024f859f0a41d48335061a0c20ab414f8f86a0eb0ac414f8f909f0b0ab47c25069855a41a2839c6e30db6054c1915071a0be41be4a1885904fa23a282fd05f11ea09e4433506d85523bf2833cf8520cd41ae076801d0a6e0a6a7c2c2b505463e12834c2b51e41419e7bf82a91f65419683285cd0b923cc2832cf330b9e400a831c2ef05e2225a830cf8105463e9a82fc27b050a212a82ec03f0086070282dc27b050a273a82cc0250229415e22784611cf9415612a824d04823722829c1d706c9) (ReplayFast.packedGroup 6 0x79c2b58216a4b7091c6f15259812243aa8abc02122ae007292bcffb1ca211cc7ea5255a2ae0192929d18b0a2149461ea83f8a49f06c406d524d868248ea925c73f0f220da2924c59d0ec1491e2a08610a37f1a348df5245873e106a8bbc1cb095a04148bb9148a33f075c8cf52438a4214c430851d3845a08a42ce91d2a483443c1fb523f820a05ba91ec7db0fc948ee30a817324731d343ca52378136032a89fc5b1013644fa91ac7cd0fc61452919c1f9051a0072918c087245f023486f52038292480a916c14f02a20072915c1570381480e19c9202a453077487c522782aa06323abc7330ead489640285d6a447054c88952218a2a45de8bb8144a43f152430852138b6602643f187e921ba1ccc40490fd2426032a90ec6dd0dca1b1a90dc21d1d81486631586f68be317c437b52178b6a097a90ac1db2221484e12185d6a4231e54907c7eb0a2948362cd8230a41702642d9913ea4130d143808614a40f13c437f8512822f045c85c9118a40b0524901c683062d48062c9822a9b9f091c6e751ff8e0247f630a86b123f7204c3c751f9843a0c5a8fbc09123a147d60aa91bea32f465c2eb51f38a2a45dc0a1518d8e12463487951f1878e10428f5c08323d547be0f38212a3db09a413785b9045d471e28191c6a3d70a0c04c821d019643f486e8730a3d30d948ca8142a3cf422c16e51e589e2468a8f1c69909b9478603190d6a347072c2148283010643cc8d187e903361ccc06551df824212228eec429050a467a8edcdcf0466375a8d5c6152356032a8ecc69302ae0a4c19351d7844609a28eac80f0bad474e0af84da8ea71d243a948318e9e20c28e8c06301ad473e05480daa39b00ec10051cb81b20fb43b04e91847a3a428e4d18d0a25471e31986f6a38b157410051c382aa136a8e0c1b101a9133634084cca37f0f5426d51a38396468a8d7c09103b246ba8dec3d5213546ee04880d883431a0c35881a1104e437412f51b987aa46de0af869909b51b461cd841a8bb70e6c20f86ed093117562ed86d10ba946d60e58512a36707248d8c70b0c2946be05480d8a35b0d74282909b0dee0f5c2f3853ca3571cd43ca51a9814e42628d3c7690f2546963868614a34743cc8d0d0db02e5467e38690c50c29467601b8064a33720242ec51998d1a136a407c797101d465e8c88514a32b1d0c3ca514f82961a048a751938a2646463f5880ca31f16fc84c42618b6a09823fac8130fe94636358918b90261f928c4d0f3230f423c06651858fe21f8a8c1c71b0fc545ae0ed90d2a2af00dc01c81c0a28b14fc2c0514383461fca89fc0cb0bae1cdc4075129803e0254884c00d00c9440629f9142a1ef0e6c24c50f581360332870c6ff09e21442864c45b1c3d431e40485d6a16303e42fb829a883b0d7420e50a3804a42c2850c35b21c109b60f0826ca0d718648ab46478956191a829c35d221120ee0f09128907307848b54837a2be44fa41ac705220120ce37e90f690570d3c863482985da4282411c1e520d520760ed917c902f451446e480b869e43d23fcc50321911fb60d590a28fbb0de43fc4369869e0da212fc35504bd0e661bc839885930d4c164426186aa09821e8c37b07a10b2e1a982ca858b0d4c16242c386a60b0a189c35106251e661a7905286cb0d3c1b24363869e0d8a1b0c34f06c110de1be8436872f0de41cb47558f321d523cbc7990f2d1e263cc87888eff1e643bf47458f321d1239bc7990e6d068e3f681a28f971fb43e5474d8fda1d323dfc7ed0f7d1e2e3f687dc8e6b1fb439a47438fda1d0a3b9c78b0ee51cbe3c5872e8e5b1e2c3964809901620223dec80b0f791da640587688f9320743e44777903a1dda3e8c81d0fa1204e41588288fb720ac3ed478390561e0a3b2c82b0ec91fc641a87f08e3720d438d47d9906a1f623e6c8350f991eee41a87ba8f0320d43c04779906a1de2401c80310251f5e40187d68fbf205c3ef47c3902e1f0a3dbc8170f6d1d6e411875a8e2f208c38b47c590461f1236cc83b0db11fd641b86d88fe720e436c47f190661b6228ec7f30a391d6e3f8851c8eb31fd428e41a38eb2068a3abc75703451d563ad81a28ea31d540d1471b8ea2068a000c71b00011c5e38b8000862b0d4418a431786a20c5a1e7c37b079d0f4e1bd83d2879b0dec1e6443986fa10e282bc46920ad458e0eb9162a29b0d648a641178a02045a1b7c35706dd448e3739122a2430784890511986b2446288ac091222944b61c2912ca1cb159c87250f383aa43ca8b4c70d217d43a60ee90faa17717dc87450ad83ca42b2844c351217520961bc882489f713ec844426b86ba09aa138c35d04e1108628284208453078c114422d83c608b2115c1e30455135628084d487c30e0c1f0405d83ca017220dc505083510662828418883f141420f42d986b60b6216ec35b05b90b7e1ad82de88870e14221432786b20c9a190c35906410c7e1ac831e84070784101420583c20812117c1e3045d0a560f282948533079414c444b870a112a222c385088907f60f081fc8937140c24d44998a06126224bc503092d0b5e1ad82d685b70d6c16d508586b2421214ec1e505390a5e0f282968537079414d423183c608c21d2c381074911261c284488927140c24944958a0612521b6c35706d90dae1ab836a89bb140426e44d98a02136226bc50109ad)) (q (ReplayFast.packedGroup 6 0x2fa45ee823d17fa0fb45f68bf100da162c20283d0984f30c46898c2703fe4cfc9a48c89060208f49a34cf198624d4c6514c939862344c605823d1925335e1f983e70b3e324a647c405072d309e0ff8c31184e1eb4678829f19ad309e0ff8c31267e309c6478d7926770fcc1df51a584e64692647c1ff186208f46474c2783fe309c0ff8c310476323e6898c8e99ef09d413f8b3c987f15442b747b58f6a0f420ffccf718620d6c1ae81ff041230fa649cc311a26324c6518cbb18fa0fcc661c23b181d324e6188d13048e08cc9a98c0b07e6324a61fd34f267630fc1538cc2a6770abc99d53578bd6445a67bc35b18620d742ae8cf6a6ab17ac29e53538466344c642533b853e4d3c61d533387161c940284d7d8b2608c2641c2331a26320a69fc7af0eb1335e9a78cd69a270d641ad835d04564cec1144d0f86b20d6c076829c9a0f429409f4cff850a09f459c4ccb8066014a600c5310c190c069a7830119960a8c67d4be58bd6446a180d35526a60a8c14f83010a8a30045f24cf7840a337e001800f02252f9699f8d1319fe337c9998d0b0f5a2f949a4838b089e184c2f58d0698034cfc35f8d1319fe337c68793331a1611841c5934917ca1eb6103931a86034cfc69f8d7d19ee15441808207180200cc3d68388a6a74d3c9a95355a69e0aa49a9cc9704663194640430186b60d5c1805351806604cc029534f86b20d6c1ae934d852e0a54295800f04091bae03982308b3f1bac1ac86f506b60d749a585290b3e08140068228a6970d641ae8249047a08ac63e53498aa200cc1ad83570f4a1e74396871d00a215bc2b8829f050618dc1818c9aa68f0a8c68b534586b20d74907c59d00fa08c23d6c35b06ae1e943ce872d0e3a014c2b882f30c6e0c0c67b477da41e1df238fc71f0f59282e50584a71331068e05081a2a6871ea40005341931a0bac4c7533f86b60d7499ec567008e081299dc529001a081299cc5eb0c154cde5ca82ed16b54cd61ac835d265131961ac835d2401317e2f68296986330c462f82a318c94cce1ad83570cd20c0a998c7a307114cbe0c29058a65b1afc307532b8bd61afc309532980e608a2993c55100660e62992c5510ae14c8e010932181de044a98ec3b718f30ed433d4c3186b20d6c14b92910bda30c415c8c7886034c74180531f8bd644b298ec6e306b61bc41ab82ff0ce94c6e1ad835d263300ec0fe52978b664a5a97ac4a925e94c5e19f880aa62b0d4434187f0a6271de43c6531183c60784135530f887e126a2f8c5f50be14c3634186b0a4e715ac2e5927307814a1e27186810dfe072c903834b250d4a560ea809b252a1452985c09103b20632984c619023a1c140e8813f0e761d0c3e6881f0912193c1c893078ad60efa982c15f0d321362944c6ff25114c0e05180a500394c0631882dea5ff1bfc2718512a46f07542129236a5fb077497dc2fd25d54be613791ed0dbe4212902c34d043a481297bc4f102e54bd608e8619090d4bce3bd87848cfb1d6c33e52f1947e169451d52ef89e22c6a976d18b0d654bae38990d2a17b01cc0f190bca343072c0a584e52342144296cc2ed25b14ba6176811b0c360b22973c25304923772972c2530492374a6f3c2471bcd38467bc82471c214b8e0b4816b1b793836706825304923762706cf6f048e3832970c5a50d654b7e095849aa3e707448f94a2989c628a296ec1d102854b6e30c864aa5b3046c96952d7829e061a96ac0f701e60702969c70503a212c48f952d1839e0cfc38082ef06c94b3e1ac815303814b360a98324a59705541ed84daa5932a242718a80890b06c41c88417090a10b426b52c789da12b489952c58e12169434084e30d614b0e0f78270a49308b42db92489757024406b49fb93f628442128baa93f710a421189fa902b16fc059841e8c0b0e2440a8604a583375411d8ec0a57f0eac1d48212a4fb048493e52bd87560ea410c52bba5223e128d2c21d06561a1c0a691a5062e1e0e3c1878ea57301cc3b452b7a4c20e2295ac06301b51da62c9822c8ec716cc195821d04ae1d8c3b490dd0f26097c0cb91b0a56708b403b807301b14ac60eb91a4a55f13f436352ad82a64462955c2e313b54aa62f6921ea54f17b430852a583a643f438590dd0f1a0da28e9d27902be474c19252258fe24892847d08f019544fe38481d5227d460e05781f904dd1d5e3ab80ca8e8f007c04a40bd894e04748c18514817305241a881c7017a05b405c80c10ea21cfc09d40bd8e961d1c39f871b017a04ea951c5450c194a8601881eca4ff16fc93f529f84d206dc16f529d82e2066409d529b820607140b852998d021ac294bc27d0bad4a5620887bd8f7a1fa2949c28b21114a2e27681d125154a460768294a51f04ac24c528d89da431a945c4ad25131444943d18b0d5d4a163bf86d8834308740d051c98dfe4722941c3850706135a940c28b1df949fe059826ea4fb1884163527ba136443c8c7527987ba057426d52778c060424744527582b20702939c04b019949c626d81b10ec149be17b90d324cf1b7436f9266a31b20c40b950c78b4a0a0c21486ff21e646343f486d7218d20ce13b8832a4db009404a526b8362136a28ec71d0a3949a62568a04a4cb07bc13582690dda4992933c1ef04de49960db82dca31f02cc8c752638dae1ac2930c57124bf1c743ce525d8096) (q (ReplayFast.packedGroup 6 0x349e28185050aa6154463a91311a6d142628485e094cf164c2d647b9a322175a2f0c08107f114269b1850919e61ee46b48d61086a355c6b48081037e140c0d684ad093e178469b83ab01aa2fe406189948bc3140c282840514cd10d66ab806b06f6140c28284350bc234da21acd57010206fc28181ad0a02141489883ab18ea03545fc803126d2030c0288a010e4610d438b47b9a6c61ee46af8cd98a0e354a3dcc0810a02141425d8d15089a35543dc80c317ee0eac69a840508522e9a3dccd5500d602040df81ad19b203541d58d35080a0f3c27787b90e5e021266cc4ef19b1345625d81bf035a14042828b9b1a2a141c20284251a6a4dfc5004d158a02140c5d78d55094e4e02679cd470a1735242838d428a1302049b181bf0a0606b428283b5074e035468a8bd11a8a35246a18bef1a5e33cc06184bf097a13844f989ff0a12142c204840b08fe12048a14d15810206fc0d683b501aa0e9c9b185051a2a35846ab8a6997f229a469b4d15810206fc0d683b501aa0e9c9b1850519e612ec6a98bf51a66030c20284e113e533ce04081bf035a0ed406a850119e6020c2778a0099e702040df81ad076a03540da85010a0a33640c68ac3084a093c6824cd9835a06d4280818d1355324638e856c98af03b414d4c29a0fa336a4d4c2cd20f910de0e88755086d039e6ac89a91ad6039c2838d7281cf34540738d2707e230a41f782551af52f5623e840517a92fee2588503094e2eca5eac5030a0a12b45cc49a99afe039c69393631ac606fc0d68505076a0e9c5fd8d591a7226a46b983f107c630a406a8d4b14d3030c20289f513e526a60738d271afe0e9c69c8d591a2a4d8c6b186e90dc2137c4d483f307ce35ec3638d4b0d5210149cd49a989be039c6938d591afe0ed45fd8d1526c6358c0df8503035a06d42808c29031a0354061816b135226ac21789a68bc311f42028b9881cf34546bf93631ac6039c2278d6b0a0612dc33482ad19e5131e37081ad06e20bfa073cd7f0a06039c25b866919e60ab468a44378812142436c412f806a15541cb40e7871635ac3cd87c51afe4d8c6b18a6917aa1b8428186ef0a02141425384b117322ebc5d9867b273e2ed42718d73098e32446a5812f18ae4e740738cd90bca10da097c6810dfe129c0e887c506fa038c0978437013a17843aa87ef0db2101c97f539f94d2129c28184b117661f146bf93631ac6039c21b85e519b24e7462b8103158e06b40da84fd03154e766bf85032739039e6bf93631ac6140c07180e718ae33649ced07d05f62c4a9cdc5010a0a2ea425d83e71a954e662818501088a447c007852b21d927d628185010a0a27d421789f6898f131c6a58c91a7120fa41f58c911af6090c6144d7f9afe0ad468a5397823a074425386ff272b45e42885393807a43b29c8c423176d4e3e061840513ed4e3604081ad036a140407e8167031212ec22c8ac8a717140456784e517754e262808505270f01f42ce83e0a70b03b49c1c5ed05354dc606189a694ff003404a4a69a6e24e0c6b18a690a02356404f842f14fd29a6280850514d210bc5325383a23e140c9b28c570bd635fc22382ab19b14e06280849f14e129fe2118a7ea6ff0eac06a409f8a0a29942118a72813b027404f8716a6fb206c327537b89fa04428fdd1fb0d594dce2809372a6f3140c280935ea6ef00a4089537581da044a541c3710605288e51184e509e22a0a9b9ca7109ca288290bc0a1242d4dc66ac936f8a061414533842314f14db62818a6ea6d72f0428953698a0614145cc842513fd466e8cd8368a6cf1c2421490f3178346442ec4ba38a0614042828bc108462e8a8cdd19b0f2530466088245182d4cc699887fca6cb140c2809360a6c717ac88f536181de11129afc3852175306e2818637096d302660d913118114d7637f86b2a6b72b3c9acc4e315914d4e34c815f064947f6380868123f94d3e0f08210a69713b42fe88351453452c3254a239452288a9a4d25f0add4d1e3228570a38306948e04a0b8962282a9a2c03503d54cae34684d481cb08b4294820080cf0df407280670e2d4b7e0aa84dca47701ac91d52a18aa200cc1cb523b8b0a0f42641c55119051c7e21c871f0fb935e6166820299e3154c9504cd7859a0a6203dc07b00fa0c92663c63325bd32561d2803d0789324e2a085eb0cca1842647c1c92475310e07385e5087130de1808c37198e0a9c6214c898d7e32062a28612986f0c0461b4c3b826a014a61bc2a3056630ea61ac545265530c6334860e985b0da4410c797104130162b88bed8ffa1e8c1c547ad81de4162390c7210f49167e1dc82108603167c18087ad0dd630b23d6c59f06020ae4602430186020ae43758cbf04664cd464a430186b20d6c14b8c370a620c041198c348dd70d641ad8c5e8b3f0d641ad929086030d641ae86ea83ff30c468987ad1902167c1198cbb17da07fc1808c308b3f167c9a287ad186208f4640d34f1901167e2d0859f1861320e0198c8e984f1544605c5c90add2ff62a88bdc8f5b2fb43d64bf180a21f842b74bed870e30c45f68cd719251eb661887ad1a262fb46058233181d2fb66188d13048e08ec63e4be98eaa1f5497a4bdd8b9e15ba3d6cc3106b60d745ee803b0f5a0814294934b17d20a7c6414be983fe30c41808cba97bb33c46188d13267e0e243cd87a7184e) (ReplayFast.packedGroup 6 0x31cc5e385510aa606ec28186ef0a0a15ac60482b118f6146c205829f182244c416e907d18c1146e2a88553181204cc2a88553056231ec63985e11ac62f3428d85010a0a4d8c8928beb0c6e1174071838b14ca29c43cd87a50f3a027439c872d0e3a042c0298573029613940178709215117862a88553074e17846048c118aa22f3e1568d008bc317841d385510aa60ae463d86690a9218442f682a7199d18f633484b68bc315442a986e90dc215ac000840b18222f4c9b28bc70bc20fc45f58c7b0d820ad431e4bcd8a0614145e79131179931c66358207007635e2636c79f18c720042d34c59999e44c46304beb8a06141463891311a652f6e281850517d644c45ed4c338a0614148988c669813140c2828ce52262318a33ec67d14d231ec6048c3318f5304633e8a6901ce154c2a88c7b182230ce1548c609823039c2a88c098a06141489882a9199d2f4e2818505181119f600080e70a06141433e85530aa23024073867d0aa629a42a88c7b0816304437481b5064a4a441668bd29823039c2a9855118f630cc5e9467d881603b453480010cfa310c617467d8cfa102c166929100021ba40da8c1106493156103912098233044619cc33257130f6849872297a70ad4633467d97a6102c0768bd101ce000461e8c5501da4de437481b507da0c9414d85dd07e60ad4684837d1a0633f42c5867c98ab3034621c025022530f600092b9182130ce039802501da079437081ad059a01741b88537003a07c417f4c0780e608b25e9c6f3037e09ba534c40b01ce29a45e883f517a6300e67782ad1a212f4e1f983f51a4a4d946b08d27178e35a4227838b0f3a1c7465c8bdd1aad2f460008c1097974d945e38ce9055a34225e3c669224929a60008a691822102c5e380e703761b8428181ad0dde14141dd83c5070244c464a803d0a5e152c5e582df17522f441b883030c6e4ada5e8ccfd054633325e5c0250dd206d40769385003a01cc1924bc7881600046088025224a19a408980ed17532ea414f82ad19912ea667082a3198929a62059365000200a41f283f3183a30845348ba922492ee639687b0975319a460a8113053e03b46094ad9973613b45d44a699846113468a440b8002039c603840b14d231641f98c4707121e7438e8ad918992de6166829695b32f7461c4acd8a02141403a83e094d3092461c49f7992a0eea4fac38924be302a3e3c2ef0f5304fc8ca83648eb3353425d8d648b0f161c56c474f89762de23a2c45518851cbe3a786d88c7b341431e8d108d0b18045df463d8d46115c2e48bbe8c73004c08a45e18a0614142a9855106f5177e00980050225161e2728bc68003091c0009389047631fa000c2470002161c1298cbc8b0f091c65082b519820a8c0338c988a1703b40864509876a0fea25fc405025d0f3e6568081037e140c0d685011a86036406283ce890332443ce447f8042449c08941eb8aa600c40f543cf940628342178a0886f734ec8988c76810b164c11740678bda3222027c1d70e1a0da48619162800302040738503035a06d42828509009e31546258bcb0312316c1bd806b0002311c236838b0f361e943ce90930f4e1cb4397871d00ce1274205847f07a6161c2c483cf189244c41d78c3317b200c404287170ae2014c0f6811f0c72190431e8745027d0f3e62d8c5508fe01ac62d8c55188e11b41c5879b0f4e0f3c2028c4c88ff140c28084bb189e0e1485d8435855230f2205c5030a0a154c2a88c3322623122033cc5b18aa311c23680e70dc21bbc2808c530ce618fc0338bb88003316c07386e10dde000462986730c7e118c0b1cd5900cf139456640018002313c25d8c4d010206fc0d685010a0a0e9c1da8c4917b203549c7400180d60dec2818501223e111429580df001e0ed48768bd918923134202803300021ea4950404f8a1202040df81ad0a02141421a85e126ca013c0b1840b074e0ed406a80671aa634cc5fa8405018627cc27089f680cf142421a85e1009e058c205806708ae357404081bf035a0e9c1da8d4101aa300c21bc405018627d2033c509086a178402784bb02c6102c24e808101ce06fc3708503035a1bbc280850517722ebc5cd867505c229c41da83a703a2047406a813f14021cfc212809b0fce35746988bd30ea214541ca80670d421f1a205d3650dc21bbc28086730816336425d844d1771102e2808d711abe115c5344163886a14242f0804f26ca306c281850102c635c46b3844d1a71058e04080e70c7e357c22b8d14817f10145cd404f809e02fc6a893651a8a115c5e88081037e1b8428181ad0dde140428286731a860e9c1da8d2f17de035406189f3132628044ff840b023a1a1425f847f086d02fe281850b096e351a027ccf326ca35146a885df01ce115c1be80bf0eb21ebc3958d4317a202040df8503035a14041da83a717de035469780c313fe00cc950848108fe102c0278a01097e12f421b40bf8a0614142a9855118da44c4697408582c602fc04247458e8a1b626b5c73b0f9a12226b1c5030a0a154c2a88c69226234726acc5011771130626184c12285352e1238cb698e7140c2828c73226234d269cc4bb094a2eba63dc5030a0a31ec8988d4094d312ec5dc44358a1235dc9b28d611a9202040df81ad0a0a34e46928d57086a35a41da83a701aa29a221ac451086934e6040838707f1)))) (q (q (ReplayFast.packedGroup 6 0x4bd205fc37b035a06d42b580bf0e561d641be8c23000203f408087cb031215ac0008d6902ce14145608d5508462b2a3e5c50507c60fbc6a38d6d13ea35521bec7590e564d8c1bd85050ad61f2c1be8c211ac200041f183ef020235146b28d5313eb10142e48b9c86fb1f2c1bd87590e5615ac23e837d01fa000461283e3183a307c5ea936e86fb15ac1bd872b08fa140c282840b02020df41f78b991762108c6ad85cb19650df62b5840b02021cac3e5838706fa140c5fc813514dd1f2e1bd87590ad61f2c226847d09be140c0d681b513ea2b1c0c480fd0002141c60f49f589ca27d23e5d36319b11d66395936306f60fc43e583e70a0614141f987591aae35846a48d750b92101423e8ba48eb32a4c3ac8cd90a0611f422684bb176217246a14a9399b227d6281850108fa11345d747cb8e560fc41f39363017e0dec28085051a8e35a46af84bb07e635b46aa85c9080a2e9a3d8c02102251cae05f837b072215ac1dd4431854e334a1ccc5ed19ad02fe2b58431017e0e646958a69017e10c41598cfc879f17b43064399886202fc1248ca4817f0dec28287cb00661ec408080bf1526309c2e487fd173a1cac2128050817f1ec43e583b526c602fc1598d04817f040407e837b037e06b40da80bf01aa27d420283cf07c606241f28c2b073235d21e7cc1d1a8a108c1e749f58a36141495089f30e3210a43fb856e817f140428283f107ce0fcc6ba8d4d0eb202fa3d8c37b0f9600cc9b185010a0a15ac0008a6913ea356c61583f107ce35d46a68759080a4a845d387b108521cb402849f58ad600043e589f51527092465949f586f6309c3fb8719254210144fa8c1d271208f460649f587ce092465647cb876a4d8c1bd85010a0a15ac5fa87cb00022f5c1f983f107ce2ffc5fc8bef17e6172420284bb174d1f2e9b183b517ea0dec0808bf313ea2ffc2e487ca93eb0fcc1f783e517ae2fe49c68bee8f972fcc0df81ad0a0a2e74202842517de280c1f380d48bc32c2c2118b1688631784218856b055e00041568c168bc310c45e38c15048e327228ec423152510c6218851d02020e2c3ce871d26c6146c2f08bdd1aa517869b18cb48a3b15ac5e5840a88632f1c21844a18e0a468223ac2a70566332221bcb9d084a280a218c4310a360e2c3ce871d183615c2218c56b020211542058c03004a06142858ba887930614088439982ce4dc21bec2b90566346c15382af06fa0ed46348ce3199a081c166866906090df6159839919fa0abc1598ce102020dec281850526c610c41f883ef06fa11f45d88b9908460f246374431a6c60dec1598101086211f46844431879231d42838c6e8793140c1038b1287330acc686410182020e649b182b3055e0f246908ce308a62f1c69143c9a6c61174684439982020e6415c8d2c8733040407e85030a0211cc89b8385217619f2080c101076a14741f783f1073211ac229837d26c630bc1298d808733308c1298d6c86fb30841298d6482030dec1be83f102022f5c1f7825317fd04061f183870066137c1bc851b020e332c84b87230e5a1c643ff92a1073215bc25086190e060ae415982af0202192c38b881f0f9611d4218875b0792340a1bec51d0bc227d41be845917ea354c019843700a604cc5e38ce8886f1c8c39687190ffe4a8461384051aca0f946a2437d8a3a27d46ab84370e5a1ffc613837c886f2f1c21b49f593ea35dc22f8d6093eb11c422c8d668bc30dfc281850121764d8c2f084710cfb0a9c66e45e19aee0aa466a451d8a3a4d8c2f08d7708d635a22f0c47108ca35c228ec51d0a97119422c8d5e8a3b35842298d68886f33bc9a88bf886fb06fc0d68bf91ac235d41f983e5184a35246ab80d5086d0dee2a586e10dde15ac2f0851d18f609241bd82b906fa19f460486750432190458c437b8a0614141bd451d8a3a17862818505195244c462e451d8ad617842a5837d0a3a29a4281850518c215ac1098c770b962c5a28ecbc70a3a30222f0c2b3179914761568bcc86fb15ac0008bd30816146c281850526ca2fac2f0913117b60df468e8a691a7627d4698437d8ad600045e9840b26ca2fac28285030bc244c41be851b070e0fcc1f38bcf1a7634bc25d8d310b0a2e8c60584310a392f6e63d845708b634dc1f88d1c8bc315ac205936517d631ac5ed8c7b08a2116c2f08c7297b715ac205936517d600045e9851b17b631a45348c7713ea31ba5edcc6b07e231d41d3844d18e52f3e68e8d3707e20fbc5e982531a7517861d38c688a972f3c680856b18d6152c2f082b30815178615182ad0bc226a46044bcf8a0a140c89883ab18d20ebc639856b179e102c234838b0f3a1c74637851b17ba31725e7c5050a0644c42a5856b01fa29a463b824918b9152e37085030dde14142b58c7b0a9644c41d783ab18e619cc634863f08ce2fec53a454b98f60ae4635854b0a5615ac20582a90562178460482cd00b9152e2a585e1186630249c98bce8a97152c14f8c088a974e4c153856b195219f41248d3a8a37152c2a985510a362f6c9c98c590bc20a8c6804c33a72631c228dc5530aa2146c6358c590bc20a8c619451b8a36127402585030a0a15ac630d1310785316662c82b30aa615445e64c598aa2154c2b5800108162f4c608c0ed1885146e2a885530a3631ec15a8bcd986634022f0c5030a0a316228dc5510aa6) (ReplayFast.packedGroup 6 0x400a9f6d3a91fd94fae05b80d11b5200c41c68f9f1fb54ea614093a8a7b71b7c8784193820604ea0bbc091028905d60ba819302ed4f662ff86fd0e961d3440d882f221a1acc36a93da8e5f1cbc6934145a7b24f820a0c145032a05029f4cd310b9e380294ec1c709e232a49ee87e70fca030439f874925394f9e0cc8170a7cb0a2415d53e38dbe45b29f0c2450492091c6fc53df89e232a48c58d2ea7bb13c465490db02ed4f6e2e58648a7b3356c36f837122da069c0d493d91ab61b7c8b693db152e28ec1228249020639529edd3d7048a09241418e55020626229ecc6f50de6428c0128638a7af0a0c4ce53d5a262439c13453d389ba13fa9e8c4a717854f3e9dc8283275d4f3603e83faa7970a0414189e6a7934e849e3c281050627ba9e2c15700ad4f0e1728ae4a78301f41f053bfa74e15ec6c053bd8e0e47a29ddcb5304ea28429dcd3b905e60b9c4c653b993b60b944cc53b7937a0a0c59453b594764ece1798b28a75f4ebc9d8c2f305ce294a9d7cb6d05ca2a129d6c28313714eae4dd8423136d33de67b8281050609dc4e14fbda7560a0413b8fbca7573f2c13982f116a53f2e53082f317293ef670882f314813eee7e58fbd0b963eea9d4c42315f92e462508b90a74f28ec17a8b04a74b010c1015381960a2a5c9c08b2aa74728ec58282e915d9474e290851f21d2474c06c51e9839e47a29ceca7b27394e86508827f17294e7e85882dea73b4b845de539b8072126a9c7ca3b165212a458f5295947612b458b506ba52a0a0c13b89b09ab741ac1408d5aa71b13dc360538189e2473a9b8d37126ff0a0413b8adaa6fb298c2568b88a6f3057c1935371960a09cc570536f808e08029b4c66906111c963928054a443010c910535183de0c0a9a5c0311f3d482e055920aa693154c0f5875d0add484e38381cf24254c4e13f930f884a2dfa97bc11d02362da2973c4ab14054b2e96592e1896212ac53952cb950a12b45de52a583a24a82342c5ff0d094a8630d8c728f7b09fc5bf8b9503aa026c212870508261ef428a5295937609d4570528f932e09d4523528b83a2143c3f3873f027e040c56b925f15554a164ec925f83a2497a93bc27516a62ccc93b8a4699ef33dc4f68273139949de0ea925f8962186c08d870524bd41ae83589baa4eb12ac4c9525f8a2a1f9c926c73f0ef6206c92652598e1214543f3873f027e041c502524d98e204fc155864aa07b1c8c0284e77953e453c59d4e759cee39d281dc28b18e13a2e81d85cb207939de2e785cd1d1539d673b85cb1ce948d637d85ff0c9548ce01d803905bd29fe38281d1096214523d7c00314fd1d7e3af87af104948861698202a37f075c8df5213a5d24c4c1b25211818e4cca905c07304d148260819207a2f214528fac107027d479628a810722f1477609f819902d9034e0db80d2a3a702a42e051cfa2c6430c3cc51bf8e1a48443cc51b38fc201428d5c1dd21a546460198f9ea2a31a1c8c2514f82064c2289fc5210a3e435c8e785c0a26f004c04a511f83de0b7285dc61b0c9d428630d937ca11f186c942506b84fe2c127cfc0510e4a0e2276ec0a704d13a363f485d19012174271cc2f105de2a1271bcb970bfe2e52708c28104ee2cfa6c0cb2905022c1a6bfc2650b8135ee0ec80da987b00c40f58c3d00a135de0ec81869aeb04748f94d738aa635926b4cb2b06862c126b2d34907113586290851f1ac1358e584834d152135861328201001a08b26adc28313691076873841c9ab3074491040bd83a202f26abc1e52465353613e920a9a930a0c9094d3b83a646aa69cc537214131ee3158c7a952713845494c738df631ca69bc425252934c69738e109a5f1bf49704d2b884e44fa693c1cb25ed349637f928a9a3b1a648e9476384f61d8a68ac4f324ed33ce252906a90774c6c41d4cef84ea2112674c467071530ae2ab8c2a911b072c4464bd583aa2f523acc4e50eb10406252810083470d540d14ce5850a4a9266cc34d23c933560ea91dc999f13a48a748298e0a20a260ec12718392f361a08bcc999718ac9874cb589f24b2a656c1c9241132a60e59206994b13dc8df4c9d89f247d23ccc70d0f3113ee28084fa993306940d880d8992309141198edc98ff47b41144c7b8a7214dc846801d0746126263bc3d9015a106a63ac633251d15662ab85590ded31ce255934a98e3186c1634c6f80e601bc84c4c6b8a261ef42094c6987e6035a630c15509b131761f083f698671a446194c59835e069c0c44c3382aa10ec27c84d8985f16541f04c2b8b1a14fc29e4c258dea1bb428181290932307e02081c0983b07d416e4c1b813610942074c0d85660a8c71b4c0b82260622604cc09054e0ae47ca4c099cf20aa471a4c0398063e7c15c8e3898070aa41538e8c97ff17c414d4bfb8a0a02a40e04bf9839e04fa5f7c1e10702159c86c488d89ca1442445c88b111a14f2395c4a50e5525be253896e97d72fac084810314b92fae50e8107156d2f6e14582ba8b6f16dc29e4bd584fa0264214908f21e52f4e0e5870d249920ae386882a979f169437e85d6979b0a048d94bcb8136109c2d88412974f01cc1174ba58e1e19ca5d1c50124e92e660ec92588eb3052c3ac4a93893e454491e850e93eb072c0b847cb83aa109497f4759839605ca395c70525b50df63f7879722d1040638281d1246a)) (q (ReplayFast.packedGroup 6 0x300e60485cf180540ee9ed819a977300cc9938bb900a12cde9de8275166640ec59b53bd93b2278c81dc11b20751d0e2ff86fb0e7a1d0c409881f250b1ab436a864a9da3284c10e828b0bfe3b4293bd2772509372e12382331b954e064d68275154947ce01e841aa29f1b7c37682fd0ce9273e13b8283139d38de13b8283138135a63af81769723046c38192d925ba173c3a1881f2175066e5c8914f147638dc8a78b910336012c0a2853f0a8a1b7c37691f30cea19cc25a82e1093a2c7c386811d1ad247a28ddc1d9237547ce71b914f1ab6066c02c9371014e2e4402581450a7e151437a8d81284e12c49de811d163e47cc54b834127014ef625893bd1ad316ac6b4541f962e45dc54b4e378336453c6ad9371014e2e440a2804b0a7e151436f86ed03a238dc33a8673096a0b8424e8b8d170e047496e873f0fce16ac5cb93fd8dfe13b42884e3783a2012c6c093a727fa2e3408e8619214a16ac71b53fd8e0a1bd402c804b23e62e1c9a2d1771575453e5c8819b00c6453c918c99704fe29828a7c19b00c633dc2df8b910096051429f85450dbe1bb48a7867505f619cc25a82e1093a4bdc918833b268948c64f6931324624ff28a7c19b00c62e440a286ed274250a471c81cf04fe018c67b806100b6012c2938525283e046408d811d13b228240f782df2856125c07c914ea83f09fc258941f277950ae1d7806300c2016c2a28a032856276430d8c73283950ae67b85270a4a07bc09582df198e03e485881070c0200743d882231c2d50a65c8819b00c6012c4f681cd19ee16fc5bf809b27424c4c25887050a2a1fa4399824701914fee17a82e916d948c637f85ab172d42d685a81429aeb13c41a291ce97230a045c88d5b26e2029c2df819b0096051429f85450dbe1bb451893a924621c2433a8673096a0b8424e8d75160148c65188b0709622c1c3818a3115fa151c29f85450b421bd42d793a903a2475ca0687e70fc61f243dd92310776012c2d78391082640fc0ce864125a548c60258b0714624b645728059075e12dc663842d15fe47cc5489177020a13bc3208478a3e7076491880d8a3af07449fd514fa162459c8eb801c9cef04942244b918336012c0a2853f0a8a1b7c3768281050639dc67b85bf0e122794211914f278e19d417d867305c2274c24e8b91131d453e141828119ee16fc4f2804b131e108c3848cf705060a0425892d913a607bc10882e11ab2041c9e54c0b802605446054e7780c6066a5c8c11b23e5066e5c8819b1cee453c6ad80a7028a151c29f854501b60f140ec849d152e0d04a1393818b564e02a13c6df0dda0b849d386751b012e460cd914f1ab6051429f85450dbe1bb45c886750ce60b8406b85ab0122298425a8b9715762e345c384f1020a4e5a5c8c19b1cee453c6ad80a7028a1b9c6c080d701b616ac04883f507da020453081a5172e2aec26d84b1069a2e420cdc281033550960d782dea847046c638419b9cee453c6ad85bf028a4ea42df8afd014e151c29f85af01ae036c1df83c50102070c0ec8391093a503454887e30fca1eec3a48413033616ac5848d631a4d508626d84d502b2445aa0fc343283b16ac509541b93b209fc5ad5419867646fa862c70d218a1e62a0bcb9514c21c14a075415a32a2fe2a09c6011fe9504630c8488a81f07443be540d8e121452a05c11b027d5026384850c9c2f08cc70b514f9cee05142df853f0426151c2a286df0dda453c29f821303de501e1818218a463149c2929230a29f19cc1df84b522611df697484b10ef939de9b88cf70a42147c2e080a9028a151c29f821904260b846b083c5077e036c24e839f0736076410282fb1cee501c1398b53154a453c5a75407972a2e348a78aba9cef09dc1408e771c2150161a38aba9ac3358413b8281148135865308273148d05161198249048a35840a280630afa084ca0282651dc950160a28d6100c608cc12482450a42035c6038ee4a807129c5d85401806646cc61f53ff811e422a9fecd5923e6046c0838b58a7f71c247468514a7f30d7c18153f7873617029fad08b05b64f8607a81c0a763108c96c53458e1a47a28e9c15f02ae11226b0cd6127c142962588705028642943254eeb82560b726b0c1450a42474c2be93f5268a091412482332762301c9478ef91ac21e7438e8573187e3bac25883af1de94ec62be93f7040e07bc1328ed51df235843ce871d276215ca9fbc38d27d94fd60a2857d27e7091412493f1a0ca3fb29a2c57d0a3e086410982f7268a08141328245277f09241198ee4a68b1b7c001800d22da02528e9d345028a474c67b8233049209142be838d277e4fb29f7c6e70dbe1b1a9f6ceaf200635cc7ed53bf8afa081c1328ed51df235843ce871d0ae60bc431b8fcaa68b33dc1248233028a15f41098265048a3b928e9ccf705060a0412482450b7e27942118fec9ac30e341c48ee882ef15549a24145828a05dc6b081dd23a5202e0e48345101535869b8824902ee05140538dd1048e35846e393ed160a035c025870d071a03646fe8a3b03b235cc54b8b171a624efc8bb53ed848e16fc9d48e00a7d7076406c4177828a4f6c0bb518d8296463494c4177828a05dc9b880a70b7e08cc12482451dca358475793eb27da2a5c9f786e70dbe1b1c7ff84f116554fbe58683eb07e23f9c06d8fed1fb610146b98fe10762) (q (ReplayFast.packedGroup 6 0x51dc09d943f0b7e1b7c3768d5b21a6069c9509475288a0b74a399107226212dc1bf912b07814a869db92a105da2c8c51d5477827650fc1829473096e51dc974910707020dfc1dd547782760c14a3984b7275a4edc53d86110c0209147fd52a182764eb49db92a1164622444499106a5431c146ad81d102364a848bc947123024f5c54b5475918a231c88354738dda04aca398cc70702441c0f081e505bd51ce2dc85bd0dda0e14984910703c20b7aa38cb2b050626faa37c1d10dfe12b427685110fca204c1a4860304924d729d6d3ad162d51b606b83f3078951ae8ca92d0a8d303b4997546783920cf41b2546583aa109428a54638a5614c42e04adb8236186c56d414f812213f49858151029e015c8e05461a3ee4dc2a2fc5ed223151760ad822ca8b71bfca2754598dfe040c27893e6a8af06dc06d525d836e03628a5c1d1136a452c92e5455a4ee35a292ec4b10e0a4972a29c1a506e15146212925e906313cc41852af8dce1b7c957510382920cc4881544f83a212b408384ed272951361cd8492a89712c4a204c7383a231caa24c58d0b59511e3819440a877046ca1d544583c2079416c54438b2e301aa20c34b28814f9e0e285110fce1f9439f874927ce04faa20c4f10bfe44368868510936307440818171033226c2a1fc5570b0150f617b91aa8b6f16ec2db543b8c3650caa1cd2770fcd50de6b48412a86b1bec2fe864aa863207c40c87bf0ef2104c6b482c89cff04aca188cc69cc339fc2278e60a5b70bbc3d4c1cf0f5149de40d92770bf64b6aa19c1070c022b6aa18c5f705bd482608d81d105ca48223d4c103067a1ea2a17c1ef05be3b741478ba6a85b069c06d542b870a0e042494c3da81e30f485d541d87ea035a9c0c3ad04254c260f283850bee14f296cc2f724de07bc3f651e583a2479292ed40f25b2497485d4a298c0228a293bc62102421b9c37687d10ef649da8bcc4ad03a204148bc9148a5db12b408e810125b6117c90352e983c6078476e528f83a226d43f387d10962186408e848925a60e540285285a11a126293bc48724fa10b414485f8a4a717ac3084651a3020442326c6510d9e19328f7c155089147b605a81c0a3af13dc26d517b821211e28a7c6010bfe2c6a886c7e70fca206c409864b0daa443273bc4991cee124a7f1c07704593bbe1248eee90631abc41881708ebb3f8c8028eb102ee1d749924eef84663bba89fd253261940ee2ff92849deb040c54a4ed18466092477a4e37a39a45ea6e1c98b04e6263a683c10502e92e460aa84f909b52b6e683864a94570b8417b864b0c3626324dac4b10e0a14524d8d1790a1d266e4cd89b104e626d24cdc27f04ea2b6a0cdc12b05bd0516929935c82771b7c0cd90f10276266c0cd81450a7e15149478a3b229e50b454293af14a6186c4cb81d50b562a1c6398a72939b09dc515499b83362e444cd81dd227d266e1418277028a151429f819b1722453c09d8999131616fc36f8991084645b44c389cd0b56266a4e6c347139937062788ca906964bb26dcd20b23d92e4681d813b16470a0c4c449cd8bfe4f7a3b8c103020e2b2a3a1c2471b8507ae0f585cf048e37020f5c2471b7104ee81d819b028a14fc2a286df164604ec835914f0a7e41ac0f593af2776151429185210ee22e444e689d902361d0c9c0908523020a5c4f1822b1da11d0e25881d10b42040c1a3813f0e8650725c8c1d104ea031c599811b0c3616ac85285ff16a91dc69d79277277507ae71b89cf05ca12c492f8b910b9e012c8f788288277475c2df8b232076066c0a2853f0a8a1b7c376813b0cea19cc25a914f05c2127497b81eb0ede282450181070b56284c27693968edf109458641eb83a22c5c08392070dfe16ac595413b828a066c81d8b230b7e475c12c86df275e04ec8b689fb14222b5c0818347253a16ac5e4413b83a20d7c2a3853f0a8a1c14258813b050e27643b787710236186c84987a30b56284c2ff8c730c9642941c58819204e1de40f592e8827745b425881d10b423564063842516c22b1408d8103068e16ac09d874317593566258870524be2aac1a38d58a3af066c2df86df23ae0dc26acc1d10a2a1f943a48103240e35640cc80c102d9475e0cd81db038605142a2853f2612453c591903b0b420a0c9e78bb913f6108c2d584b113aa26944fe811b02060d1c3a1813e97731c242d78bb9135e276c081811b24d2481a5dcc70924be12c44d089d50a2a475c08187e3240e35643dd819d023a2ee42095309964640ec0cd81450a7e151436f86ed2612434c17083050ce612d424e81d12856041c9d65309964640ec0cd81450a7e151436f86ed0386076c98493d70cea19cc25a810305c21274a15d4270e12108c28a87e70e7e04fc08d811d15d52c8e81d819b0dbe2c8c835942985ee0db2591c1450a8a14fc0cd942b207616fca1481c3034a076ca1693090dce16bc4dd8b29161a2a5c1a380830e0a12c421281032342145469b8b230fca0f1c26d874909be05d2a16c2f703de0842984c19b207605142a385450b424edca1384230b564c22a15c6df0dda0be433a53098e12076c9eb8103038616bc17984b10a2a475c6ac87e70fc6012c39f87bb261204fc0ce8413264e1c643cd838905060d1c4df85ff1fb950a60cd86df06e1509e14189b6a1b7436c28853bd8e0a2ca289fc063227d) (ReplayFast.packedGroup 6 0x7414985cb82ae0c8a21dc5390dda34e404480a701b2372c13287ec83f34b946f3419789621c1407082bb013a029c40b85b90dce1bb40cb839501b6035c9d78303034a07640408219041e15ac0f3882916b62aac19d87a91aea128497b8b6f08762daa0cbc0e10576027405388170a721bb41848b05032e2bb406d80d70fda023c04481f91a710aee04e82810576172c51e91e114c5172e15d809d102e16e437685cb1b020f2c841875a8eef1b9c36f86c307ea1b123adc2810b960aec37685b9102e02746c083cb16ba018c053875b1af62af23adc11b0e120a048bc8b888b971b7c04e91ab0576172c36f91ab05c21c24a1e875b23022a6486b804b22ee2c623adcb2d28de2c6215dc2bb0eb6420c3bb45d18b4a1c241a68ca927be1fa432085d0887710ec27b84d88eef0274053828105761ddc3ad85bf14b6108c518806314961ef414087090396207c42bc4ab14b9207e30d85150fce206c325860114b91ef66bd8a1c8eef0aec3848281013a029c2df84b10eb61ddc2e7842327522d5c03182ed2176036c40f81d90fd62ad48a48b7c8eef1d6c15d9083013a09642df80b705020aec3ad8777014e1ef2080d179033204023dec1d1136a1f943a484b10606452c95a81d9154e0d1c55389b109de2d6205cc7e510261f9c40d834901711dde0e889b50fce206c258870915fa2b948a38c3d27611d6e15d809d0dbe46ac2e5d1e106090aee140809d102e16e437682bb27b60f2c518443989da28d215dc09d102e16e437682bb0797018c1cac0a701b6035c0d3942e857703842df830927520bcc1228fa6820304148aa40e18dbe43c404e40b98b4a40ea04ec6df013a02e4070836d2741038605c809d0dbe03844cb827f06da2982070c1010172205c070941b05da1ddc4f6819785da12c40e887050c9a0cec3c8879881c3040438280b9013a205c36f90d303b603844ec89ad05da046c8bc8a0281c312c40e887050b7e4f3c0cb80e10c36046c8a58425087103865b0842501c1065e2df875b1619040605c809d102e04044cb827f14764b6453041018202356c0f782f30575040636f836c8173027436f828301724f1c9db90d325b2076c4d7899913b6046c38493b922f2281205cc2830502027436f80b906da263a05cc0b905060a0404e85bf0202356c4f289d308460bb48a5410181724f3c2e580b985060a0405c8b2325b2263a05cc8170b7e16bc37680b91ab607bc179810081734b6417983ca813b205c2df86e70dbe0b841ca809d032e4e844fd8a1116da2a1408d916d15ae0d1c08180b9253a2dec5e48371034a44642f686c509be2ef4256928a832f0e540cb83028eef1c142df82590b5e09fc0ea931314c2505c4da84b10fce51543de41978e0a02741ca82e1032e265c4ec81d10962186c08d928e8c9b046c30d924c832f02741ca82e10b7e065c5298a6b25c2186c38294650fce206c325860114e5065e0ea870505c216fc2588197084a2d8430d811b087350cc5ce419785c2497c070cd5923022dbca378b64813b0e5417085bf050602744fd899913b649a408d81d124b10276384828305020e5417088170b7e09642d78197131e274c4f2885703a212c408d93b1084626d43be920700621f9c3f1877b24ee1eec0288c711ad2104c39180e10139065e3848283072a10e417088170b7e172c4c8842324ea263417086df032e265493b87e70a2a070c1b84197931a186c2df899105c209642d7847b032e28ac3008992832f207c3f58515032e0654a1845cb8962074438482830b7e172c21189f3287627522e5c4b103a20a0c2df89b524be1f9c4eb881b0c0251bc32689dd0b9646045dc439588724b649e486ed0872205c96c81ef05c216fc2d7810124620aee38286ed03a212c415d89ed06761e643c88777072a282430c811d251f50cc50143958256280c16f8601020e4f9215dc4b103a21c142df85af0dda09fc3de9313072226d43f3881b1cfe2e349768b8682031c142ee82810506263c4f2885703a212c421189b50fce1f8c3e8877710361eec15d89e90c320474080928f25da0e5215dc12b13ce0b7c30081070512091415d475b89621c142df82590b5e51943ad943915d91d6e25887050ede519404d8aed0fc6503c3dd943688730b841e58a3b05c20f2c9d693b709621c146ad946f020e51c48c08a97068e13bc9f343cb8b7e509c591842327ae4eb21cac489240e038c3918393072a1f1404e875b0e2e10e41e58410a7af4edc0e889b50fca1d242588d5b28de51c48c093d7068e13bc4d8542d91060bb44814817902e50fc031813b25d2441c05386ed285a0dfc1c084b7077950b61c08385285a126aa1fc5bf02761b7ca1f9475220e51cca289477050624441768892a8ef213c176883ea8a316fca28547392fa0a0c4355451a8e62444433889328a22552a39c283109e2174a39883ea8eb078c0f08269035251dca3c90d305c251d2a3cd47910ca09fc4a0547985020a0c42a547792f60a0c4345475a8ea254c432890f28a22242a3ac28310b6213441e94738846497aa1fc6ed25b244ac883943f128609fc433543f85020a0c42c52a191b60a04466529f908e0a0c46d512b83c607840f2929e902f04eca1f86df0dda51dc89592e92356441c6c0838507020dfc40b88d110ee12ac1dd84b728e6126ca3a81190c361c140e89432a257))))) (q (q (q (ReplayFast.packedGroup 6 0x391c22d8e42a2a315841004fc3a2a211cc22e8fc2a2a33ee422f8fb4a29717246cd51479d8a08f47b7513f9ee211cc71451399e823cec2358e1ea23b44d422f84731e7144363d983d09b1f366c11e8d8e9d933b2411c8f30949b0bac52647258e4a0e225bdc1e516f52e362fb8b8c9c0309241238e00a177094c6eb4ecb9d9642ea86dcec9047a3de2765c25104723b2a864c5970b8142ee760823d1e6542a61768b56a11f3fe41298df295b70bb456d4857a6fa12c442b4c3d9bf208ec7724bb9987a2ee2831ce7d08b6397a545ca6115162aea4fac14b09ca27d282dcdd904763b12827c70b06d130f661e82f5285940ee38585d69f7b43247134f959e323db43208f709eff1c248cb4ed583ae1c3428a90c32561174e38585d297672ecc2538a749d770f5420d4eb58e16174c40791b09d1f12c4255814e9d1702249ff4e79a29a517488c43c187020dfc1e04e1787020dfc1de4bb99772225a708c55f27ed379e1a8861b05ce0a2c36c877f0f12370e6388199062936062fe84ab09da4a22410c821246935ee8588cc683db00d40f64d59a27214f2597c39b0935270659789c09a4b0cc41998abe8e731ce43ff4cff856639e213cccff170e09e45a44b959c7a0a9c7bf4b3383ae1452597cb2f050a2cca5bdcb7b00392e3607c8448965f2cbc5ad49c193a627044ec49ef93de4d0417a82ed13a527be95589ee965f09f45974b4f8dfe31aa599c2791665270613d89c09677071408191dc93932cec5ca89c896772cec13e827917192cee59d8285169d32764e389e704f6280a5cac9e904f628225a9cc9d1a4a2e5413c8b529a4b416c88e4c9d9422416c4f74049873e012261ed42d05d621f25dcc94505d2244a5c7c30304212df6278913e96f71bd437980f127c12dbe0ad93c496d70b6c10382de96c31c1c1b24b5d85463e525aacf8705523fba5a8cd75150d291608880fa93a327445228a6f8962129453c4a4593a24f4453749d193a212c42528a5f04f629124e8ca6f094e27425a0c48b077d2cfe2af83a4967b17b414c4b378152106a591c0a500912b9652982eb14c12ad69fd93368b9b3a2c2e785cd209d2ace0eb81cb03a22872554cef104b63aea54ec5970461034e0d380d294df29bc54249cb8a3e272a545c105170d29be531827b1491292e30085ff14ed290660e8d38945750ac94249e3a0c62514179888293b70ca419e833f1565275e0d3945693ab154c75a49d196a209ec5c749cb8a4217020b6c1c9067a519c91c816c81731bd437386f30dbe02e24e2c6f50de601be038806f038120a601380948007000c00280b48ba3165c11640b98aca081204ec0b9013a1b7c41490f11ac1053e2528a6e8203069492740b98172027408093710ba22ca2080c9c5020209cc05c809d13962e547de8abb029e2e1a4e5d3db105127168fb8828936b04ac98482de849706c4193419785da065a080c829013a02e41258aa516a60404a30424b817202745a9810104960bd459e49b1834e49724c5c683066e3492414c829131609d413b899693170274414898b0506291a4d7cdc304ea09fc5204829813a02e467b93bb0ba317440808275017248a4414499fa2a222324c6c0a9256920a68c089ad05e6053c50145d18ba2040405c809d105120ee2ff8705221920a638286df21e209d41aa86df0b5e26b4509906b05e6076c84290d313c60bdc3418b37211e27622e8c10127b6174240fc4e5029642a240bc08123811fd61c2930512f117461798275029e12c438281d12882281a080c5d1230202740e887050962040417987f5153a186c08d943315451fd62e8809d02021b7c8c094291515040604e80b90ba204049d7824a82030bcc36f94290e0a46041a381008ba30bcc2e847a98236186c0e885ff24be031c852474389e2436c69345d1817202742e88b5516924a9459945d1813a1b7c2e8942922da2a2a2e8c09d02c21744082860f0222027430087a91c2e4ae43a145d1838a2d34382944a84972d240a7c705049502e604e87f51f7a02743fa82770502174405c8817153e0a0413b88e911ce053c9b84817850209dc04e87f5167e0a0413b870304962ce23fac5d1013a48a405c410195be040454545d1813a02e436f85d121e238423f6c5970455174604e80b904ee0a042e88b411f7a4dc4031827705021c0c06b8091153e0d340808b388ba34f6c05cc9cf05e60a0c13b8cf7017246044cf8703138e092e25881d109de0404082914922f2092c3f281990e9205ba05cc4b103a20a0c13b89d10ba20bcc381828304ee1b9ca23899f193a272c27180b90a21174613b828313a233dc36f85af138a1fb421182e10ba2434c0ed899e8fdb09dc14189d10962074438189c5084602e4a0647bd823a186425782f32865065e37d81968f53044430783cb84923a3a1cac103020e2aa215dc4af2865065e0e284af020a17f456d40e18d021fd204ec5b90dda205c04e80a70576065c54280e114c228ec031839501b6294c0ec82eb25c228941a091cf09de29ca0cbc2bb013a029c40b85b90dda03840cb8b951b021c3403183cb16da4fec08d80db03b22b5c8bc8bbc8eb70ed41fb443b8876093411a8ed488773b4c11b8fb0832f038415d809d102e1b9c37986df032e018c02c805f274e0c2421d883b1dba14e429b85b90dce1ea4044875b174d1ea6122925a8eb7) (ReplayFast.packedGroup 6 0x186c17390190bfe09bc52b81e727b21acc416877b059206540cc911102e62dbc40b52aba03e13c451051eba3d628d291ac71306e147ae80f8a21069a1a7497e8a750c1e45f62ff8f34a2230464090936d0381407e80f8a75221b1c4c8b650c78a3e14ac30950438692431a80fc637230229dc0ed860f0bfe0d245398f35050609dc4c9917d14854066199810a9cc31c4ca394e3f8d1a1b1a6f3c6e70de61b7c2ac90d09b870be4314867a978309f42d9870927ae10a45e04d298e124f5c2148d489a23071c8f544d189a2110a67dcfc31c7d32e65c68cc6994710bc97a4c858dda447416e4c7187f24f142004bdb84de4dc2566c5290a4216023eec40506251e1629785270b0109c60f182708ef342ac843477598ea4a94775473986b6048c9f082378c520b6a11ac23506b208dc887933507f508de11a8d29194608dc6424235994633ec6328235190919263248e85203e117482146499cc211a4229901882d712c43c8881b0fa21cfc17a81d718221c149fb811d28064b7401987dc82d305ac6db81691ba9170e56683f686c702042004313a21a0e22162cd11048a32e20a2c70105021694a078362823f1bfc0a2410b85ce0a2c34186fb0bfe1de441386ad02161e1411e8312821717fc34186fb05160b9c3bc88270d5a1abc30d88190c921dd45ed92350ef60b149558c710aa6047c6f385c308ca13c408587390add1de63bc87811b85413e27881cb251130469eb90c3209d1f6e9568153222230440c547cf834e434a367c62709251b3636786cd085e121c26587db0f9d16f61ae85bd0ded4ad60ee92b4a90313dc307546182ba5182a1bc01f286d51fe389867aa8fb42bca3dcb8d215551de0ee836aa8eb0f541cd926aa8e70be48b54c618bd217ac630546f82be1a6419154678c4e12d487b545d87365172a2bc38328ad50fe1c18545287d51860ac801ca8bb125424981b70dda107aa2bc3d70a79515620c841b0dda06dc24d526b8832106c373926aa8a302441fc51e382be478a34ac4f709a91a4634886950a79512e1f680d6a88f02a420f4639800a18e2a20c1af092d50fe2c8853ca7d7021c9f5543d8916110aa1dc18524d950e60688bfaa86f01d400e543380e60072a18c0ef003935661bf838d1ab11f0e3e187faa85f1c441b6542d89e20d1466a54298e12144a862c1d721891fb63f6920f0ec126360ee898ca84f181c30485b6a8470d6c31486f6a0bb4174102541b8be20a5aa0bd41712ce18044c254178c0617fc4b252d38be617bc37b524b8cce491a055c0ab21311e7e3e1879e99db17a42f386f699d7071c1a6808302e51aae34084e70d551c7e1a186148e0f0cac30a45e3864603ec34c86930885098605082608b8b33b467581c0897b1c340eb83690f22206c30c864f0f2a1fac28a8707023a492c17a86190e1a075c1a784230b9e171402783690f221e3439f87d10fe22fe49fb92f50bc612f407180330e3d492e17a870d03ae4b4c96e85cf24951f763c887950fa21fac9fb9465187e42543ee54118c4a188c29e540f8dae1ab2a04c5b1084e175aa01c6190952193a9ffc62707364fee87b81b7083d413e142904e8e0f047430c870706d21e4439f87d110362fe497a845f0c954fde08e84a928214f9e38991aaa7cb15d49f24e778d1a1a2437284b5174a182473b83a121b14f5e38493d6985b1c141788c2d0e554f962bd90d8a7bf0e6c40a53d783aa10a428a53cf85ea45a29e5c60717491f7e313849889eb1f7c27a53c79ee23ddc2308f40993b09e464e53c58b220f829d8c5630ded453e8a793b0a0971154236904aa7734c4400e9167007609ba9d8cb190c062cb2138c1e104e14ea60e991f6a7430e0c1bf83fe9803151460085aca73f0e0c1bf85330a4a16b41fb528f8bd6110a89fd28f04fe44fa947d28f13cd41fe19d907ea51f0a04501513fa7962e1a89cd28f227e44e292dd25b1e7a3ddc2398e2aa73711bc79c537d8a3e14a42d6536f9e7a3d9422e8e2aa6d7163c2d651d5825631d485592a5273d02fe05f80e686c71c2c8ea8362a68314fc294858f01ba160299bc70903964daa0b5c16702d63872840c38121014c4e132911ca5db1c2437f8b96957313bc2708ab8a5c313bc2708ad2a34b075c8d24cf389c233ca407cdd1101d35fe2cb8d7e8f5b06143d652ab85da508a73fc6331cfd3bae3198eeaa54b159c9b74ccb824a332a65ac695196949ce2e49272a35b16fc8d6529d807a4e6a0a7c14f12c942062af853c8c873e5432186451ef525be840896f1129420625884a51115053e258814e987b415461e480f901e420411d8ddea51f44e423384691c614a2e4b68975085e258a82ad05504a608f46e649b5936a42aa2abc5570b814a161cd8c74a4ef20dc8af8469089e3a0293acab709ca2e12934cf71057238a28cac143226b46541b0511d807645423efc7df0f3d43ee87d91509f7b44747de9134a4bb28c48bb8afea4b7496c718846d1c3d496e238846f1e811ee638487b92811174e2e9904ea4b34964539849f14f149662569402a3271c248c985d6a07740ec827524f894e2c7a746c7091d1a144a926ca7b247328d42588b18a463331c25b4d7f8ac235fa407c23d2101174e40785d2a3ef46c481dc80f20754776229846520914556235846308a239f2721cadf15fe09ec58b48d390ea129c4694e3f9c7e)) (q (ReplayFast.packedGroup 6 0x1d1a73ad257007a39d46e3800700c939d61d783b1210e39d49e0c7131b8539d692b93c1003e39d451d93b303f139d601083b11cea3eea9e0c03d00c9495e1ab838100be018c0ee91ab0dba1b7c37087110e26495c0f092a5210e029c87491a918de4fd4955525780c6017c1d883af0702371c009801923ce42942e68fbb249a049424b80ef1ceb0abc73a50a580c6012c6fe8b2916562bb40e8861b02360bb42ff90a49fbb12bc58b4b5b96b60b941718a609c93495c7ee8e4908ce395a7eec46908d63f729b6c28515fd4d1e1cd90ab08020fec26793c0a6631b7c8d452f5a5aa4bce95580d89ad735ac0a14ef989fe10025adca5305de2d6a75cce6308c6397a74ac22d0452166c1914dfd80c628ea6e3c2491df23ae42e78dfd07121e7438e8247046615bc2a98dc725563a5275ccef91bfa0ec41248eb90aa64cc42b7824727d24aac77752c98ac6189c1d252b387563ba695593cc9bfb0eac12482331dd24aac1238dfca557078c01e8381003e50ca77cc3b11a620ec401e8381003e4aac00e81e31df14aae0398ef9849208cc77c5293932e0b9417982ef13b228444f6862928fd49f61d2852907c149be31482dea433189c24b51f184de04eca244f918b263e428c6c1a904dd42de1c083a1024a125c21f853c9f4317aca1f4a5d82e629727c8c085045601dc1374f0b98de4ee26f2c2471bc938ee2128a6a9c6742c48574ddf8952047485a93f69adf3d847ac84671e6d349e053826e9a4b072c27285129a17164c5d34cd1848a09441278dde833718cc0cd4c519e160a9c71843cb98a20a9c1e58e3098a33c2c1248fa097470e6ca234a8986660a2c94992f324f92a062a993468ef31de489847e18fc215c2531c5490c2529662f584cf0891295615482b5057238ca4edc9db054e0acc7c849db9cae0a8c71d489583de09ba416d00108e63f5a3f6c4eb23191bae11480ad0fd90ade29085310c250a9668582b7105a314415286eb19a120be4ed8d2515590ade41682b718a120b61ac835b25220a8c66842b7856e35ba40ec5eb0c252016267931e8dab1e543df84270b62026c8f8809b084e1e543c987351012032ca0480810b420ff2096ca850daa2a14096922914c51b5614189988d6302fc67642cb8a0648620bac0a7237504b65428a6315121bfc402835d112e22549558999014e07741379099059605d433f86830d02296454082230a02057c0e0812d144e072c278851101b2036c00f908d14f629d2096c04303ba029c1ae836b06460b4c0788305025a081c91790b682eb077454486d5103a0d2440280a704de079c37f835d112e225427886b1105a20bc06c80db0ef61d340408c6f003e00ec693875902ea00740cc8a81054e0abc1618ba321162952165d2ab13320b2c40ec81d144d0b2e3f288130fc61e043f3877b100a4aac4cc80a72132086c54486ff09e2480c1a58a590daa4a643588a8102be4acc16546d58b4a2a12165c805014e09bc0f381dd06ba1b543408a810a02070408c82cb14aa49bc51e52b395124aac4cc834b09e21f943a492b302ea020487452b38fca204c1558d2f15094aae1418a84a2a717c414e4a638502298a888c11124b543fe142842723ed201654285bf14da1b9c2d78709084602748888a8922a6137c27892c9144e05548e1930b078e266404d84110f821eec39b8805246e175c04086a9031a43fc0ed8a62a2a74444544809d150a16fc53684230dbe16bc8a991eb8b4a464a8a9c1cb03ae289c8b68a62a223027454285bf14da108c2d79153222216848c981d503ae26649148a62a22344449578a26a2a7444451386e70dbe225c44a84df0d8e1b142a2910714ea31842708a80a22344442778a74a223072c04e8a850b7e29b421187090b5e464c28987e50e92168437386df0d8e13dc5408a75029604248a950ff8b7e29b454284230b5e075c8cf91f721fe168426f93eea1ff2a242768a74a03f04ac31990af05be3b360f783089c7f20440894d1da55a0c8c34986129a233afc77d830d1e1929de05485db0736034c1de83e7166d288655a8a84910f0084a18476786a6046c3aa42c988ca118c718417394e605cc4c9901f1442020c1648a4308521d9a164c1731326407c51082c919b229da164c2c914ea1c4c80f8a2106ae221c4448d1109be139453885010d1a347436086090c0e441c37b8627282235361ed94209a3b407c5108d1109ca29c4346850102e6264c1418083059229d43898357110e22242d085a90b5634aca088a650b7e1bda688c1731326407c510876b868e468a164c2c914691d9e6888bd514ae137c2728d1d14e10b2616485a102e6264c539901f1442336453b8711068e468c26f84e51c7e29c2164c173132629cc80f8a210e060a0c5258083038e34ac6a68a65148602cc2df92d904de463c52781e70436186c1a382e704ae1d9c3b5877b0e6a0b240ce80ca949705cc4c9842914e51ace34790fe82e728d435981dd02e6086c05390990dbe434c76e820721ad1ace914901f14420d1c5218a7304ee1acc53a860f14963cd240bd37d22891ace97e8a3482e707740b98373245229d4307922914ee17fc3598a4303ba29cc2d282771efa3b342c992b28d6705cc96c8a3482e705cc9148a7682e74aac53986fd149e077480f8a2106ae221c444834d0b4a47ac13b8a3514864bf40538a75013a) (q (ReplayFast.packedGroup 6 0x380495580c901560d7403883af014e034409681e70ace48843fc81c125aa055c1b1d27b0ef103ce06480ab06ba01c441c83b1075e00f41c080f300be029c096856724420d8c1cd85bf24f61d848c7807d003a055ca1c8e0d1a62173c9278dfc86c702ac07980a7025a159c03880c92442017c41c83ab007a0e041b1801d1dd246a46e880d11389089611285b923510d8e06483af015603cc053812d0ef244c401e856721da01c462a835d07564b54068880f268e16741fd412d815620e41d7803d1b8e49fc13786ed167e16e409d90b681e7032401e80f3003e0192079c3af076203246ad80711c1a34c42e780f30ace315417c93b7273a4b9c1cd876e81e702ac93f876f137503261d883ab00e2081c9f9824504924fb2055c3b127e601c40648a3b03a203cc57682e10722012c0558b1f094e1922055c07101560324079803d1b8e0ebc17f8503000e01941ab81dd025a2ca49e692d5252a033c706412d8c6e0c12064c07107560e440258063025a1ea453c8a47135e265c1cd809905fa29ac54285b5084a0754382841318d61f0426f873706c603223d4c12d00c603cc03880ab1b8e004c00382e1107200f43bf835705fa20648c081db138228245e18b690f522f124e0c381073602d486f481980e21dfc17e83af00c602ac6e3801327761d1c2588e0c8fab041c64e477f80c633da096c06301e601c41708391009604b417e89af1382074432484a319391926310811d216a477a096c47b01e601c41708391009604b45428a530c3204849ce91df0e0a1f543e6877f10320b1c154864a825b11ec08e81d11bbe2db4310939d1ad503ce03880ab1b8e0b841d7839100961734079806305ee0bec4e48b53135e377c0e781cd13d903ce1d780710156371c2e682e10722012c51d80f3163e07440968ddf165117360cd843b81f242aa096c1230c5204b416f811d01f242ac58f412d82460b8402582f90c522c1416f870d051a47a41948af881e728ec09180f301f242ac92740f385be066c314938e8157081c9524071942202ac0318cf7076202ac10881ef00e210ec7dd407181560ec410881ef01e601c496540ab875e02ac1cd812d0ef2421c85780f9254a01c45088839007a0e048588d5b00be0074111809d235104b6055807114220ec41d7803d1b8e3bac003806515de4f647dd8b291fba37f2055c071142220e41d883af007a0e040558dc70422001c009812d23ce158c1d2927f26e104b657793d91f764e3a055c07114220ec41d780ab025a17347e293a7165104b60558071249902ae03883b1015607bc079843b1f7629bc9e8812c887701c4508908281e701c450883af21063f12055c06300e228441d78b53135e272425482f31f8901c603880ab00c6284489f40ab815646b41d883af075619e4038806100c64fcc5ed81e7017e4cfc62e8a11107200f41c08cf703de31bc00e8747245a03cc3878649073604949e6843d24ae0fdc0c181c104c62d6c21d5257856e0f82324d131237a4a3c32440f38cf2079c05f933f18ba19ec6768627226246f42218648815707e403883b100c64fcc5ed8a1101562d6c0f78c9c815728441d883af18ba01c4031806101e60e0401e8839003a4bcc4d792b3015503ce8d683b1075e0eac038806327e6284492b80f901e608dc94952f3895a3832949cb5b03f1495e89f8649849219228d6c07100c20ec41d78bdb18ba441441c803d07020444089922d002603bc07680e9279a08dc898933d01661d848c7859d064608ba038ca11235a2f6c84392a507620ebc33c81e7017e317401e8065014e46a403881d90e724bca038cbdb254a00f403280a700e12f6e1d88211075e31745088bdb076228441088dc7000e00f403280a726e101c6038883983c200646e34071875e0ec462e80711072495c94983af076231740388a1117b54f662e693a31f894f360929218a5270ec41d78c5d14220e049529087213216746ad822f00be355c8458236a4af0ebc1d88c5d00e220e4508929324ad4d3e33d870f0c254a4e2b38bdaa4af0ebc1d88c5d0ec228445ed803d074a0ebc1c090870ef242bc07c801d235b017c6ad483987560e0400280131b8e159c952883918de4f3484c4e758bd6112262ec6ed0dbe19ea038c3b1075e19e410881e7017e159c99f8a1100c6077c9a7910507560e0462e80710e1e01d433d83df0dda18a4313841d267931761d882110ace4d3c1d791050cf20e0462e8521056e1c3c33d86290c4e4cf48d6913080eb181c304853c80e3004c73a807500de01c41fb84ff09ba12449ab4e7588020fec1ee84fe98bb0ec41088567269e018c03083af075600f41c0801d1cea14f4a0893cb1482317499e91bd24ad39d61c0803d00c20ec49a7801d075e19e41088a1100c60eac3048e7518b9495e27f8747080131761c091310c4e423424b843d09fe317273ad10507020e6c73a83f7213613fc99e81592116137422382369ceb19e40f380bf03be105420b83d50e7213fc99e84010cd64262508ca111bcb1c4c1b64a119cea495c1d783b1285e442c9f9929314222f241a48de4a5274f6494992e71f89379673a9257075e0ec49ec8a8515ae2f249dd81cd0206020c9ee92d913f637941cd939ca7b308449ec92cb1f894f669d781ef04ea0bcc5234fc584923f126f2c09d076239d41089257075e4cf49d78de518de) (ReplayFast.packedGroup 6 0x9fc1958d3a978b0e041c184210b7e4694476475782d606c4048885f0386054c4918351028e258c21481d501020a0c3ab8bc302e5070e1c083830132026c0e14b6d8962129c5b689650c4e25725e1c381070a046c08e8b5296eb024442f4b6d893a129ca15895c8d9702cc3654b69a0e645b25b0c37f07060fe25a9c909198e25720e1c94b0d9623b20b5c16b12ce0d240e146f98226062a0e1c5370a4a05ac30989672506258427190010036002c1c183850572044c5a9416b8a6e14941c0838316d22594308816b0d1e1b1437c86df0e22258c49c833b0502445420c82f103ae1e6442f86d5129505ae29b801b0536149429b8b690c22259400d800b07020e14444811305e6062c0e181db03b22a147c2893910be0c0c5b08cc702d625725b4d28312c214dc00d800b16d2242414c92ad12460a2c444811305ca062c0ed893906521e643c1908896d314dc00d8b6d05361a3c00d800b02262da25b6c01b0016044c0c581a7046e0bec4684b698c521c3c0c7801b0d8a1b1c46882fb16d2062c0d382dd046e07bc9c192b925992da60d78153270608da5a9ce4b1ca612ec7274b4f85f20db258fc2f90c520b6c0d3837295df17cc2214ae1a10e49fa554c32d1b012a2e72a82b9200d2a1615a89da94f31af435c86f694d70fa43b04a118a8a2062504c1dd06e51e7e3cf842a936f4b4c22447a989e2072c8e4407180e24dc403889b7015748a483540718f5226dc38780ab00e20ebc1d8803d070249fc9648ba52796151435a8a0924520dc403281a9035a00242de8818941301c41d783b10f5200f4055927f1ab6029c535826e936f02ac50489b71422356a537c2ef278529ae37686df0b1a317459f86730a8a07ac17f4a1180e2029c8f84a09a6e226de3d480ab00e20ebc1d883570e26282450889b694a70e041d09355243126de835937d23e226dc8734a11942201c2504c071141228469be9392941300f403881dd0f521c4c5048a5306ae26d45084a538dda158c1d280a92395284603887a9075e1c4c1d8812d0ce5282603887a906ae0ebc38983b10a0626de31386730a8a16b44dac58d0b1e1bda3d4c0ab00e20ebc01e83810f5226dc504805f193226c446c89b514a60d5c0ee80d917f64c0c53585cd142129ae3d48a09136a4292529c7a9160a0c243d480ab00960e445948a091476074417a8ddf163e26d477590a4936b0ebc0558a090f52017c4db804b14a626d49b84a539476074459488d907220e040ee8711235603649d983052606377c2e68b1e941326dc3d480ab075e28ec59489bb20d649fc58684b1084a091c6ff49cd80de47b24dbc03d003e019405580cf14124dc43d480ab075e01c40678a09257248a45958a3b16522b8404883f509622a5c2788aa88f5302ac4db87a91399282604e826e939b01c41d783b1139a09dc57184b10466091c50485cf1bfe4ae47764a099c164ae477949b7a0d6282405589b70e22027452349b7815649fc1c889b7165a2c444df842917961eec3f18a7f147d26de055927f072226dc4de89fb161e16c404d81d5169e13b458c49b7815649fc1d78071013a09ac2c985ad0a8a0a0c9d689b7095617f4211903e948f46341b84a11a6fa0e92504c0ab26fe26d66ad87a9813a349a0f5c3a10c6626d2055c0ab1ab60ec40f5803d0156019400f914100e2159c8769087267e0ebc8c087111b8628245088c030f51284638886b5285e0b5404e86f694131c44166836c83d700f40558065003e450403883b103d61684a388349147607449d6811f8c0612b408f41eb850626240f58107275927262a2881c938b10a44d549c185620ab47fd483984c648ac0424819a20e14f42c99098823f13b408f47c1895648e23d4c0ab1ab64b2c0559141075e1ea43e087f98ee2042451247c1848e36f23d4d2cb015645041d78a0302e62b2c0818e73018a36f239bcacb170e35d45df441d852217e2055c381007a078499f856721da017c0319087254a029c05580f3a45a07640e080d9010e422a055c111015601c4031908700be0ebc1d8803d01e6107431486498e1e19ea20ec03d07620ebc038805f00c602ac07992a5210e159c87681e1070202748d4841d003a02140ab8d572231107684392a50ace088c03e927b083a38cc3bc40f3a10e4a940f083810c9219e404e91a901e642bc85585f701f20074111829a8c934a94112812d8a8a16b2079d1a90ace43b40f083812262107493d807d07da355c00e908b1932178a055c07100c64a9411280a7210e00f42b390ed267e07841d783b10702439491082d50156004c07991a9010a055c0e081d9025a04442f1412d807a159c876806324424a94053933f015601c4009838107620ebc0f0908705aa089407991a9010a055c0e081d901a207741d5812c844b16342c991a8825b004c1cd9087215610f49e282d503c242dc2a2812d09fe0fe2096cba5061102ae031908705aa4a9402f803d0ace43b40f08071075e0ec41c0801d044a03cc8d48c6f00fa107487480aa81e71b7c04e813b289201d433940ab875e018c84390ab254a0e0401e805f03c200742b382e1014e43b499f804b2352088c97a81d901560a04386941f147502ae055870924ba2a42055c381157629845ba833515162e1c05584ad1ca103261238df2815700749f5810e80e300f406480f31c02007c03280f31dde)))) (q (q (ReplayFast.packedGroup 6 0x252434a893f0a221b3449c42bb81960f04250804d11d224dc050835505761c6a250c0ff12921a5449f80cb028e052c45584fd26150f061c08383166d032e07f8949094220c449f83c101020134838894311d2216404c80170a66075446b8bd50196139439888ab21ba43f4116821d0a250f0625083c08a27488c48d43c1928603fc4a48831274224fc2d08c030781128642c88d703aa250c384804d11d2137c6a490f28727127493b40ff8942144c07f88ab09be138c1c944a1894216841bf838311ae235442c48d78852250a289c6ff009a23a446e88590132075428987e90e66237c04088d691bf12842d08dc291bb12842d0837f0706235646a83fa91af41bc06548d581fe227604888aa894312844a141a1866e0682250c5250a661a741bf838301fe22ac25084df078202446e844a181fe22ac5b0893f09c60f0407f88ab06fe0e0ca2843c1809a23a42d9885920e20754214919286eb0dfc1c183f685770474441414f87020e1466389030236220a07fc2bb01fe251437d83c1009a23a41aa8383070a072c278814f0a221f8c3f587f3262a2f1215dc04d11d20e041c185af0b6a106449b414f8962220a07fc1cb0dfe0e0c1c28939029e478c48d814906721a0c07f414f927224fc0a784331275053e27881cb0dfe127c667923d0a21013615d804d06ea053c45589490696108449b85250a660e041c189430b5a16947f08fe7080a3fb20a7d1e10036002c08685370a4a004405393db04de14b41018a090c1a0e041c28cc706fe128424e9277029d128646a93db0022029c137852d040628248748081070a0e0c8f18a89113a0d1c25091a112ed128625088d691ab077400b8533045e4cc41b84375809a48a469882bb115613940e58375084224dc02687bd8b420dfc1c089430b62108c74691930ad64a843acc063077d0dd649c8dc301020aec45584ef0396108449b837f07060fdc27b893f06ea1d643a487e51286108ca14437585760d1c45542bb82ea01320b8c37f0706024427e83fe809b01341ba8d6b0f7a0aec27e852503b605c429b85330b5a13e446e86130506137c1bf8385208623544b381851f7923764c088db12ea258c1a492fb03aa1a046c0897c91ab076c26f82832086237c97d8cd1282e3cd2463ca5513b50aee44e8171117a231c17082fd117e21cc30d8703039a046c15d88b2918f22f438488c7285e2302463c87302360b94a2788b28f7b35ac02683750f7a21f496c88768f7b1ef446392d923022272463d18111451ef60b885370a4a237431b860d122617fc3de92d906923cd414189108f7b231c37d81cd07020e1466388d50f7a2342489c91725b2237a46ec8dd25b2228c4898dc783b64bea46ec89d11ba39844634d6b9ad6371a3a9c11b06a61d4c94d4ddf8dda09aa6e8c5ad07f5223e44791e31101371e0b080170016025429285330b5a370e1bf838307f536f61a687ec9ad701341ba817102c2005c00580951b7a137c1a38d6a9b7b020c21085370036005c29992d905321df41178bcb23b535ae8d188da908f1d4c91f417190ce211c42181cb0842217426f87090846144c3f287491ad6214c1a383850706478c431814b0396137c0b84d6b8396137c0a4833502e305c442f8105107d35a62d2930c909f213c6638860908f108442e8383070a211c4278353221a21ac382861b10ce16c42118c9d0fc61fc433f92df10c61a0427e886e908f4b644234b4f8e262d3a69bc71305fa0db264eca7f107d0f2e27784e110862d844314375809a0f2c1ba4a898e0a1c244be46f983b64baa29dc1db06dd0f2e29d9181193a076c29b801b00221494299852d001616b437c820306e6182c1b58d7907951be600b92f90362076c00d800b0df114ee69b82e10bf6460464e8b610036005c299837f00160e041c294170e260be484281130a7608bc97c826b036e1bb424d929f24b6248c4b0890912ce2a244ae4d37a302076c8698713282d32760ed918125f63274a0b85370a4a46040ed92fb0c164b6400d800b05320f2e08983ca993b460429285330b592f2e212842912a92336176925e916b228c66388b490630e0c1c2932a8f9716c47bf477d8e22514c88c447789e213b44594433896a109e313942a87830e041c2861b0c32240c663893a87272d8449f425581020fea126c255049a48da1bac01706fe002c1c1809507f103fe08486031061013642c804d0506250a026c943084224dc42c82590f961c240ea804b119a16c4213837506fe0e0c3be86370afe0f0424e84b50a2a465c69b893b110624e43f387e30fd2168402687c90f761ccc4048bcb246e17641c9808100d615c495b83ff0fee137c38b80ff086611da3bec9450e1207542d8842701360dfc1c08385110629fc25887e30fd2465c3dd873310122f2c2ec9273096e11ec6638d690efa240a3e5c421126e250c42c8c9d0f96252264ec8591286108449b8695127e109c04d8c9c9a631a5449f4c9d83aa033439987e921e6300e27089388d2b0e0c1c2868d0d292f6e27c8b60884316fc2104bc592361a048f1893e8f97026c21381d5019a1ccc3f490f30f9632a426f893f16c222aa210c381070602cc2104b75835e069c0c54b6182aa4a0a3abc16b1165070e1c083830b5e16c4210894a82d72d840b5815512c2054c49181b10eae24e45ba870d0102070c5e2894b084a) (q (ReplayFast.packedGroup 6 0x234410d9264832b1fac3e9878b0a2214342668195080a122231dc42708420f04476885f12c64f5c2d991848baf070c12a85fd07020e1466382bd0df61a0c1b28969029a0cdc6c086af03ae209c026878123f2238a1b2c1c304aa0ccc67986190bfa1bec3418d810d5e07540eb882710c6013498a83c111e216d44a841c38346144c12a8381070a259c46081c3198e25c46798bdb12f1070e0e18513034623042eb825516da259c1a8870506ca25e427086870fc61fc431d895b08421d6231dc5b511f60cac02641c38a26068c4608bdb03850d9628981a317b623020e1c513122e068c460825512f2070c1b288fb0c7605342eb8b6d06a21b643c491f886cb2db4210804d12b60bac3de878d06ca073c44d47bd8bae0d443f885b113011d9e17587988eb318ec47d4687906a074444d45d787060e1433f868725be25e20d1c51304aa109c0d1896709de1c140e585d68c7716cc4c041c38e0626020d1c16108ee18ec444863b0b8e0ce412a86fb0d0605241a881a311da013440588e90f1a217c3f880a70386258a0d1cbc3038a052490287870e9a068c675870792960f0442f463b86fe0ce412a85fd0a6e1494289860b070a006c0b0800b021e3fd2289c6950a2502f61c08385017a1d9c45a45c784aa0e041c287bc8a2709541c08383070a2a24289896312ea33cc270896d198e24442e3863b009a23d42da945512a918ee21382eb0656473a2e3c381070a33cc4b68cc71222186c34384e106a2109c1c1899f0fe222f43f1883503aa515439888668a272a24213851312c2171c4a88421078223c469488628b8f109c2e388b9039613bc2ebd1490fca1d2488145c7884624ec140842716661fbc3cb81d70e0d144e5448255084e144c2eb83c10c7616c42d9894b11d633cc270804d120e0bac8b1804f0fce171c850463b951209541c083850c761d643dec6190c362d4a3acc351084e267c45984fd02d518ee54485130bae18ec21183c10d0e0d4412a842709c214343f187e50fe21d2439889490396440a3aac37f07021d6231dc3c106a20954213894b19e6241c30d899f0e6222ba2ebc68706a209541c08383070a217c6798861109e186c2eb87f10fc63274211945510b9175e2d885b310ba10844254513829a1a1c1a88255084e075421493d70fc6144c30c8a930bad144e21393d70fc609541c083850a26257466389090c36175e3f885b10b6624fc4a54513884e4f5c3f184e10a26250c2eb861b0fe216c42d9894d084223ba2ebc42727ae1f8c0ea87430fe24d9c31d8c111a5201344714513884e4f5c3f787e303aa0e041c285130e861fc430b849b02321d5404c809b0bad1d0e2d885b30baf241c21088e28a27109c9eb87e303aa186c3f885b10b66144c02682eb1821144e1c08383070a515447543758b6216d447a425592ca0dfc1c1897d15121d0c4bb84e11c961fa4404851306ea23dc2eb886b17aa095494b45d786ea23dc2898e4b0fd220243f190dd0e8625dc4be87bd1512109c1e089571c9e175c90b85a10b4a09041218985234205c445f4e4f86ea23dc13b897c86eb392c544897d0f7a144c3f48809009a0dd414085d686eb25f472587ef0f2e01342d2898506ea2f3445f437589fa0dd2289c97d0852144a725c9650e8625dc2708a8912fa109c9eb850d0a2721ac21183c112ad0dd63a1897d084e005c1bf837527ae21ac1e0851286eb0dd43f488090b4225f43de8a890a4a14cc2d6893110d60f044ab84230bae0a0449d493188520a0c2eb47438e862f6c45f47438d2a26141c2838323c624c4544842706fe072c19c814916fa1d0c12ac5a104a9382e2028e0a9c671bfc1a1916323164a62705c37f070239a422d8e589bff0e041c183851cd639c42028e6493eb040c4fa437d86fa2cca6fec53b01953746382888c9b970b84a174dc38e2246aa6b5c83f078222124f1c2e10a76278a5b6c381070a18645b64c039b96300a694c1d51a5134c619f82f10f312fe608e8bf8999f14dc29285330a5a0e041c286190c36222c663887c98073afc11d8dd2978b029c44a480b85ea202a447c383070a223a483c381070a241c663894c909f0e041c2884e81ff0e041c2811d023603fa395c705084e0e041c2864b0e562db630d80fe91c70e041c288e3198e23ba4a4c381070a186430d88b4928b109c827928903a221ca49dd181019524e62299014923716c487f4913889a396a44bc28504fa013443d44279276127449c84271236244c44b4943850a09f402688ee927f1084476493b893e2db444449398a6e1494299852d12ba12b44454937812e106a48dc4ad16d9244e2558888920716cc4aa48e984fe020c64748df9da2451a46ec1b50ded220e15182a70036002c44148d78c520b6246ac04d11d91ece20283890f6648ea455c153063d227615a82b31d0d220e0898e5090b3138c9cb484785523dc23dec5b30b62255c21088f68e431b9436d867683db15540f646cd82ee1c841c444a186fe0e148af902105773a1c22e9044829f1b9436140ff922e331c4b840cb819603fc4a4804d11d20d541bf8383078224dc05084a10d9a1cc445581cb0f7a0aec1fd893b0102053c49c884711051cc634a801706fe13f4289c09118e10aee36682bb0fc6144a366c0ff1292005c06583c10d2a24fc1bf84df09ca227463845139106129c08e84a101fe) (ReplayFast.packedGroup 6 0x328c0e141c7802e065408d811d0385065e1c2838323c6095400b819705ea071c12a801705ea109c4b084e50682473a0cbc3850706478c12a8705002e109c026816b038e065c4b08bc311da207c04c80a10e0d071e12a8705002e109c1bf8381070a45243f3881b22f245dc08c804b1c2e12dc24d8617260e193a0b5c0e11b96032a00bc01702d615ac3aa887682d7222412a801701c20f04398887303961a541188ccf0c02191a00bc195110203840e380170a66488c116804d084e05ac41f827f13c6013a0b5c0e1038e13f40b5819509c2223a0e3c0e10d2a071c118896109ca22ca118c4e109de22e20e3c0e10d2a09540e38231084e1c1441a914903aa210a118c255084e25846e888b2838f222411881c7085e065444742318fce206c12a870501c2109c29b85250a6614b41c083850461071e3f3881b01c2095421385370a4a14cc2968381070a071c38282319116333c66382310c960b84a178bb8846322243008254838f09540708695038e258445c860101c21a544b087e70f92109c8bd41c78fce109c3e882550c32121c0cc87e30fb213242658589038e120c23d84b7084e005c00583852072101404a831300d6380a0e3c42708f60dfc1c284b720250386213825501c2071c17584ed04621fbc3cb87e71036505c0ca853700360e0c1c28d3101960c5c14c835111fe478c486928716d2228a1a8c61b05ce50d218bc381070a331c0e385370a4a182c213801b001612dc08984a085d7505c0e380e1032a09542138383070a24d48f1897909c208c43f3881b0e560bcc44d41c7832a09541c183850b8e248c4b391e30df625843408197038e18ec4a541c7832e259c1c28383032a248c8f189610d02095437d85c701c2109c27182310fc61fbc3cb87f10b6a23b4698804c832f0d3c1aa88d481c3065412a8383070a03842e3892312ce478c37d89610d02071c0cb894a838f108431d835511d9065e211896281c30c5c0e3845d032e0dd417580e10a6e149430581950036002c1c08383070a13fc8f18365123e10140878e68838f065c1ba82eb01c214dc292860b032a0e041c183852056101427f91e3123e2cdc1a8419785d609542fe88c1070a0e0c0ca893523c625e40a5831708e6116c00d800b032e043c6ff419791820e041c1819712b625c42108b37083623ec437809706aa071c44d80ff17d10dd617583170a6e1494305801b06fe002c1c28375080e1154087913c880f006c0058385209211bc0878e8086eb006c005838508da116c239810f1cf90bae9cf941701c214dc292860b04aa109c1c08383070a0dd4822902b080a12dc23d945505d50dd627c831701c214dc292860b04aa11741ba84df06fe0e041c184051a7a39a40c283fb0b42101c2118974880f101c262842f08122db438291850d0d10261c083850df61aac41387f10c36108c4b68cc712210c5e18b939f09f2505c29b85250c160dfc1c2901b07060e048058375881210bc12a837505d7256c48382eb11090dd61c08383070a0f04a2a837510c110261c08383070a25441e0945510c60dd6214928a862f038429b85250c1609541bf838107060e1418b8375081211dc2fe88c10fea13a480a9009085e10144b8945512b511de1bf8385204a406c25d88b909e61fd2204c5370a4a182c0ca825506fe24d449485fd09ce40921bac5370a4a182c0ca825506fe0e041c1838523c649ac49a891f0bfa402a18bc5370a4a182c12a801b06fe002c1c28317203617f4460810f1136041472d43178a6e1494305819506fe0e041c18385062e402c27f91e3123e0d961e0835190a610a4496419787020e0c1c2847b28aa241c4ad88af032e221218bc0e10a6e1494305819504aa006c005838107060e142fe845f126a478c4bc842f12e251544ad810f1c15038629b85250c160dfc1c180e1282e403a070c5370a4a182c1c1838506a2505c8198455062e13e429b85250c160e0ca0b8351070a40cc22a831708ba39bc0c283812052353c213903506fe0fec2d0825507020e0c1c284b7198e51541b282550df6038443e890d03a21aac8c5883481c3095437d81950c360bac442888f0812038435542eb8c360baa1b2c4271136245c38281d115b50d4600d800b07060e141a8845b08e6043c73543518a6e1494305801b00160e0c1c2903308ba043c737432d8772035a18bc37f07060e14806903108b640da118c7050a19070e1c08385124a331c47f41a38dca1b120cac1c30d06068c12a8195116611dc2fe8333128906560ca8b6103860954118896109c60c5c80c890884632d8412a81c30a6e1494289860b0616006c00b85330bfa13b41968317009a0a741188f9d1dee0c3480042eb85da31ca0cac4df04aa070c37d868306a2109c27c8317032a171c48482eb0c760134065894b11da16d43f987eb0a2214340e88a4a832b137c27c819504aa070c2fe83651316333a1b2c4df06ca17f437d868306a21fc441383370d5d0d96196804d07020e0c1c2945506ea240c475432d8d06075c55442eb865a0bac8e741958386095418b819506ca4064485419584aa070c37d868306a2109c2e3896112ba242431d814d129606543ca87f30b6a23b4026832d0ecd0c5e12a81c30df61a0c1a8842707020e1466385d70b8e25844ae814d0c76252c0ca87870f2a1fcc2da88ed009a0cb43cc831705c2))) (q (ReplayFast.packedGroup 6 0xe14188842510c904860b6812103ca07840f192e9262209a442286ed0b5e1b7c3738865036206a48958327109a092c86992fb05c220f492f8868849721440f1885503ae0a041958ec3047a47da090c16d03ca07840f1931104d21bb437381b122560c9c09088d91192092c462412182da048498886ed2256078c0f08269035209c448092fb0a72079400c8527001218440898c0884e305b409081e526221b9c0f181e104d206c419382711282092c48c427183ca4c4437381e303c209a40d8832703521b7c86992fb05c20794138897b049624ba138c1e524be224443f824b85160a0c781412183aa02dc0b6837503c2078c386824b02420a14138839325620c3c98882690dda16bc04b912b057e2412138c16d0496048414281e503c63c0c1868ec282430c2c1af831106fa026c0ea81e103c64c4413486ed0b5e1b9c0d881b72256243c09082e911210486386834f0f3243148df879509be12743df841308220e441e3849909b625ac4b9862102421302125c16d04e207940f081e3262209a4373824b12550c461ba895284e31c340ea837503ca0a14138919f25620c3c48e804d129e139427188ad255a2562187c4df050a1b52138c37504e2247412782511a550afe1a981e503c2078c142870b03a63c0c7618e9d061e0c4415f82c122850e160b6837508520e121c9ccd5233e0e16211885a87070e0c45b84e111610e0e27284ef12bd0e06195834111490dfe4a3833712310df64a0832b125509c60f281e3063e0c840d886e704e10dd605985bf04e10d9629385350b5a078c407416d86ca078c118816d277e3b2a118c1e30462097e11982471b9908c60f192c082db0d9411888e703ca149c29a81e3010223cc2d6870b050239e47948ec11dfa23941878375113e097c153816c86eb0244214884886cb08c419d88e686a30794175d00105523e3212fc23111ce0bbc43c423185d6238412f823111ca07940f1828b1d9e08cc77e42eb85d60bdc46142eb83ca078416cc2d905ae1b743e742bb8dfa1694356425f84622394198833311f2460444f42418dfa35a2118c1e503c622ac29c8527229a0c7c0d281b1036a08c4120861304ab07944ed424186ae002484f423183ca0064004810d14a901360af804c838712c441d419f8aba082c890419d86460c7c2cd8c068333054c45583250bea1b6c14c82f722d500460eb84230b6200420cbc4a717f105c632a86610ded05a628b8c6c8287154c2b841159c520b24715410f8dda1b7c33940ff9ec20ae471240e18c4a15a2066d15f106e0e4c15d40cba0da3cd205ec16922c101360f281e30d320c9a00dca9515fe35d458d4017962e4db44dc40118e16466a005c0bd084e033400594190196005c008804d10f634a400d883e817b002c00880cd084e038402680cb03a250343f387e30fca1fa43f7873f21ba1d244048709021e06740cc819f023604743a188e304ee34a4419825f232e213c07f82410486168459d81710179043e213801100160744a0680cd002e481c083810f25fa002c008885f1a9223b2087c1d1084e002c008940d0fce1cfc17540e1801608c200dd2fd10ed002e00580110852095442f81c30035002e008842307020e0c59b82550036252c26f84e10016254200dc01107020e0c21184291ad6038400d885f166e252a070c94d0782218200dc0110e12033421381d1023a041c9ca400b870a0e0c4188b61070249ac8f180110a6e006c292800b022a184c0708423129622bc68a895a81c314dc29286130016006c08a829b18110046008801704aa236c0a180cd122225b44b188930242065ca2d80cb13020bf40704011802e236c2bf8143002214b44b18893021e0d4402680cb040a0bf4108435190ce050c488825512da0484066842720be1c342108bcb23c9043e46d8063021d070e26f83ca821f224c2138e17002e074412a814325ee258c1e080cd00360dfc0058381070a0efc33286711f8633ec09f810f0e7e1cc43f393fd1301050e00b814305f60be495081c2862f1c341be42eb819a109c09f810711a108c606684272831070e00b814305f2032c1c08385198e224c4b6811d032f03342138963020e50548b4414391b6070c1c08385198e0334213889312da073c08e81970096018c0a188670e7e09fc3c891688387005c0658713009a070c8b287cf0329070e0e1857f002d070e10c801701961c4c0e18629077219d429b852501c2184a0e1c427019a220c7c1853700360a6c1c08385198e109c0668fbf0706478c94540cd819a070c17540cd85d6005c2bf837f070203341df4197802e0e041bf857f077d03360258197107e224c0ea842707020e0c38493d7112e10a43f482310e66221449b80cc85d7065c43b42558866005a118c09b084a461ca3241c78dce1b120cbc2ef032d070e00b857f0ea9065e17080171bca032a0cac62905b905ae37f851081c350bc065401784aa005c07082f502d503861c28383032a478c0cb801703a20954382842701c222cc4a48231145220d2070c19701c2070c27e87568387065407092ad084e14dc00d852500160e041c2861102260a6491884a0832b065c00b81d104aa03840ca84271246229c0e386951252138441a87e70e7e47d400b80e104aa0b8417a8dfc832f0954382801701c2065421381971246452434a87e712521f440e3917905da) (q (ReplayFast.packedGroup 6 0x1cbe78182a91ec11cae74190571cbd176638485d88e0f38c41548e188c43046c08e86208df7040c71246d98a82184a36ac53f0b591ac67478a7b176501160228c1e8d5f15ec2ba84068d5b1c248da4281850247da0afc08304fe34ea08bc15f022d1a5603e859d045913ee5f284fb163a46045808b1309c228dc19d86948d5702c400e4695895a0bbc8e746918bd6474c88c4687885207548c446838066031c8d98bfc8c9f124c63a862b0531193669f83968c974c141f591e28c8f1bb436f86748947041c17784a3023a50541b046438112035231dc029264118863af81ec8abf157c9d8461b85e2208498b400b80162062079c00b01e518660058a1080eb002c03a460b8016221a2ebc00b286d171e00586908b6f002ca3045b580164ee22c4c00b245d14f6005922c8a6f002c9f24533801639da296c00b2821149600591e68a27002ca13450d80162dea275c00b1d15139e0058b6e89a3002c2db44cd801630aa265c00b2605132600590bc898b002c88344c18016355a250c00b22ad12260059052890f002c87744838016437a23bc00b1f8d10ce00590d8884f002c84e44218016422a204c00b2119015e0058056803b002c00e4407801614f21e5c4ad23e90f064e793ba872708cc6e74385993201fa1c0c00b00be3c2c06c437f854e3c1a1bec1cf23290dd60f1905a809b01341fd436589b231c20d9c1b311b90d4e0f281e124dd0afe0e582be86a302a4535434b83fe1ac219bc6f51bcd0cce0eb8c10862712d49ff42738a7209ca118c53904610c463868b32861b17cc268430b8d1a475a176c62327950b6638692ec8583002c12c812122cd0afe37f8b7c85070b9c326427785c2190a139c62d148109c61a5945884bb1bfc6e042318c5a34e2110c46b23b901260588048843b0ba4909410ba31e4f52026c40109f20f8200ac25d002a01348c0810a83a73cac22a8f228217074c085812103c651e490d41d3821607940f1804d229a048412e885104ea24ac10e89191d9608c476081d30b420fcc1f68221043e246c79183131e4d097600a8091021608c212dcc99261509560548760848308e46e4410b802a01348c0810a843b01348c0801482170cec0f281e3009a45341978918802b042c00a81e503c601348a68121043a087c110828303c63b2c0f2804d229a08c41f683f31e4e3c8c4958f2908460c4a085c233002b07940f1804d229a090400a810b123100560f281e3009a453409080150012096c04a8851061609d46e44241809a0904914812104aa09cc13b894084ab078c12a83351d81096e914804c84ab07940f1804d229a0a0c09088bb04ee078c760424183c6048400a8009012a41541208841117616cc38490fd0eda24c2120c3350461042e0f281e3009a4534090827307023b02026c2550482013417681210216087415f88a48217149c29a85ad04aa013418682ed0216078c77282490b4a24ac45d894124061e0c6564255861a0b640908255043a078c186810b28f23b0212ac5270a6a16b4090810b009a246413981e31d950906026810b0242078c12a891904e609c4090810b009a095448c827304820c341768f2f09f2249c0eb91fc84ab0c3409081e3043a3b8412a825b1dc909560f1824904e10906026830d021604840f1824111522294139921a8483013418682ed0216048412a8919240a1e04413824112810956176812104e632b43c68781240a095411e812104e60bb4656878f1026097418682ed26ba17ec1a8425d824209cc0f18ecb061a096e1fa823084ab0c34293853503c609542d68ee484ab013417685a5125501360f281e3063e054c02682ed04aa13c412d425583ca078c18f815306ca0204090825504e60bb43808147064219fc1868c8f04ba09c62d08eca84bb47fc0e7887084b7138c45b425583c60c340f0836504ba095418681e304b63b941248eca84b704840f1825b1d9509760f281e3063e054c040810b11520bb4026893d09d609c44808147064219fc186812106aa07841fa8f8d1dc23ab4160825d0dfe1cba186c2ed021607940f18343069a0dfc45588a8857f13cc490410b8216149c29a85ad057d042e08588d884e307940f081e306420c7c372942484ab3a4c11e8eae8217149c08581dd0a7207940f192fd06e21b6c306832104e20b6412a42ed8a4e14d42d682bf12fd0b660488230857f04840f182771d95042e09081e50a4e14d40f1830d05b20bb4085890f057e22ac47e85ad0b4a0cdc10e8ee4857f0bb4085830d05b2228429380150a6a078c00485ad012a0d3461e410b821614e40f285271f0a3794306410b861a0bf429385390c1a079400c81e30012042c542810d115609c2085c30d05da0bf429385390c1a0c44090810b04fa07940f18255115645f40f29281125d09560f280190012043452a82548217079400c81e300120afc434810b0bfe214412a88ab02190c464328121013207940f1889112f6073480c892b009a22ac18f89731176051c275834b0ea50bb618682d910da2454176897e85b307940f082f705b10bb644c8d3713060bb4214925e861f076c913430d8242149c29a81e319de16b4765430b914a020c42842bf83ca078c199834b10a222ac4204283865e0d1c452427186920cbc499424b83ca07840cd85390a4e14d429788d712dd05b636f81a921a504860b6812125d2) (ReplayFast.packedGroup 6 0x34220b0c42d26c64d940b041bb837610d467c82b519c1152e009822e886b10d40dd8289198a027c16280ed00ce4cbc67a825318290a26151828908ea152a2e1c7d5135d12964ca84a51331152e144816382c606ec6708503178e343428286670d611416622809f058a00041e48c168a0315fc84144fb8042142a0ddc54b0b8602fc3e885030a0a0b8437781bb0a020b7489882db0bda0ab433e85c526c6140c21a8d0d1a02342423e84fb022119f617086ef0376140416d85c3017e15042bf92a68a030b8428084348b870b842e184348b8b1b84377860f0db219ea2e1c2e10dde06ec0f382dd0a02152e15882ad1a351406170907d175110d621a8c41055a311221ac2af05663382218c0210219058e0b18d1b0546337211fc529239906d623e882482c70aa415a8cc882c31404281843526be19f4627409f836a1e2c5e3809f0f16058c05f81e70dde06ec16e81610dd2044417283950815027e0b181b501ce146c04f823f0a06338c25b8637180906d63c581b502c602fc0f386f3037e09bc21885030d6110c665b878304921e6495c8d6c836b08fc0b1863701ce146c04f81610a061ba4088840b02062b1c25392b71a45058e3c587d10a0208fc0b086e1035a10c48699275036a058a274c579080d06d62bf854a82c7058c923878a82c710c43c587d3037e06ec28181ad036a181c0b182f10d6217120b1c23f02c2058a218c78b0a82199c2a58209254e1bbc0dd82df0dc206b454143838a82491c2958580813f0e0c0dd84e9035a170c04f86e90f1615240df81b50f7a2fdc62981330b8a199c95384308f7b140c35886670f7a310409c8bd88f7b04d409b8be28707170c20584e90dd208fc0b087bd070635523dec09f0dd204d42838bf28dd308fc0b0937287071414081877108462b0204fc4e90f1608fc3e9850102c20e0c37985030dde0edc1d580e7017e079c2b4809f0dd201d42d4854b05fa018c89f8cb7197a32cc3c3c5c924b1152e11f81610a02152a374c78b076e15242e1840b09d2140c95386b10861027e1db84e9047e06fc0dd86e10a0606b40da86ef0a0a19ec35885c51aaa027c2f0806305e627ea2e1c1610221152e54a84e5162913a6892878b076a0ecc05f81e7047e058433481110816085477a8a34847f05842748459089a08fc2a583b30222314a2a5c4e908b20584088840a847f13a422a844d08b208fc3c581bb0dde311c6918bc719c6152c05f81e705ba41f414f8ccc8a971e2c26f85410cca184429885c3080113a63c5936302c213a4690846f0a9513a63c5936302c213a42a5c111189d13a63c5816109d24d8c2a583b517ea354c3748c2107ce351420283a71a651ba60df81ad0a0202040b380c301aa13844d5423f82c213a43c59363047e1ba469083f307ca30846a28d53080a34cc1d48001074e152a374c78b26c608fc684854502c21ba437081ad036a11bc2308c4f1abe2f1c86987bd0f820c8c82c92a70f0e30823e0c50109c213bc55c832b15611ef63e9878b26c608fc2378c4f1a1216a437481b5002603b4191822f0472322a11fc78b02c213a422c844d08aa08fc3de87c101da1f646918bc717511f661f987d900020ea41d98d471aaa101469a47bd88b2115411f844d02c213a43c587bd07e61f6400083a922e63134625840518911f6661183b314d11ef622c845502c233f4623824f20b2306211fd38907da0f946438cfd047e30623c5c7d309be1ba437085030a02141436087bd278a0f9400984450fb21e2c6b384551a591e2e22b878a8fa705843f887d327151fc6270850109de13b456a47bd82c21f643f887bd0fea13a63f984e910151ef66a884570f79202e280850509de2b0a3fac4050fea115c22684551a8235c41d38d2c8f7b35149b287bc8feb1fd4231846d0f7a4d946af8d33074e34823facd67273235023f9c5010a0a138456147f18fe2354c9b28d5d0f7b11c43de47f188ae35723ecc16109be1ba437087d30d8a4e2a3e9c1610a0213c49ac47cf8afe183a3dec7cf0f791f06205844d08aa1f0462947d18cca44923e7c40b18b611b43e0c3b3188d1ef62318c528f33352c611478b88da34823c4c671096d1e1e332800089eb19c4184416182c213d4682878709da138437081ad0a020cec1b88b928f0f06b40b084f51a0a1b843c384e306760dc45c547878a020d245dd44f582c2137c0da930b0a0a13d427084e31742109450344f58a02141427a842515b113d650084ed141d058626f81ad036a062c9b2818d02c21ba4370869d0d8e1b141f683f309ea1e1c6918cfd178e0ab4671478789be06b40da818b0dd21b84362818d0d8e0fcc0b0930b26ca1a741f684f5010216843cc87870f1611543de878909762f1c68182ad19cd1ef6280850527222e6a3ccc5010a0a34146a18d1f1aa612ec22a8b9b176e28041228d2a8f174d942818d5f0cca12da27ac5071a86347c6a98461097613d41c547899a8e12ec6af47878dd21b8407e8a690d8919f615c8d66886b19f421a8c5a8503075c140467d857219f21bdc03100660dea3c1ccb7046632323b6c4490bd61a2436247678b5216ac296475f800a44223acc01f24a912c63ac8a4309622d2a3acc4ab095a29223abc7c1163212b451e464f8c9e049424a47558a82199c1e747538c7e0e2c3d0879d10061c7428c47438d1a4e32398c19b0605)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x266a16ac249046609141e0856f0efe4dc41098cf702020b547728da91fda400c039868304523f840ce887f859a4cf216ac21303ce07fc119824507824ae46488ee31b221a0c76c933d05f60b54166809d1d9e0aa443f8ee70d6a1aec144488187e63b5a43fc2a90c1e3b9a43ec0310aa62fc23bfc77f26e121ee3fb87fd0e321e8c25f8ed907560e2476b456f848e09141e08def1bee15bc43cc0d719ed15be122824704be1a546f685cf10e2266c1038dc50aa615bc439c7f70ffa1c643d184bf1bd60eac436c3891bd10f061e0947710f60914436887110e608648e892b9049236a405b8879075a0ecc7f091911fb521e66d4947710f23fe2438c06326e119066f68deb080a37ba1e0d06b10f609144368249048e0f0410c857d19ee442ca178a671bf201cc93682af1ca90f06123824920d621ec1228061078215f467b910b285e19ac5338df8878341ac02d8061048e092443d824510da08444388df71bf233dc2c9836d285e1c4c2d683c10a8a19046fd4871980e01cc2948871045121ee122823310e621b443d857f10fa018c6c88881075a0ecc43f8ed691033644a3b88791dbd21fe05b91911db121f612482331dca097c67b83c122160dac1b6942f034a1b6c1fa83ed10f921ee122825f10e6086412482331dca21b403183ed10f6442c1b5836d285e069436d871307ea0f0443ecee109b60bcc511487b90e61dfc10c48798272358243bc63924d921ce835947726e121c600a801d040a055c146819c90db091443640c9848a0322437c0ed00390cb619680c890db08cc12482471da63ec495c8de28d531a8c3548f3490d700dc8f9481d8a922072434c869020e04244c348699326040c4d348678b8e20ea432c28d044e0072431ce0121763d7a430c5b709b1112e6eb824f1e5106f6007844a835706ac0de80d889ab171c26a485f956a2b94510485d97020ba45b1485b857231420fcc1f910ab4b9478f485390021eaa422c80f108a443a428c4090929213e044801c909b0f7c00e484b8b821322424c6f10dc619da1c9d1db01020e4c11d8ec2908b4c149c3484385723932420c2b91ff520fe2648298907b0ad41518f96907716641f048398b8e136a41bce29054e3c1241ac2b3056a38c2419c833055e0a7c71a48339c820a9c7c048319042209e78688258566386a410c2ad053e3bf240fc12301f50576009815d215a137240dca7f21864f3a40cc5fd09e64d72408c56b20ca15ba405c043007e07023fac0f90bee335a3f9cf33048e37e41f88fff0a0e3fb23eacfed075e3fe41d58fdb20061f5472a83c90fe3141c7ff47e180e6007c68b8015055e39543ec801d01da0a7c7c747d98072016401b847c8fab1f540fe8eae8fab11a41c5879d0e3a15ac2a993f10add07f61538f8f059a03f462a85610a5600ec10381fd1a2e2a2c15383050cc63e3c39c847519ae0c6c00391a900c91f4e0bc81c08fa3125c09281128f8300841bd47bd8f7a1f04740846d1cb51f0622a84571cc51ef68318e888f331a3c36241c980f207020c9c1c905de064a3c5c1db22e11e260e0853d06f5056e31384b50cf50116319812b23aa173400e84cb02b60702000c00100891e0e00092548eb300043ac455f8002157a0b8c00102e11ce6000941a8def000441c46f380022732377c00113691ba600089b68dc3000453c40f3800203ca33ec0011c7d196600086588be300048a945bd800216f22f7c0010e7117160008bfe80df0004037456580024b4a2acc00119d9146e000905c8a2f00049a045058002508a281c0010ab1132600085f0898f000496744bd80021322250c00125a9121e00084a088fb000485144758002159206ec00101b9109e00084868817000485343d18002109a1bdc001213d0b1600088108513000437b41c18002070213ac49f14bd07a60f484ad094e2c4a0f4ca35093e28da0dfd09b249106ee00081e10d6a1aec2d48565080d06b629585ef05be2dac8e641638a2e0f420b0d0b3097d039e17a84bc81ab00ec10591c4817f1994307409f8a461602000c289013e0b1405f816101aa0acc20580010f6203b408881851825035606a8d190492328206ac16101aa027c16286bf01ce11d42f68c8081cf027c16283f517a102fe06a81bb0512027c16280bf17ce2f8415985ed17b203b49978bd72496000205fc161017e03540dd8289013e0b14073800108162f1c66994691845039e06a81bb0a060acc31e8d0c817f058407380d5017e146c144816301fa141453481ad0ae21fdc8498cf1057a094461441ad8a063a3a0b1c0e706f6146c281840b18763a3c3f0416181aa15040dd86670512027c162816101fa4a9c0b1932d04a2336a0b0c1610376035433386f3037e1b8428181ad249a08241b8826f13a232841598c3882c303542a081bb0cce0a249538bc719a5035606a8d1b048a330206ac1bb0a060ad42e280d50f12343206ac2b50512332415c8c4501da1ec40b08451056a171404f82c5037e140c0d68be703d233f41d483f11a02305c68280d508fa030c4ff41e9856a2f9c0b084510b8a06ec0f4820918ce328401892111a0907a615a8be719d21e6c849816108a20a2466481bb098e0af41668c67006207a499982751941131e26381ba80a700c402945c58512332415c8c4501da027c1628001265e305a21ac0ed26ed05860b08d67056a) (ReplayFast.packedGroup 6 0x97c1a5857f0af20274203826f070e06c436291190e224c2414993c90582009413f434b9ab616d43888a47066e1e6212fc02d0192342c2c982250a7e16b4347807307e60914055835d002a098c132855d0016097c2bf820903de07c4a1793c9070e0f041a5802500390e1e35d855886973e1485c827fa82644fa12fcd5b228a0374a174225819200b41f98d0b048a02ac12c825f1fb23f442e78225077e0f146d280c726923aa41fa83ed1fae46dc84d8fcf141a44c425d848b1fa50896064802d07e6091412f8fd11fb2173c05583ed07ea426c7e78fd7044a3aa42a98bdd0fee1c6425f8fcd075e141c7ea422580e60fcc1f68fcf1a161d1c0a9835d044a0e1c7e68207080a442c4fc827f16fd097e064802d07e6342c2c982450156097c1a582131ab616d41fa83890f36424c24745b586d650bc0d491f0891f0f1424785ad0e22291c3cc86690139123e09d85450b56291c3898305229e0af46d5900519e23ac21a5c0c9005a01cc1f9825f078a0efc685824501560d74131834b043207bc1f6848321360bf4898848f08fa16d43bf8a671802148c14c88c68b6b01cc1ae80070dee076c3354483877e0f141f6909b0de644c21a5c07307e60efc2b3826504c6079c1e28d5b210e2d3c1a5913107da06fa1a5d3b71ab60fcc1ae80150916123c9d6847d0c023fd430c834b0e22183a12fc0c9005a01cc1f98d0b0b2609140558015003e1d1c0a983f504be0eec24185b500b6084400e875d03b62da4076818a8ebb005400f801d0e8e1d742d692ad05260a34262840701c20c0a3aec015003e00741fa874702a6096409d854504de06a40db818b0c1603b489f83230dca126c25b86370eba0aa422d8f888b6b0d741c34483819200b400f8d0b00e61d1c0a983f30b260914055835d002a079c13182650b6a0e1c103910b078207cc2a2861906961aec2d643c19f0a03b407c913f19f60ac47fa43878e8e356c0ed875884bf0fb484d83f51a1601cc3a3815307e6164c00a8071075e4aac112821104be16b4956829301da13148c6818a84bf00f40a980150a3e04ec64a826f0b9a06a40c5860b01da4f345b48302844b4aac1d7803d00e2007c039874707e6164c1ae801504c6159c89882070906442c0bf82250a8a18642f390b6844b392489f40c9844a091c1228def04be37a41d983ef0192141c6fa425f805a164c112853f0b5a091c12280ab06ba09641c4879b0f4a424c396825f1b0a031c7cf8055006600c46f58dc5075a156c5f78265019204e46f1820901ba451212fc247048a0ec46f5825f02ee371212fc55d033e082c6ad914505f250ba112c245048e37dc0558def044a37a41f78df5070e36141da825e870f09141238def0d0637ac1d3825f8a0e0322112cdf70b9e08946b98dc4844b37dc12f835f0b9e09646b283890aa21e943ce8deb0ee61c741438573018e18dc6c2807125b2089212fcd5b03de37dc2e783890f3a1c742b98637280e089610393af1bc500b61c3853f048a097c0558015005a08948d483c11db900b6122825f04660fcc76b8c91070e08cc122825f07da3b6c1c4879b0e3220446c880c710e23e7c392855d005a00cc76c83ad1dbe04e476982091af2356c8a28b1f210d2046119824507623b6425f8e93033e082c2ae8d5b169e45121c3c24504be02ac00a8387044a46a476e813b07830274a24856100ea1dda1c3c24504663b8c12f80ab070e324444085cf06be09646b98e93071235943d2879d0aa21dcc38e8ed9050e15cc06386371b2201c410392d9275e3b4a1c3cd5b048a08cc12f80ab231e0f0410c887b042644c40f78881070e0f14379c4b506050f0612282331dc632442e78d5b04be02ac439820703de2d6c76942d58ab2101a055c6f310220f04104820d05aa02ac124824510e21a5495c8fe71fda36a475780c710f121c6119824519223644063887090230f0416a86f301560d5c4089443180e14a4290859b01ba1602408c3c105aa1bcc1248233048a3b9483581dd24520dc49be866d228902ae1238249048a097c6fc87690b2614fc009822b14ce02ac3bfc2fd05ee02741ab8711107e1df2379c2d5049209141e0877f05ee20443798213267a21ec95c8da91fda400c3418fe090f708cc1228c911dc636443418ed88de720441e082d50efe0bf404e83570492091400a801f00c6081c02d88730d2a4ae4039866b0faa08a400e8b6903b614f420c80f10de521ce1248233048a3b946488ee31d260fb42a98edb10f62f72408c2d507821dfc17b8247048a097c6f78df70d2a37b440882131b0a4cf43418dea9023081c6e2855310e62f723bfc2d506ae0924122877f110a41ac05b89d7020207740378bfb0382029444192b901ca36a47f690031d5e154c01891b31021220e1248233048a3b946c88883254a0fcc749934b1dad2216124824500e241ac06880cf06e21b7c20f88830d2a4ae47f38fed1fc210148328b0c9107092411982451dca32447718ed907da173c76d840516191dfe1238249048a097c6fc876900ee41ac2b7c1dd01b10b56124824507820b543bf856f26e2082467b80b710e21a5495c8fe71b523fb4757887980620144391872d0e321e9425f8fe107520e247ed4871849208cc1228ee519223644749803100a21c8c39687190f4a0e2476b83e507523b6c25f8ed88eff21e42b7c20d10e2)) (q (ReplayFast.packedGroup 6 0x516a480cea11eb63b1c7a8858b1e8d21665c18a5d171621645c2487b8122470443d48ff9642129c51f44eb89de13b454d40d389d6034a47ecef10476382247dd11709b90df608e837c91f338941578f1491ef3d041548efe91eb0d640e048f389c22b52478c0271d2112061c48551090123be17a8afc91db147c8ba479f8f3e0e223dac0271d95162e2c5806d080a1ed425f48eb9b3609446ca48e9804e235679482511ebd08ae2cd822a905f235441748e7804e28d4518915b142d239678682511e3d238e0138c0f04a632ea470ca3105e228f246eca3f05e62cb246dc0271b1d23660138c7d047a32ea46bd0af210523561a0834d066a2dda468d33b01ad0aae79a82ab1c3923261288f6e91873cd415c8e1c8473009c11c8c7c9183009c11c8ebe917f009c11c8ec2917b0cec1a38349157d112e013844a848322f41278027048122de63288b6917b009c96048bb804e3c341278dd29173009c6688dd504a63cca3eec58b0fb922de0138cc318f922d6013905a80af034402b48b38b221d82458c68305b522be34a83f8915b1a0c16f48a998f642dc66546979462129c58046938d2e1a4c35748a78a7e225a452c50321a1015e06782c500ad228e3618e889143099410745878b0e13c42718ad2913f1bb436f86769137182c61b84a085270a4c00e443b887642ba44cc52d0ce5225e37785ac8b13021c2c448938d324de2448c54514cd14d62d585a90d05149e29a85270b590e4e3b48392911f26cc172898891170f643b041c383a2070a444c7710ff229ca443d33d0425221625b83c291070bdc10c488184264cf41df487b83b2062243cc4750a3521c668981a910e121cea10844290e33f8c294851a90db1a0c1444843877e0f1425a8b3e90231c3c28247fd88ea080a3fbd0b90c9d1fce23787bc88e71ef4239913c8fe3163c349840685970b2c31784068fc3138c71947d58a6208ba13ac27514ba129c5c14275895a09d208fc1d1023d1e8e93d91308eff07444c7477380ea191a193d1d9064e1a64221475d884627ca10ec21d1b1a04dc6d946f38942445a366c815270d1b0e234846b08ca4092341c6310c5a101a252ca0b094919062db84da8c331c3c12c81210cae16f403a45998b320a222dac5590c21139e347834a8983195c3318288897b023c00e44bb8b56120a135cf9104d5123e2c9840689070964090835d0b260994119439986060d2e32e866f05110cb603b80b4850f415c7fb846f1ca1097e00a84e70649092663187fa848f14b433a40c1818237ba122c073033b067411440c1818a03046d34233844a16b210ec13902663a12105c70f0d8507f60d881a9031505de37286db0ce904ee09d834306822b3a09dcb8b069a2ada064c3ed2136435c08089d70112023c1df83c5008e44c400e848b096a03ec24790750431010e039804324d90156039859d221e192c1f0402d9ac60d041a18a9a804f02ac00a824504660924123802d1bf23b9402a80c9014e07f4137813b098a029c13786e700e631fc0bb8fdb004e0edc08080db064607642f6850b151505de75780b704b205dc9a58da883fb02ac064805504920914119802d1dca091c6fc820b03fa36a47f68265014e08743b0841f075a3fe41f587f0843b02dc10e91911fc1087603983ad1ff2011c05b8015011e1c9400e8139026a3ec472a820901de1de2064c05504920914119802d1dca091c6fc80ab01923fb41058eaf04b205dc6d48031018e3e7a0bbc3b10d9a3f82064c26302ee36a41ae8fed0192082e7ed83f11ffe3fb41d9821c8193031c0398f9f0e4a032401980431fc239541d681351ff105de00f820b225d01560168249048a015475780ab04b2091412490030aa608cc77282471bf23fb42e78bdd26921fdc6d4909302ee3f843f083ab0faa35cc7d1405580aa09241228233005a3b9405582471bf207f41438fdb1b52400c7f686831fc20fc412f8ffe850f07f405b90031fda435c2e7900304b20e243d2879d0ee61c74143857305e218dc7d88ecd060507f6131835d0076034425e8e5503fa0abc7d8404380e611f40bf80430979032604a926d000e395454582af054e3ec41cc8f8e80ab00b405582450492400c7f682471bf201547ed83f11ffe03246d486831fc2097e1d3821d8a0e3fe2064c3b50fe63fe202ac5cf03ce092412282331dca091c6fc8259071235943d2879d0aa21cb43b9871d1fc215cc0648da9018e26ec02a828703de08744ec40c980e61d1c03881ef040e3ec48858b5a813b3ecc15c8e3c805b02ac06480a7048a005401691f104de04ec04e84c50c0e1ddc12f91d101ae0cb44d883b9076209fe3ef81e8805b0324016859301560d7400a826504fe14fc2ae85ad044a160403191d103e204046858073090509fe05580c904be09fc031821903de018c05392b50695120e88c808f0b560074149840686970fcc241427f805a097c05580c904fe0d2a247c08f07e6130484383be8783210c7f7434ba1ae01cc6858015011e0fcc1f683bf078a426c0239131210e007425a828d203d09fe0398d0b04ca029c1ae8015003e03441c081570dee108407893a522324df212fc0c9048e09140558df701ae018c6f780d70b9e01c440a8deb161a2ff432087fd07ca1e8c43642258a5a109a064c02d0192342c2c982250a7e16b434783f507e60914055835d002a) (q (ReplayFast.packedGroup 6 0xc3422382df097e09020aec1ab0cde197437785ad0a460fe402f84b500b226c41a9866919320574009884701f60b34146808520fe2432423c0f90671057600e84cb222e03cc27f88fb02ba41fc06545d18ffa04341d7847f108e17444b1888f8d7e0fe22e8c10d08fe174433488268ba3043423f80ff075e12d44aa875f093a0fe426f84f7088a3ef42e88970908f11fc42382e112ce32042f6883305c204341d7876f0836106440a81b7190a2d6c214888e92cf1ff408683af08fe211c4b1c2e10c8e03fc20c876e91c314c44b64847917604343fe847f075e12d424e865d0cd20bfc1fc84df01fe1dbc20d8419102a06dc88e82df088e3ef44b78aff06662c5a3fec6b9061222ea35cc8e105de0bcc583467390220bfa25fc03b2626120e28287fc84ff3d647a78e9f1eda3d1425f9095028505864238f04821b043435c89b112c60eac3ef81e912a104360138483021a09fc0b0455d83ba48d21c2c111227109fe4b186b9021a26c413f42e9802a109a086c3b107760fec1fc89630d7232640868351235e1b9c08786bf186a4f4a086c6b912c600f4241805f0aba043464a852903560fe459f86e10a3e16b2113cb5b08460ba2086c3f91362486461a8679021e19cc5d28d270e260bfc1a980450b9a24f40ec8385003a043411389691185157637682552591120e4b380d50aba258c2bd83fb090609024b3c3bb007607844b186b9136206ac84392a50ace017c1d88629014e426c4fb849701e6259c0f081ab0076017c84392a5014e03cc4d883b12136159c4fb8629092e28241fd83f9186a19e45d282cd117a0aaa4b3c0ef0861258e3ab8950808b01140f2819a82c33d6479d8f451e9e3a7c0b083888d73009c35c486b932e108c4c846b991721ae4011875f12aa019401d803710d6258c2a3802300ca00dc01d83b70ebe00544b385ad05da256c4cfc7690481259e011806500760eac2c9896692c7151c00a899f0ed2256c63d8962933f1d5c45a46b98d720fea4c5c59b0b2e130235eca6704811ae61fc898b077611fc4cf8cb10a7e1ae435e80fe933f262c4c9c75f132526667108e23097e384a4c9c5d10edd1af6329865f0d7e225a2e8c419102a174412046b9902e451435c86bd116e140a4c5c44b07f224144c2c5450d7e25fe15b85ac920b00f403280210ede0e6c44cc1e924d121b64828e2c909b426c3b7470786b618a4377433986721c1a40fc70f048d1ece38786c48f3f0d6c43647378e1e22622cecae11029059670481651d05120678f8f0f1e2a3c7478885c9090115b616b881f1099090e78f8dd31e1e3c5478e87b31e220e242e485510f3a1e7c38e84030ada090c3828ebf0b3a4e1c03e8401009a13dc26f873712fe013c9a249838762511a4c0c5c9274525fe5128b5114c125f637286db0ce525ee24c8493024a29624bcc4cb0add25de6ec82531edd17e637686e70bf213424bad0b3025d25ce34a880e813f14ac04f42e994662b9c1748afc88d74f1c2358f3b08da3daa48fc70f123d11ae23384631e790b26164811508d63dda4b8c437085225be02789e692db148c2d6496b83d2416a4b4cd271fc603640ec802c92cf008c1da83e500ca1f7401c827e92cb1d5c82d49638ede49347ac427784ee3e5478e863f1e412586a1f83f892bf2b1421289ac857f2a5c59582bf15f11dbe9d5876f08524eaa4aec4d1083d256e262826e92b337741278f3092af4c6c01d9319014e09b2155c2ab1df92556003912692a74a942b3810a92a3009c6ec824f1e590dfe1bf8e2c90cb069c0c340439a26010a3ecc1e310c9003600687d8837716ac0dd415f8682057a1e5c1d10795002e00a800a929f009c86d494d804e2f4a27ac20d09e921c613188708c87028c3214375804e0dd2299c5370a65252e0138bce9293009c8ad4489802a122212bc02704ad251e0e590e08f331c443cc494580c2016c4a1c01500390d9e013836688eb079c23a494194a61f7a49fc1531a3905161a181448f8f073c3e345e382ae178a254c285275107ae0f58c7481cf12a4073493d8c66475249dc1d71859145e2c68516926f009c76441839c360ae4790417d830605f43ac47dd9e8a3b147ac8f4f0b163a7a034cdd31e1e3c4478a8ebf1e2601a43ee4935a15e07ec984493385660ad472348c9804e232479640b5816a0702498c0271c5e094c6db48a388c2228a361c9310d863ae2498d01d204211c472e47b39ba63c547878f111e3e1ecc78941b59d463d240da8f669147119c451492f9c360a9c77d492d8d623c62495cf410572387a490c5ed124122c616d944508410b5e45881e105ad0e1600e84cb07091fce22c87f320351496a22852492530bcc5c4492785e20bbc53a48cb81ea0702462c8c505c6232a492cc0d1ca20a9c7c549238812125a239d13d08e645643de485b8c4e1922165c2cb05110ce607e885a857f0ce415f49218bd603ea48fc52d11321ad4144408d810e023400e491da0d2246e78682af1c39246600a80748b1304a42c449178d1e021248ac559248d11263468288835b2e340d68448922347ec30a404586b6011223ac1ff08e9243e0cd92a5198d128e0e784a2866b2dc419a8ab6921b3b047948e991e4a162c79345b78b6e135a485d2ef152924261928157107e0c8247dc69911f5241e1ad8421003a070407a82de920b0ae47bd49038236) (ReplayFast.packedGroup 6 0x1de427a443d94b2133c009925686eb03542248059136201ec034859107be0fa423f83b10a7e15d43ef852f087a234c1ba452f88d6178223fc3bb0cf24b24324847f226213d60ca822688ff272490c43df87be3c62224c07b00d21ae478c885507bf0fa41ef40d580f61dbc0d6844909ea0ec440a80d51c1a100c25f86b90af6005403483d7080214b423f891d12f607a227ac4490ede06b403d83bb007a0e6c032802109ea07a41578e2889eb3c6478e87871e3d121e78c8f0f08d2386a224c76f00f611240348591002a14fc20181ad0762205406a84bf0d7215d421e8403035a0ec440a80d5097e1ae44aa875f002a212444f841f036206a4243816c897f3c3c7888e9712ea0e22224c06900f61dbc0d683bb073a0e6c2c8801507c219e4220c545087b01d42d643e18d7224b21efc5071e3506d63888448835b01c440a899a80f706d403d81dd246a06b21c9d4630ab10d4e2ca8598836b009c4aa807b035a0be4034876f0806167498c81b50cd20ed41d784b506a60f542228fbd02e60ce4495829507121e2c3cd8719070a040c710812f1c250e165658429134d06d603d81ad05f21dbc2ce931912aa01a423f83850cce0ec42bd83b706720a5485c83d712560e243cd8719072649a40da869520a90e4e1f487990b590e1603d81ad05f21dbc2ce806909a611fc03d81ad05f21dbc4aa80150e260d5c03483bb082a0e7441f83d707aa0ce4260855912321a6ca1f8b691df106b6013830500f606b43c283b90762027c63a83931362017c87481dd12f203541c280ed05be1b741b8439387720c1463a83b908fe027c1c2c6b1248e49a211fd0d10e221ad428141ad80f608fc0d68247815215ba0d6c955047e091c1d7830500d20f5425b812b0c6606b21a9c955004210c4032803727c6107a11fc247075e0c1403d80690ede017c25b856f014643a44d8863309360d4c21e80f907c208fc0cd4353802a25e2123c30500f601a41a9824706fb0e6c926895086a701a43b790e903ba15bc0518353048f1d5c12383ba86a7017c02c89b100d20eac9528045192a14bc980801d051a483c4b2424787ca383203dc02705fe0c2412389b106a6017c02c807b0af60ec431483de848f01ec1d884f5076e0c24333856b05c2091c3b7881508fe44e456f8aff162e28d44dc85b319ca073c10d90550ba501ee013807a848f01c44cd88150edd01ee18482ff0c520b84034804b088226c402c805f06a601ec8d783d928ce0074123849d0cd20ed41d79447102a044488e82df01f20a347de8af715fe28d4589832906f9091e22089b1061201eca33806905fe0d4c1ad82470cc620ec4254247888226c4184807b28ce0b8417f91af0c52043c5d29447075607a41c2801a80f70c2422082ff00d201ec33483b5096a1784123801307ba1ec42228fbc848f0ed4334866f0ba2091c08884f904b5091e25f925a80f70c2422082ff136201a403d8663048e004c1ee807d20b607a473a9218848f26c41a9805f00b201a400e85d110ce212c4d8835300be016400e80690ba2219c1ad83ab048e0e4c2004867887a486203dc2ff061211044d8835300be0164034897d021e219c00e807d235225ac03d893c90cf0bfc1848441136201a4433884b075644c464a930101f203b406685e090cf1f7c90c83ab01de44e42f04441861201a44aa876f07aa110433483b5096a11fc2228fbd08391106034830905fe1dbc00a835b0882198c41d8c7510970eec1f281e912ed20ee20a839d07361564a1f87fd83d23832220c10f120a0eec20f80232339107658b842913710f7e1ef9447102a31dc26880d5003a0a4614882de87bf01a418482ff13620d4c02f80590aea199c336862906b6107400980a307be01f407986af088210c4166833888830d6c76e884b05bd10762ba857b0c5200742e8886707b61abc220841c8ba320ec6178504835b20540d6849a8a134c2c08844d387ca25ca25fc4cf1f790e4e1a9862906b616442a2894107260b7c2f6943f2102157c48f936a8727159c898943f082a1562123c3bb24fa27dc269855e82ef1564a1f40bb81761c6a086c1071de901a6013817700d204341c982af08fe3892086c06902ee0b84a3b810c82db0abc1588e30821b01a40bb82e1021a0ebc3b7841b02da10620bbc06902ee3c541238393a1d215bc051839310c5091e08683b51e6e0e243cd9093075e3d0c12383050cd211fc07f4247857a091c0f68e9c848f45041668e25054e3c0a0bbc10d076a0fec03481770ade43a4051899e82ef04341d7899282bb03b47c24069804e04341dc80690a12043206ccfbd088e0ce2034c10d076a1ff40ae870f00d20b84447864702ee20442d485ab118a091a034c15d0ba21ff425f810d075e26c40d580590f62044400980ed03b24ab406c80a711f635f403448fb83b2197417f82df21f61b8412d44bf904e174408683af0ffa32646bb866912560e243cd871901fe0bfc19c82cd1332230c19d8bea82bb17444d887fd021a057417084bf075e2cdc3d880ed046e089c83044bf897e211e2a2897e897f174408683af166e1ff425a815d05c226c407f85e11f7a111c11b822682bb17443fe88bb05fe0574086802113620d4c32e81ab00b21ec408880ed01e60b7c053937d239905762e887fd021a12d40d588bb0cde19a41d789b105fe19741fc815d1f7a)))) (q (q (ReplayFast.packedGroup 6 0x189c36786491039011601b83b5075603cc006805f01a20164037801f05fe011431b8156806f003402c805f010205f401b803d0602325c14f8c9a807b033c0688440806f05f4079800d00be033c0688059003e020461b8037007a127404489430bde03c44978a6f11cd00f6037817d077623e401e81e91c520abc78c417d81e6003402f80cf01a20164037801f05fe18a40448015120d01160cd80450b9a0794905801c807b3bac1cd85e1044e121a01bc37d001b017c00f8065006e00f403780f306c6356c0be827f001a1bd4658841f0edd09fe02f801f00ca00e40ca83631ab625544188b3d123905f6079836304fe0ed417f866905c2127402f801f00ca00dc1b18d5b0ebe1d1c01c835b08fa05f492d838195fe107418b43638ebe017c886874684ff017c079801f00ca01bc6ad803d00721f7c31b83bb02af0f9c0f4827e80df03cc02f801f007601940689235004e03cc02f801f0076019406780d12636078403783b5096a0ebc1b1931912ae448440a80730a3e14a4295801d045e1bcc07881570c960154048837307ee446427f4373a232299a1b1c36300be007c01d844886c7017c00f803b00ca033c068931b0cd20bfc1668373067101be079805f003e00ec03280cf01a24c6c03783bb06c619e462e91050a92120c38784732632255c1c08a6709424f340f48f191eb23db44c08f6e88e703cc01d836300be007c224c065019e03440f085ef109d0d8e02f801f00760194079806f019e034498d82ff077631d4166837307e620dc13a92590676048e83288e880df033c068803b2636007c84392a500de0b4c0918c5d070101be95281e100de070400e815701ee0d8a079c44901e611cc182947688e7009c35c805f089203cc1828c9b019e034402c801f1e1a11cc3e0882488e7005464d853d011a070407480f110611126079830508921d7c02f910b0e8d11266ad86b901e60c1464d805f003e01940068826888b32e425b4425942610945d644159c4a0f861598f2881e7009c1f0841500b251dc00a805f0d72033c068835b003e03cc3e08826882b0f8402f835b003e019420a800d0d72209a1f0c02706120d6c02f841500b2034406783e108830b143e0801501190f8600a805f0612105406780d100b20d6c04083e10026226c07883cf0d6212dc41b443180b20f8220ac05f06b6007c00a875f12aa01943a38421006e00348b681db098e1b74919938321624a7435884b724d10f8602f801f109d0f7e2048497075e126a078c0f111950f76248848d07750f662e48f1e879f42ac1d78cc686fb024402f4375803e05e40bf878286e70784169878884db1bc4371867a84b711cc3de84710fe5091e34785028487129c5a24231945a0b8c51841f98a8a1bbc35a85ac835b387c22a8e26835746dc8584183967a17b40b6c0f501e223d414b412f82b607a206ad3250aa63a6a03dc2b300e30a9c77e40698e1e19d202fc44b004e017c1d583b700f601c406a8069048e511c35c86ed0dbe31e2034c0d500e226c40d5805f00f601a409790e909a504be1db86b906fa00ec1da838d18ba19e488284830e1e184c29585ed046e448206ac05f00f601a41f2885480e3017c01183ab076e01ec0348065076a00dc1f289770eae1dbc62e841e80bf01c41dc802700f6017c06a8071048e0ebc0978de512aa060c0b6942f0c1d060e8858430825f205412384031e1e3c441c4879b0e3204bc74b9141239a4c6488e851f0a52107c0d481b721a60dcc16b8711079e060a06ac07b01aa017e01381ad00be01c403d81f90d7206ac4d88c9917f6076403483af102a511c08885950b76191c64288c507aa0f841ba840083f306b402f807100f60ebc2018815288e447425f405f80e206b4121805f00f610040fc87b10222004c07684fd1f0a0adc02641f9855e0ab470e405f8d7226c464c81ab00f601a425a83e906fa017c12d811080bf07841f485e100be016492d854503f209b4009822703f608c4a1f437d89ea1ae2136c015014e00741ee807d088a46a476e84c504da17b42b64243835a02dc038849d00f601a40258f0f07121e6c3e28c0306fa0ebc121437da70e12e403e81e31e1e209c1f480211e36016400e860b01da3c5c3a28efa835b01c44aa807b075e1dbc0d6881502ee1ec431b806906fa1204157893086fb25541d781770f6200542c8882702da07e41ba85bb01c10dd6220816c83f34c6c8e6852b037632020bbc6b9117501c6038807b1bca01ec03881f902ee0ec440a806912e6027c1d88015099a107c0d4836a82ef07e4038806902ee0dd49e0859d12e505de038806903f20eec00a839d082a0d5c03d83750e2605dc33c437587760df40fcc07100f60356a3b876e80e307e406a8071102a4dc206ac37501aa07e405489b10bb606ac64c8bfb03b201ec03483d907be0f5c1ea8401089215d41f088d31c1911261dd839d07c2078c469905a87c301d427f43d981aa07e405489b10bb601ec1f0437581aa017c02c81ab136232640fc8bfb03b201ec034837500e20054a2383bb099a1bb436f85bb013e0f6433b8fa1003a17b4522437580d2164406a81f9035601ec1ba83df0a8a16b421ec5450c0e005435784d1123d0f7e33c889f13050dd635c83de83f3009c06a89b100f601a402c844906ea07e4200843d07621f7c3fe443d877619e49648649087a) (ReplayFast.packedGroup 6 0x14be53a82f114b9147e1a192c689eb1c044884271937e09c44ce44d39e6a3ccc3518f2e899f07540b544bf86920cec58444b3882e0fda0b4c38902d23592248c1d50396261a241c2e314a111ce2b2844288732304786439587e20f121b7c0f105310d9e35c847c857727047d5426da0d211cc1588f3484bb0a2428185c08497023c427423d8d060b72118c2890abe18d20dcc1a706dd05168c1801c8273438c53e412f8b52101a015c38f011e00aa08fc0270e3d00460088139276a004409c86b9025e047c51e81b90a76285c1a382af028904260848a34837323741a485a50bfe3fec6008ff8823f004409c86b9025e0bcc08f853b15320d1c08181458222394208fc2f311ba0d242d2811f163104e6250812f80221d5a029c553256d00460298011220a31740978139102208c429d8111028a28d450b8347021239420a2c811046214ec08882e5072a0ab47284139825e014c0088679028a06e451d8a31147e169426387e109be13c451c813918c2285a0dcc2ef160a2c242d2834904790516008867904da317438985590273298c1e2412f804e3c64029c0110cf204bc2fd813900a6051451d8a31147e0cec1b3878f0f26204c4048d2f0a0e0aea0a2c2ef095a2bfa097c70f025d04e600886790bf604e40a29295095a00440dc856c843b009c78f41b9908e19e209cc01100a71c4c097401180a6004415285750af604e41188629288a097432f821d0c0e109c03a84cd0371087615288970496009c1778b05043a2c2212ec05300222702118ca6f0461092e5188a3f0872131a11ec11f15fd04e60298011027214ec08882ad055e394209cc01100a627043298713054a009c2bd8897027228ec51f821d8b4a3dba09cc2a50ca615ec38988970aea04e4a2284d30ca65114152857b0e26225c58f85ed0d5e06e62cb88de8273124410e829f20fa3e62029c4a1002300440298139047a28c41718a2d06b606e211eca6f05de0d6c1258696827315ac390889f027228c4171833b145a2044241928503d104e6537813905de1a5c582928515fa108c1588dac80a71c4c1ab8011004e15d42bd856b00a614ec2b786530c0e07a494a824b047a21d4259423d85ca12b457440538e260d5c008857b0ad6014c2fd8653112e08f451d8a3f03d209742148423131229dc519425d8b4a0974267423d827206e4248821d20fa0a7c6cf41b9849607a2029c7130e42227c33b85050c46189c46988ff0a5a0d240298a3b0a5e12fc40688070fd6204c65492c5142e32d451c405385ca129c57540118a3e009c2b58053047a07a494a81b9095a21d451880111466144c18941b98ad62bfc46780110a6e2c2c28994670372102a11ec0530a3e17ec11e8145947628c40a28a3e847b4a5425680530a3e2c6c25685fb028a2bfa029c51f0ca6009c2ba857b0ad60d5c11e88751476014c303853b096701d42138a35142e14bc2d784ef266d014e11e8a3b06ae147c32f86530aea15ec31b8a3f112e0d242d28da303d211ec12584f51d4e014c39487d709664a349f38988847b0d5c28f865f0ca615d42bd84ad0b1614ec4678111152a01d421381030dde165c11e8e148b174a541ab851f0ca615ec32f8897095a15b658d83490b4a3ec211ec23d1c89147e28f87130add14be2148423131228cc1eb843a8a3f212444f85750af615ac2978875147628c4386833b03ae147c51f856d084d14be297870f0adf19dc2b6c62703d114be0e884ad252a227c57f82d9004e15ac19d80110a3e23fc1898b108a3f009c8b4879310121e3c40985a5097e174c28392628877134412a4145804e45a43c78813068605142838d2e849715ec1258eeb0eea42bc21d90ab126a4e0c2dc8693081513d684393a50fbd134e32f8653084e156436c44cfa2d6285a263c027067644ca15dc3490576252a25fc0270b4a175215dc6d7057512860138f188923124417292f089232bb42d28af0890f029c7f14483804e28fc51d8a33146216940eb85b11d69120607a832488ff03c414d447d804e2392239d0691e19112614c90b9279911062688418886310a44de442589de13b447943d9a0ae0f64232891287b3415c49c872a850f0a1c7ea43b991461b0a1bec81518e10a9e7c382a71c990dd615a8cfe86c71094211842913f90c0625a87de846714fc2ba823284ff108c3e5419f8b6616c4550417da1c62ed20abc4a7175d03ce35d86b50f3d01962df8b3e80bf0e74a2b4059835e219201ed09b226100e61ec8f1c806f21ac2148e3a801b003402f83b10072005401b403986ae0d740ff933526e232c46538c7d11b2162c1f68caa806f0034079805f003e00dc0d380d10ebe25540328747004e0dd401d80390cce065459e88308073017c01b80d101e61d7c3a38375001a009c1d883b9034e1f7c44c4037801a03cc02f83b10772007c01b80390cce194c01e8431002603c42f78a2b033e009c0ab805907da1ed20abc01318fe1a4c2e5405983d21f7201ec00d01e600e4333805f003e1d7c4aa8747004e1e0c1ba8153270620c201cc05f006e007c01c8059007a022400e80f1118d00e602f8037001a0ee407983b7003e1d7c032874706c6009c1ba8039098e44e483f88c280df23c475140378362033c3ac400d80be003407980d1246a009c01b40458c52241a01bc0f300be01bc31b803707560ed402281570cf2)) (q (ReplayFast.packedGroup 6 0x4b5c14d88c68357045c885815d8222027208bc0030612356c13640af8a7a0632042c15d0225000e0d5800307de0fcc1d393770c7612dc088907b01d6126c663818d0dca1bb437881db073220ea001c1ab0006044203ec34706760cbc5564003800646040d5808502fe022c0bc802500fa000c04281ab02fe022c01284fd038e02bc3ed8d0a815f488c7c288652576208c05792c2810b000c8c0800309fa41e40e381ab010a0c0c1208895115d021627e907b03463e140768865223e4aec2fa811704460df44a28218800706ac001811080fb0054181835b084201f425b9375264218cc42482aa80fb0c0c0f793750db1000e0d5807d0116009400188e1002a021417b805d0b7212dc9908409052e0e6c45d408582fe05e4012849d06064dd4990884a80fb000c47081ab048201f417b805d0bbe2da4042407d8482164c36a800311c206ac181829907f2443c03e869502a607bc25b82ab27be03b418d87b116820d9214cc4f9096e177c8968769079e1aba14bc49b03331b748b6417b86760cbc1a48b76800723840d58f8501da0174687800302f613ec82c821907f206062c886d482f706ac7c288e100ba343c0018c5701da05ec38a84b70f6218cc453821882f74b640cc92b92429000e0768111096e044c0bd818109f2210409581c1107e000a0d5c36f07de0e9c1f28297038e20ec46381ab06060d5c38887990e710a5e1b784b70a8e2384a24936b14ce228c41d82f7118e0a64240829691471c5441d830306b6471a1b7c8a306ae027417b836f118a071c38887990e72231a465c18f0126062c29e83a3077d2316470836f1146027417b8375117e009c0b948bf86ae076c0c581b102a611fc463436f896e228c04e82f706de1b4601380ff02e7231c85c8fbd02e60e140818e31056a38721b7c3f507d20d5c27e818703b62384368836f181222ee1b1867b114b009c1a48f349147228c04e830305c2127445283ed118e06ac83a83af27012296013818f24b602f41c29419156d228e01384b701fe229445188c2914b03fc1fa83e909fa061c36888c306920d8a451c3470676501421489a2913b231c0d5c1ab096d226e074849a91330ebc1d68218911f41dc7dc488ba21e0902443c5931cf2480243ac209040e0f122a5c54b051121ae45f8f2890cb33dc136424f9e6a093c6f0480b90163a9242ac59324023f8c1b78e788923074424840f585320a5c07a911284cf099c7f1484fa34e095a425c35b1f0a165425b82ab203e18cc0958849965e02d2420c1ef1dd5027641889330139162e36e858a907f12dc1cd84448093016c0fa8127009120f63f8832490770ecc1da821890630abc15682b11cad16662cc90ae83ef15e40fb82148bef22742fb482d8742124a413ce53057240022ddc39d0b761062412c35b05a21bba2fbc8411ca10b262fb80f91049045616481151ee211c47b5471fa1364a9438f4825815a203626887608173106420d803f01710ce683a833890170ae470948079d06413422f90408dc74d840aa86e280e301c470e47fd840e44723f9c55318091f8618182ab1af612da3eec0ad083d1f5e31c909112451a5e00e80ad11150ba634b89ec81c303841744789a5961e2442b406380c600322b7c92b00ba23da1bec3ad06f90306060856e8c27184c18247cb834e126a3e2c60f0b291f0625b8e7f06051a4e34983228f7b1ad435d88a48f13075c81d47879e520ad47b0428f8d060a3ca129118854f0a9c15982a31c691e161e283bf096e0e6c3b74783951a2a5454d8903142d09c6138898889d713ac48541ab998e06ac2224779a262084a3bacb2d09e22a623acc2f7110d1d5e87280ca86430c847de47459e723d0422b8f3c807b00f41df473181e60c1a395d36f08b24e6a394c21305f64cf21c9c3930c210ca61948a8e8e3f106c20c80b122a11b8e88d93610a5620e205ac80b05a602d2155c2fb0db104ee0c7925b02760aaa029cf371eba014c74e46d98e6212da361cf311e46014c74c429183de0a42357c1ef04251aae10282fb0401061e0d881a9030d0a466ef82908d37084c17d851a8913113479c431d84260c22160c5df0226108407682de8523122413481b705220b020d9c2cf05a20c740d981c08d2f108c21489e48cf70d8c2ff89fa833f067c7bf40ad815a1aaa33ac28f2299192e1ba8c570b71071e36f81c683471b740d1428787b20a1a324c423134918d62d985b115b9188e2c584968b7316e45aa45998b3242aa309c4b703361664663455b8ab60f12305c503228917d6948805d0bea4b3218ec1c1063a11fa2f9c42105bd11ce24584728be30a5c46345ef8d1a2bba2add1450ab60ef22ead04b202e115c81345d3a0a2408c22d90468b8f1b742e345d1a1561ac2190d353171a0c8418f85f323a517364168e528b970c5c57f45c78dca1bb41654599971a4d4c85842eb8b320baa2e2c2a3107a0ad422a8f928b83170414b94630e71170619289090362518c1b745b9856a2d722ccc2b505463e722cac595056a0a8c7cd45959ff60aa47c5458b8dca1bb437882ca82db05b414c457b8abe101a1e0c429093e12b44ca437586ea0f022a5c59b0636152c2f844dd8b8e1372062c0c505e20b8c5b342e7804e09b2062cb5905ce2e22060c0c1018a031c6c2456f9baa3ca40618d94839301dc0e4456d800e44da2b2c0ed0b89) (q (ReplayFast.packedGroup 6 0xa962e98143264a3ada147cf3b1e5a3dac7b1828f08aa41fa14ec7c1096e0c0c169849a847f0dc43e584b6846b216419d80ca83ff0e6c22040df85d210a4987403d910200f410940c183aa1dfa036c015003a0ee404a4041801a08fc02086710c6e14fc333865b0cda01b400a80c11ab615d42d484070bba1a7406f846b083a3d843028f3681bf08fc020866d0ce2199c32d806d26f608fc02080c11ab6199c3389139083a03fa060c23f002a010433886670cb619b403685370182044427e87b281830be4060406d8a7e1b54470889714ce1644383835706ba0d640ff8235054a33dc1bb8cbf17be31f4655803119d201b43cd871701be0a741548c9684e31bbc2bd4041847e0104334800d078904be1768ba50c4a16ac0974041801a08fc02083c5093a12d4138838102220b8419b8d5b09fa156a1c0c2e1066e0e0422388c68703009c7de4337804e0e02138c0410ca208fc17c8041018346043684041801a0102029c46d08aa3da2020c041047e0efc31b8d5b066d010611f83c50cde45bc11f82f9078a19bc25a849d077e18dc060908700821674835925b083a014a060c2f905c20302020d37d0ede0e94029804123e241aa060d16d07ea09c406083470f05156e92d870f0f664574344868f15de315c25fc2eb0b8a032a19bc4bf0eae1b0a11fc00d0b32003c2a280150ab62b3419b823f0e61156e2cc855b0ca20c222adc3bf001e156c2a292a7096e0e6c3b782a68b3330040074567879e03fa27dc34706922a6a270c6310b7904be00a812e847f0d5c11f88168957293452d448f86c617f41e7410b8636042c1df448180ea14b42de420588ea0812233c3a70835117e7918e1d08de3cba222cf2f1fd6173c7fe410b8216220221bc1132642226a1efc5df26420f7a212cf6508b63dda196c263065910862568a16849f093c1e743d98afe19e21dcc53d01f50e6604e8c571f090c3e187885c83870bcc0e140b98d9602e21bec49d07b10dd600a895a815f111c05740b1816249121b2c62f1059047e380811e824b04944334327916e238a183c1b110e1099e2cb8266858b079443742bb83c6123a064c3f30191068629188a882a30de4326412b804e0682057c0f7064d0216212935a801f000c007800d010a0fcc2ad408580060054057854707de0e3c1f2812b010a009c4a8844b04821ac4533837d0346426c3eb8115079d04ae0078003001a004417085a1060e356c0f58950815f000c007800d0ab502161ab81db0731003e007812b00061684088809d06ea17dc463808505ee1ac485c80270c9e04541624085813a20c42fb8303004e07aa007c15107e604ac0c78003071e005431d8113001e03b405781db010a0c0c8558420810b02140c7415182a204ac00185a1057615b482c8365013a0bdc3684365813a20c42fb8303077244fc0f542bb82a2000c2d08093057645b48c0910b0dba238417b8365264201743e884218d6216521b2c5a1000604ac0a882bb2302238445f42bb81260d941708303004e07ac79682b51ee107ae358928503d505460a882bb05ce0bdc08886d085770b9c181800310ea054409583f9002a254415d820d0776044435883b906ea0b161cd83ce857716441e2853f06b61b54147888a82a304ac1fc8591000641e40c7842106ae076c8c0818d058a1b540a882ba884304ac83d90790006168417382e112a21ac42ed802703d707ac4fd84ab079d07ae42b92cb0f1216c40f584ad095629b21e7c43708521d721ccd0790cfa063a1bed2010f32299a1adc53f09d10aae1558696857725141e241eb94ca206c5cf41738dc6148c88d412b800607ac1fa844b12a2009c1f7826d10ea0bdc09584fd022205ca095c0270482164c09588e10daa15bc4ac84670c7e30143a9855306923a620f5c2bb0606000c1f7887507ea0d6c2d485ab03d60dbe358895086b70aec18183f500062544225812b0d624a1433d42bb82ba000c27e937d057614fc1ad886486cb021404e432f813a142c7c242bb94ce005419782ba86b70fa484d83ef00064df447089f71082027402e8f84865f0cbc358809d0b324aea197c7f125990c6e2bc83bf0ace084a187c2f521510aae1cf87dc85330fe41d38418852f0cac557426b838e5122127c22309e60d8a111c95f085219244af41b5a5c213bc27089c4835736fc707845f1c09062e137826b03624462095c027049d002e9be88e10015045e4f7842910bd02d62cf820e8007000c0d58305022e0d5c00a812b07ea02d42b684b70c66062c2d581c70e2206d4362876d08660e84663418b896e02d4095856d20b2000c89483f3102e0efc1cd876f06e902d609583ed000606ac182811706ae0054049808b03b6108425b8633031605e49ba82c102261c7c05a86f71156460447088bb0c95062e25b809307e60fd40c581530a7a342c1d18613220200ec465412b800606ac182811706ae005409584b7022218cc14b82230b56071c38881b50d8a10cc1d08445118d088e14b812b0222000c0d58305102e088c1d383e511390a5e00181ab060a04ac088829709ee231c1ba883f0edd0a5e1f78817044704441ba800d0f0904ae00181ab060a045c1ab81db096e04ac3198223031e41e418785df058a4ddc14b8b2f18e10a5e89688e10e221db2111c633025613f427c88e1044644b459788bb004e1e1a111c1db0f16) (ReplayFast.packedGroup 6 0x10240754001803a00042048c2503650a9626982a90549122606f834306c5116e22d888f1f91116e2448fc108b63eda244d07708ae3ed222ac45509123cea22ac45508c23d8a2e5c1850d91171e90e93ef084d171636e86e50dda155226dc4db225916f61f980028473009c99a82388b3f1bd436f86ed114d16762ce846f08d23daa2cece2908c238aa155c01505561dba06ed19f13cd01de03b826701f203722cdc41904ce106a2cccb4d177e34a4503457b8af628c22c4c5470789161e0328218899348a4184416d899205b2095c5b30b4a04aa140c5b108460a022bdcb0515fa074413f45758b8e124a2b8c54526d651242608c0088571f0c215456f8c5201a22b3c8351185156e04883bc8aab0a240b8924308ed152e24e947d0d6114be2978927125114262628a9c829f1b740a7420b802a082a212c68f0d8d014e3a280530849139e108800c89af08bc11485290b2e0d7421344bf802a162483d44998cd24a9a0d9c499092a1b7437284db0dd105b60d9816c89370864008448d8bf619e2239c1dd07bf029c1ef43cb82360b941e5446787b21176006801087730f640084357a3a20ef200cc01903ba0d5c33e81b1077214221efc00d01b50f2638493bc877b003406b43b987920034865435386ae4bf430780648033009401080d68013002400c811284bb0d4c12e420b8a6e082a1c9c9cb07250e56103800c87070a2416887388087098c0214247880e091c5d3438189fa063a1bbc3ef04d50a7614e89d5205900f60d8803c8337013c582416789fa1b22085c091022101968e880910222019207cc59b04590196032857f00ca03e48e8853f04120fd41f9826b0202349c95c85790216059c17b922911c217c20b3c0b7118e42c412d802720fe059a07cd1d100ca00541048089011e15e44eb8377033607741b890c10dba132c1c083bd219a248c07c88c687030ea424c8380833702441818383072a22f436484f7033617da1cac0b7004e059a1c1c3a918ea0e0635888c886ef275c080808f0112005410483ad164600741bb81dd06e2435c36e84b7093603e412287b486ef0c0c3f0828d0db1059e7918e99269636520b2c16725c605920b3ce511be6059c7fb42d3815249fc190419b893a0c0c0cd86b080cb019406b419ba8f6066a0a9c24502a64ca2032c09105a60ddc1c0806486ef0ddc169438187e60fc43644377842648a483a88c6864301cc92442d3918e0b4c0ee82f706e2435c860821302021b6c9a6830706490b4e46382d3117a084c4eb87f520ea48641e283f3024649642fb42d385a6197433782fb118e0ddc440821303e20c842df884286ef040485c88bd07e60f9c1f8812309ae161c4134359872a035a19cd37d14ce042a190c54b23510c7e166816c86331c2c3e34079859e01e40e0430b86164df441c42e9804e387216acb41096d0ad624686f285531a9c3548f7c854b3dd43528f76853b15442aa8ebc837b06f41d2428fa36615c2124c665070508fe9a78678846b1524331898b05a908362ba90c901b907e670e8f2b08ba3c8a0f5c5c90492309a0f0c5e10b9505860f08047003904be1f384668217005441e40ff802a10cc3d9407980f20c643ea847e81d7162c24d40e18bda03d206cc4e5129903064438a6680bb1b9436d81f88083075c060403d836e03ec0564003802a010401e820d040e017400180d901c20eec1d088470b5201d2070c54518024a9c30886bb051d0366001802700ba010401e8061041a00540078627021e0c4c1ef91390acd000e02e8041007a081c1d784b501b2017425a800281b3151460092a70c221aec36c85e70bd608fa06acc750fed0176020803d00c2081c106816105f60bf406a83bb004e005402e82ed0e1e04bc2a286570d6a09c4632823880bb18dc4708c810ade042c13a833b0196017489c80ea81ab01040b08637007a0184103820d075e1974334802701aa03fc07080d902224dd499084fd054a23da070c3cf102a31dc3b485ab055209043bb80e081ff1cbc9ba80fe81ab010401e820702c20bec17e80270cd20ebc31b820d11c203542b740eb90161fcc43640d591c201843c381eb102a31dc4a2876901aa08d49ba80eb063e05ec0654235864217c206ac38b0f3a24dc38e80d5180907ae1e783630c0622920b0c03d02c20ebc02080610d62009c0858545254e3cb41518f0482c3010401e820d096e0eea09dc8870481042e7b8816105724dd4714403d808207ac01e80658afe0f1425a83bf05f6084c394933f056a011c03284e6807b01040f5857f077e0f1425a865d0cde19a417d82fd05c2084c394803d02164cfc023913100ca0fa41f683d50a9611cc013813b01fa12fc11a41eb80820054007854518021aec14e887503d61844953828f8a6217ac0cd8623034e2a0a11cc239193d07ae0078c01002a010414e83c5077a4cb417485450c22009c2f5853110ea1684170830303d60a3a174cc010d6a1aec1ab82f723020ba42f686b1066f044449242e9899a08c2153c2a31c310a760078c010d6a1aec2a28015096e184495385310bce17ac1538303053a407c708879e854f003c2a284b70c2217ac2f392a718021aec9968027230208fc088839b054e0f3c111936f068e074a169c0270672084a15ac209077e1e8c44042a9993e0ad465f42a587121e7438e82a50baa11540a193251d65))))) (q (q (q (ReplayFast.packedGroup 6 0x15e2302c57903ba018c86a45dd8d0a2ef22bccb3902ea2adc088856997d6150e1a382e888af009c8f54315862a15e433385430752115a249c80f02a2211222bc015117216a420385e70bd6124c1b743158bba22e214ad21d0ad20a520b1c45702c645541cb4149a1120c540a48ac8819336bc1cb80c91b15115e0b18807072e115c73d45fd82220ba211cc10305d1051611c814481e308e4078429584720a52154c2390551171611c85c4800308e400045f5847219f22c3c2390b0d171e11c85c68aab08e42aa4571847215c22bac2390ae9097611c825c897f08e425f406584720192123c239048d0e0e11c838280f308e403c416d847205b21c9c239072508d611c823484e308e413845f3847221522f8c2390c15177611c87bc8b8308e42e0435b84720d6a2b2c2390ac9176e11c8914863308e418c4231847208c223fc23908fd175611c8896887b08e421e405d847201722e9c239131508ce11c82328b3708e448f4583847221e2260c23909810d2e11c834a870f08e41c34225847208922afc2390abd05c611c81708b0308e439c457784721b822acc2390ab1146e11c851a8a2f08e428b450384722fea274c2390a05109e11c8426881708e420543d184720f421bdc23906f50a2611c8288838308e40e0446f850a10a476a40d982960362236c09107da356c7868f151182213495c4307843202fe3e780bf0021021604284e509de13c45dd40f988de03e20ddc23903750b0626291a88573366c0998e2e80af015c0064267838a502a114c0631141083611c80630289001e003828d1161072650284291779017e02f880c833b08e429f865f0ca615dc3778075112d054640a86950b3503e6236839681cb018c63440a58052142a051c239039101de0148025080101462668646806700d40a84031847200c43da8487014e033c0548267014603e403b8051014e1ed4051803303620672019c0a70f6a121c05183070452029401940518a6201441074077847214842948581041a0ae2028c077248e0192019c08f0fb100c601380cf11d608e43da84870a52009c06780a7014606a40d884ab0b06014401980311e923a8c274821906b60b0483a8e9480a3009c3da84ab0b063d7c05b805101ca1c8a2c1c027019e09447948251090e14a401380a7014606a40d880b70b9221f4a008e951e4a3a64274887f043112ae0138f7904a23cc2072c2390e321ed424385310a4214a42c180a70d2a009c05280cf015206a40d880b700a21c9c39688010f4a1ffc25580e51ea6320c7a483a5074e3dbc2e981431d4613a4183858706b6494c85545d38c6e18fc9218f7c81cb121c29885210b06029c05280cf014602dc2e4887d0ae6169c11c8637004e1a742ff860d0b0e039475244ab87123cfc2e485a70ae61a742ff86370c1a3d02037c02700dd0c3e18784ab14d90c9e19889de847308e4193428f8062154c14745b5896a0f0a056c0ad083516260138f308443365409a8f2c82c7058c110847108b241122b1d10f0d2a51bc366451f880a16140a84509884629fa167cf0d04da208415793851c39030e01980c283d716140f54295880e10cc37786c681e306bc0d381b701e20b3c889829480af08e402b41a18a620682274c3df1c6d11d6013851e887f078c28443bd80c60f121b9c06314ed05ae276816a865b0bec006403f807e0cb21aec0630c850256012809502fe08e43e9435b8d360862160c7590431002600482c0863315242da41a18a720682165c0150d250b260f282c881e7151407942b98cb20042149c3d504a905ae0e884ad02d507260e4822c84cb00a484842158afa13a20d5c1ab042a0e5c22c8e06842b115c2388dba8193115c6c4402f80c600ba023c53f0b1100be0239229008e16ac23a8593090e0324632802f042a078c0a2801101b6069410781f103e60aec8e88d0b00e6023c1499118828b019417f40c9808e036c0d280d703c616ac10a92b91a1601cc047877706e60a340a240478b261b54017858914cd00be01382cb06ba08542c981e306ae01cc03189d7005e019405a8899043207c429f857f06b6023c25b801d087e03aa017c1e305960d7401783571a1601cc1f9806302021a3c15c808f063209941de83bf0192011c1628372877b1964880431985960d5c10a802f0eee349a15cc5ab005f0b2c1de82150b261b5453385470ac61274017819b87ea0d5a017c35d016e168479e8f7707121e9439682b100c6035c2c390d71b2e0fb40cd872500a20ae484d802f005a0c642bd45638b261b54165835d077a0854031858709d506f624581bc88eb4ae406b43bd82ea0b2e95c8356842b018c44886bb0d6a0b2c10a85450b26078c6328503080e01d404f83870bda228444342cb8a8a299c10a92290d761ad433385450b26078c63287bd0a06082420391d10bda179c044808f0be60c0a10ac54514ce078c10a80d72572342c080945f098908562a28a67042a1aec35a8c650b26078c1c3828905960aec2b1888486eb029c1ba421583c6151438785930d6a120403a847500c64ae4060822d00262cf410a82fb0779085610a83bc82571bf409545cf92e60fea0c9c1cf067a44d40c944d3879e13b41b141638442201a061c06b0186058c81e4397804e38c215ac03326864c9a0c4c1b1035206220b1c7a70e3200cc2028163072d0aa62f582b48367) (ReplayFast.packedGroup 6 0x11409386b50d760a5c8c0816700da07c40bf817903e6160c1f98027002a21ac00182430422067408b41f183e207ce0228127052e00541f985350116024c00181f283f717b403841f38a4a09cc0dd41f1808a059c91180270317317c038406d82ce488c02281270d7e0a5c0368167008a049c2a280250522062a036c545002a2dd40fe90991b7213140f8808b012617ac2f6806c831701148c0818b0606420c121418b8a8a1ad435d80150b5212020b3c045024e151435a86bb002a460495c8d0b0b26120495685ed0576091c0f984e1171d049e0b384fd024e062c039818e8317022c40741278f6a049c0138167255e011414b8015230208bc29485210d16490c2e984270e1e05c428286270b0224bc0138b5b106e09d413483c11065049e27e92af008a460491184250fb622e4039870f248608b40939267210611f20b3c4fd255e01148c085df02ce062c92187b5045e08b409387da8317011400a870f0c12195c21284d70f69059e0b384fd11721ed40bf87db2481059e2ef84fd002a18ec014883b257a214446486b10e1e15fc0e7921d18f101ee20585da80e301c403d82a68277488c2ef876881ff04ec45c404581fe13f402282970d92068c007857f00d1049e0d4935104dd03fe09380ff0701049e11c816681ff059c07f829707de0fcc120800f0f66177c48b40ff852e000a022c2e7008a13f40e34045a3020c24387828105fe2044347856502ce18a402281a702fe0b7c120813b03f612ea022c1670b564604184870f05020bfc408868f0aca059c3148577052e005407f82c103160b7c09d81b7024e00940458044858307ec145c5bd02750a062b382972302356a121c027087108e614b85bc835b1cac0d6936e839f00442bf849a82bf154474d40ef889e3caa046c0ef004a424400a817902fe023426581290381055e2a286bb0b52157c203413180ba51240b88c0082330c9c4d140179c86005c12c80968067009c0198a430232290c01982e1026214ec5518103029b04442a1413182ae1c4c01982e122d62a8c5a68b49012e33644e3411985de2ce2019c097138e0c8c0198aa31486044437d403382ae00cc8868b388067290c04b89c7039a0cec1b08793101200cc2d08119168a04c45a18281169104c619581570c4e025c4e38121169204c42548b4d0b5e1c3c29982888233290c04b89c70676129c2378b488067290c04b89c7039a0cec1b087950fd60cac1888243012e271c52181cd06760d843ca87eb06560c4416084df0f2620243df87350f1a055c0908627006604645a48131169a1c3c34786c10a260a22098c157129616bc189411982ae12d419584df0e1a0d3c04b89c7148607345a1809b246e43d40af808102622a8c38d811904721f7c5a383910986306a08cc097138e0cac3868b430136057c55181a7036e316403b85f48067025c4e38a43039a0cec1b087950fd60cac18882c109be1efc39a878d069e2cd40e780331686026c91b90f5010204c438d814d168e41ec11c403382ae12d43138097138e290c0e6833b06c21e443bd8403250a43dc1cd8b311692046406a828b1e120b1c1618f010b46187c30e80328657025c4e3832388522d22160c097138e0cec66a8b48847332d40ab8097138e048425a8c330fbe519c6ac839116860ffc1e38c1a839f290c55181110471055e0ab8b391692025c4e381cf09620cca0e7c15716720bc45a5415796922d2c52182f3012e271c214802715be290c5a58f1505ee23345984097812e0d4c0908adf02ae2c6c0e7834106562a5488a8af6839f2c5c51a81cf004e46c43ca87eb00c61e4c404815716361c2c05391bb152a0b0458585e10b62142414085151a4a176458c85a1093a07a458a856b0e1e14cc3a1801105da182426284c08583029c8dd8a9527be46f40f4888d1629055e51a81cf162e1c2c34e8343023e16941408b0b0f1e204c9ef82c102fa4b148de815714e10b063ca87eb0a22029c8dd91bd01090a5e0318baa846b00c406d41758ee217f2015c0630055039e1c883c2812f0d4c090809702ea009c14b80e7046a0824160866907790b060f793f8846b039c14b81f30a920c8c16084c5080e08d492143238a92039c14b81ef03e60d7c19191a9046a0c0a191c5e90a62039c14b81ef06be1b7c2df8d7f0606120442387b4852f039c03182130a82199c95380a71a4e1b9c8e88db902020c8a073c57905c209a40f780e682eb0d4c04b8063004e05d4088833b00ca246a134c2ef05c6293a114c341052d08963b9822481cf029c693822904d1025e01380e70aba290c1a982ef00c60d4c5a4870b1486073c1b487910e7e025c5a2811d094e065c02780fd09be21ec96d8aa2812f0d4c5a4870b1486073c1b4879310121e543df87eb00c6048425a85b5077a0dcc1c883a3071e2d0c2d884230826252c415840d012e2d3426f83c7237614cc3208aa31a4a2d1a073c35316921c2c52181cf16960bd4031802706d21e543f584b101ce14245a28b4301522e641cd8ebb154637445a3455d8aba0d4c52182ef004e15e619d8f0c8abb0d4c031835f0242082403286672486150495383030727275c456435394ba15e4302855d16960bcc305858700c60e4c3078b4d06a617fc0138f208727018c6e1871100ca176c4c683928b0f15e4914860b0aba183c03185868c17181456f455d8aba)) (q (ReplayFast.packedGroup 6 0x3cc20c3c0270285016602c8035004e3c3421a882080b300d402c809d0a924a9c01a81e4826f110420d85eb0bda00f202cc2e9006a0eac1da83b718ba016414e813707e60f9420c818e826f0edc1d5803505d20a741da8059004619e42a48c5d00c6061c1f3841903da011401b84d31f5a04dc7fb418798ba19e400a83fd030e063c20f87dd07ae06c40db852d124208fa0c7c18f05d207b6031822304a60f3a0c3c29d05d101661da83b7006a19e462e82e90756018c1f783f107c610640c384f900b20c0494781ed04de0a761578fa684df0f3c229908e830f0ba41db8186806b0edc01a811105d209bc0c3c3ef030d09be1db8035076a0ba40c383f304dd07ee01381fa84df222422289510a0e112a0c3c123111103562cd85ac806b0e540228187006a0fcc085818e806b061c1db80d5076a0eac091803516ea0c0492c88c8806b0edc09180d507560ed4011937526461b3c92c8fe91fbe3e2c7fc908f1d560a747f885e5006a147c1f38fe4830f0edc02280d5076a0eac03183ef0246003417e82a3030e4c8c0c2826e854720741f8826f8d9e4964847418785d2159c08785c304de0fc40c340d587560ed401182a326ea035435892a90bed0a8e01183b50756005415193230bbe044442882bd8d620ac602287c485470ed41d58015118e152492192530aea1ac4492429f8446094e082803683db37c41298ff283cb0ba41578b9482871054033802903ca0ca2035c0450221019e46a80671eb63cdc0358333064e0e2c3ce871d0f42200c7ae8f59195e16840a18f61063e18fc2a6854f0a3215cc350869f2449050e0a18f0303cb0a8c7944143864615140358f3706663d741c5879d0e3a1e6c84981e50bda26a483e8e9d057a050c0f686371e86183402e815680cf23541a78f1505620a7c7b080671e050d3e1998f5d064e3cdc035838b0f3a1c7446a834f1d3a0e541e2434f864e154c0a1831f0c6e4cb47b0406b864e3d641a78f371ade11842278f5b1eae01ac193834f1ade3d6479b844f1eae118461a8f5a869f0c9c7ac834f1ec2118c2288f5b1eae0fbc3d68862869f0d3c7ab826510390d3e1938f59089a3d6c1f783f110c50cce3c383231e520a8c78180ed0eaa011482c844a84cb0114132406b900a3d347af8585263e12e41c4879b0f4e0f4c03587ad1bad0cae2a49252864f1e1c1f083271c490ca69ba8f02864f0c8c192c111008a30c2191cf15055a3ca218fc5fb1e6e3d646b7838b0c7e498218ec6bf033a3002145d25b225a014a05cc5ab002a02e4145831d08810a2e40a80b90bda0a2a18ec3e5000502e6a1785a903a6181c05c41d38b5606462d4801509a2101c0c882468173205467b86bf02a216ac2f68db103a6106c93581b705ae02e44868b731201074e0a8881519ee1aec35f85ab07ca0fb46d885eb008a000c18e90d300fa3cbc78681d30a5d0c762f68003034e0b5c18e908318050c76001942e848f1ad4123431197da2a02085c10b0006151c53382410b7a042e085835685e315fc2b742df84460d0406f42dd82222fac13842d189fa1afc0ae42cd84be1eaa142c86917d60a1444442c7876e0ecc00840f781ee47ba161cb1115ea04ac56e42c184520cd215dc05d0d7615640ab42a78ce60c2214dc53f04310a461e784af13f50a060138d9284eb15fc0084271804e386a12fc5850f6e20041e684e30b4d091e35d82888317062c2b3423b808a183a11cca3f05ea2c22116ca5b05ca2d5a115c5ab0b520892102cef70476383a0d2c065041d043605480a707a104260868109142d060e2ce8e1f08ca3cea0b6c48b09a903d61ed84d481e301cc3a340d181a22a441988af281a30cf41944079a45201e42a0860901e101e603c80d10bda1a3c5bc83750536004c90687b481e3018c06740d1840a01e42f686c700c6492c24c8358819f41d418e407980f206942f681e50d761ad401780f5064a0b44166838304e21334914835701a208b203cd2290bda079411580790d761ad4017816d0b8203c416882cd104a09c41448557030607041ab80cf045b084c9b483c2830700bc0d8847f01b6097c00640798bda1ed403c84870ba6184203cc079030508ae1ba80a7063d081638792a682db079426880a902d907ce1eb844083e3289c1788a1c82ef27ec17880de827712742e8412184ea0bbc134849f090501b612c8121098900160028c0a808b4604036800d02ee0044184804502761a3c0f884c0827701b414b91810276356c46a918100da00340bb801106121c3c09d8297008a195c0f882890ede49ec11587b483e304ec9574177804e4604022806d26d204ec1b3813b0e1e05dc27e842482ef01b48c0804526d204ec38790cf059e2dcc27e82ad1e3504ee02286b50d761afc0368015230207c40c7907b02ee0bfc18488110e0e186403a8cdf027645449c2930082ef011435f81f1031e01b400685450d6a1aec00a80110aaa177c2c681770902267a0bbc1f100da46040bb41f180da460411c81f10d7211b20f8c06d001a08e400880450a8a1ad435d80150c0e195433283f304e20efa0b3c6b50d7617c2093ce2f04a20ba208bc1ad018a3c6c6888f130e9e3c5a079c211043200ec102406d808a049c2a286bf052e0054036818f20f609042c981170bda41f407682bb01e61a0c9bb856100060b7208bc1270b264ab42ef822e80db) (q (ReplayFast.packedGroup 6 0x57202bc01b00c60a6c031802b11a2005c29388e10b5a164421d801b00c6015c01580470ef1015e4238017802e005438785a90b56006c0158063103e089402e855f11a1005e022801b1b8600ac00b809e805f0e3c0d08d58802f066c25b801500ae005c0178079074e044412d852e805f005425b801b012e235a00bc01700ae005400d819b096e16a42d5802f215e025c03c83a70742116c20386750582009c78640978056018c16a810d1719005e0158063002e31a416a40178036066c25b8057038e2e8c00a849d0056018c03c83a708b6025c12c933d042e005a03cc5a90b5600ac03183bf01d60fcc4d840578036066c25b85a90b5600542c5847b0056018c0178247022218442f585ed1b6201f485782e921063eb47d78da11f523b4c22c80e3012e096410f8e11056a3e92023c4b50cf1006e00d81dd008e018c02b8065004e0d5c1fa83f3222204040a189d70225006e031941d0036018c02b806505c200ac0e3835707da0fcc12a83bd054e1274013868d0d120a2c00b4047808a006e031805700ca156c015806300ae0d5c1f983c5077e0fb404080650336042c00d8079004e02dc094804704b24a9479e8d9726963a82094c52711c24df42d0936b289210ec1a581bd0162096c08bcb17152a2c6c51a8b150e0607146de40478216238402b802b00c6151c02383bf287a0a4a00dc063283a00ac03180570a4e04341e2849d00f20194013810b06ae0fb48db801b03ba275c080925b064e044e28185e080370194170882f0b9a006a086c54707e60f941f791c1061501e6031805700ca13aa02bc1130cd2015c2b8801500f21ad435d85450056018c2d480e5077e157c0ab82bb0bce12dc0868e11256a0d12089c02b013f018ca3640578056018ca36857100f2018c3348057037617ac1848305096e435c48740578ae2018c334801500f215142d48393060900ae00a802b0226199c307809f00f248a4181802b00c616a40698056822700ac03180650a2e1b54015806300ca027c28b801504661ddc1ab409f899200ae1ab802b0122023c197402b86ae0fb40898dc3002a066c01786bb008a1ad4274807b02220fcc89184cd004e01d40158089013e17ac2f68db104e64cac08b411380c614fc08981010671044e2cf86d5022623841cc41138b1e14c420592a2815b068c0cd814e814f04a44d8835d097902364d384e51401017e02f895c811700ec2c880510daa0eec1df832100a2000c04e405187ca00ee20c803b0a8e0dda01dc015000600ec028800e8077148c47082d104d5008e4aa875f004600ec00e4087804e159a033d117088e178a02bc2090afa22b201ac045218d0066033910d0032019c00a8025006a022c9909218806b015c01a802526ea00640f4859480af05fc01a800d00ce00640128045218e199c32b93210bea337c17f87d100121aac1318953078500d60338019030a05fc01293210bea177c08993cd010e0114863866700ae02342de8035077612cc4fb4035804a4dd42a48035127e05ea046c06702fe00942fa8087008a431c33380192642044c9e6808d21ce0f0a046c06702fe021c02290c70cce05e41ad4057802a05e40bf8057014e0d6a043c019004a4dd40c280870b2a141c1754087804a4dd42dc4067804a4c8401293750032019c181813b0561019e00c802526ea0af401281990fa1006600c84b7030a05e4985801900ce19a42e5802526ea00540c2808707ce0e9c1c68173015a009c0a184d305d5021e033818507ee19c4012937502fe021c2fa8cdf011a0ebc2b187b4811b0efc18d841704a5021e0bf8067030a0fdc33485cb0ce20094013800d054a0c9c1df8363082e17d2033c18502f24c2c2de4019864a00540c2817902fe00949ba806703c202340438057038201940538019121e0512033c179004a4dd403382450b7a1ed2033c02526ea12d41a285bd008a0c940c2817f004a0dc401386dd054a4f7c21b8363074e019a045c08b08110d1680f8302860301c43aa856683c71c3c180418f83c6063a178c2fb05e107860d38344834318ac0d040078026001a00bc01703c10ad61bc82b483270bbc0c94345836e12fa154c1b705510c86088804500420c849ba88471f090c861da80028527096c04b427b91c24df44b0412b8ec21b9c8e140b1868a0dcc13d8b2906e62cb41a28a99069a1bfc3ba81cb06d21694218842303ba2c3c1ae83df00c602a4875832115c60204047812b0fda2bec592829307aa224c058850c86e70d1454c837309de2c621b9cb29068a2a641b9876b13790dce1e48b29068a2a640e583750fde1ab41b9851086eb1e5c5e69229160d0d165948027052e10c40a1427b96522cb45838a99068a1dd4a1689bd06ea2b8c13d9133233e0dce24e924d08460dcc587437596522a645838b2d0eea0d140139133233e493421193df161d0da61a681cb09e2169422b86d70f5108d611a80d684af0d04041825686cf1b9403d814e86bf152424c4359894211a413842af855e0d4e15682e8869f11547b28f6b089e3cf2194ce391f950c8e56b82f514490c7e2bf83c4861f289c1778abc8603182424042898e1e1d9c14442b787f20fec16884fe85570444151c045056d0a7632a86610ba909be155814284a712d41d241ed861e108c42f418f8ba601d2076c18f1e5902b620c80ad01da17e20c7cf0d0c8a) (ReplayFast.packedGroup 6 0xfec03980a728760306332854103f6184205dc0550cca52049c3405599260ecc12483ad00560fdc200815100a9029e1d686650a82184492184b70a7217ac66580eb034e029a048c0bb0122269c08888690a85024604880bb804e000c04bc429028502466e389b8800b227c33b8721051244ea001c0031596053453987710007061c0488a03008a2efc0018b87079e29cc05d809700f22ec400293df04f2013c26f80e4812f024450183cf00062e1c0228bbf023a129c04b80bb25ba065c06380fd009e137c27181fd176e0f5409540978122280c39d873f0f9a1f9c0708097176d02ee5c382ef14e5000e04880bb00f2371c17e83cf018229cc38982e121a6069ca338bb1023a49648b5857f11120b940018b650096220a05dca73177a0244073804525960f3c565888902220bcc13880bb16ca0bdc03c40bb94e60bcc382809114060734141811b04ce1d2c05d873a81cf2efc2ee860f114903962719475176d000e53980911406075409e873b0e7a1d0439f87490e6602ec013800281771f9c3e68091140607540708bb7012e2efc0228acb111a13940a586d30a1e02ec0b740e18fce024450181d5237a0f54019835501321d440a38ca5177e251c2678acb09be04aca3a926b090a2ec2060c111111209c2048c09b01c2076404880c102aa13e40c640e1970e2b2c1a0817514e503060138b8714e62edc14b8acb06824ac43ca874d13e9026e0ee8017007b018c11a403b83ba08d2002c49d03a24b2c92c8005008a00ec14b83ce8077189c2bf9467289a20741ee40058afe0f6408782fd05f608340028313079d00161ec82e105fa2e1c2bf8045177e4c5c3ca87bf0fd60bec1068a03067e25f408792ff218a2edc26f83131722049493c8b9d078e251404d80e7081d000e5018b9d079e43d2000c1870006005c1f28547002a0304000800507de0e3c01d88e126d615c4085887302c60f3c045909b00be00f443f92be8077001400180170a8e005406085a900760bec17e857f008a0bb439b810d0222077c01385f301c101fe05c80508077005c2de800500020dba002c003074e1274000801707ca0304002803b079e12dc01382e105f60bf401b804101be041c19d836109461e4439f813f02364bdc2118b5e800b18f4000c003002e0f942a3801501de000400283a728aa00dc4fd83cf020e0e3c300807f0c1e171402284370a86088a03fc39700d6042a002c0ef0006005c1f28547002a001409483cf07de0e3c0b1810b0fa216a42c54005802e16f407790ab0002000c2a3860f07de01140888303004e0392000c0ef0006005c1f28547002a12d49e686cf24320d941cd81af034e06dc1e783ef071e0fcc000800506f601fc0b1818f14cd03be001801707ca151c060863b028a0bf407785710bd6011408b40ef8006051425a801707de009c1f2812901de0f3a0a2c0030c76005c1f2832b025227ec1e78601072e041c01b40ef8006045413280ee82530e6c01d4117802a07fc0c3803705be088c1e7810505d103862b3807101c215c2051c593014503060c38117002e009c0018547002a0fcc1c783ef04821da4060801304de1dbc26885ed04d5045e00b800307ca2132089c07d0d1e22f2086c6b503c503fe088886904e102762eb875a8017002c04e82fd002e000c1f7802702861dbc20e80ef008a16a421e8111022903be085857102290276005809d0b56000c1f983ef008a044400b80270286000c4a886b101ca04541e7839b00a103960a18045002e4a9c05e877d01fe49ec111409d8016005c00183f30a8e0fbc600810b004e299c08a8143079e0724045839b1d1e22d2005c36b0016076c088400b88ba06a4a17809d00561514600805d00161c4c9e080f281c7133462e409f8b3a060c79e402b8afe300400a831d005650bc04f80e301ca133401385eb0bda06b4297892e81cb15fc60086bb0bb5038e2bf806b1801027e2bf8017180200aca1786bb07520edc107809f004e0c6405c83331afe05dc121409f98021aec00a85db03f61332015c02b000501e658b8a3b013e01e4576811b05ca516a03cca3b013e2c5c0b587ef0f2e4b4458287e50e9213b403c89bb0692070c07180b11cc22a5a071c4f30106341a04fcb2b008a2a5c51d834702e9025e27184ce80f301e458281dd001a005c11a4079962e28ec177807909de156c54b4079947612b4013804e80af452c6cc402b8cce0ecc60083f30629000e00b800280373cb40778f22802f00ac03180170036086200bc0170036018c2d08011004e127404b86e726d6151c02b84df07d20fd41a8807909f21a6404f8473105e44cc2bd409f89be004424e8027057e0b0c31a84230f7101e614b82b680af005c04b936b0a8e018c02b8c0111c2168403c802b00c6005c04b936b0a8e0efc00d801100ae12dc1d182d50a4e512c1fc808f0b6d025e031801b0022015c00b852711c200ac04b8547077e066c04f80e307da023ca1083a30c81038e015806323820b5426c409f8336018c04b8547002e015c60088e10b4201e6a258078812f018c00d801100ae005c29388e126fa16b42c880e5012e00ac03183bf013e05b4a10409f8056018c1fa91c105aa137204bc06301ca005c2d6859100ae300447085a1283a01e601383f90102024414581170161015e00b801b00c6015c00880790a8a0a7203cc01b052e)))) (q (q (ReplayFast.packedGroup 6 0x2c600389c2815b001c4f240a9800e27ca053c007134d026e0038a06811f001c5004089800e279a042c00713c101f600384a480df001c4f64069800e26fa032c00713b9018e0038a1480bf001c4e94057800e268a024c007135900f600389868077001c4d04031800e284a016c007131d007600389e8802f001c4f8401193d6001e14b8006801318a400440078222001c031801d00ca00440ee90d725fa0bdc914810101ca23b428d401186ae001c031801d01d60194000801707e200c4331802d02460042018c00700c6007407580cf002e001c1ab8063003a039408089d7002a0194195830301f607d41254017800e0d5c031801d01ca04044eb8089011e03ac0328017077a05843348031019e03ea018c00700c6007403280eb077a19a416a402d917a044c363401d81360074016818700f200c403c80070002061c832807704160c22018c423007900b61ab800701120004054802d07d606fc3da402d803a001c00081110612042438780ee803b2acc1ab8027003a01e4040800700020b840c38a9b16120b64211803101b245a45888b270f2a3aec3f5839b09d6039c288401d800e0004031803b003a169403c401d80f2061c00383570102007410d8ab30d3a00b421180730dfa00040248a9115fa1fb401881bf07aa2c0a024c02706ae020400382e1109e45a200ec00700021ed200bc063077d004644485fc800f0a5c00b80570092004402f80070dba1bb4056862d0c660d9c90f80bc800f51dc02f80c1002e001c36484f70a5e04442a589490ad1001e031801501a60b6c003911f183a009c00b94770bda487c2e7808f01120074146807d059d017e00b8007002a018c314857f05e23074304805f044a109c05385c71086165c1f8880e80bf001c03181f680af012402b9477002a00440c380c721062d6c034870f0c0e108c052860902b613bc02f822d004e0d04090913280bf02a402f4057800e51dc28080108093012431b8085080601bc02b8589016203540c34049809251dc84180108093005c0428007021602a400a8063009202dc2be80d300be14c411e82d720ce1bac3da40b780de004405b818728ee419419440b780de16240428403030e18dc83280b1830e02dc2158572810b01bc0c380850162005c08882e920ca222206ac01720c902c6003806301ae023c044827300ae45fc173408580de001ca3b8011030e07b42bf801702462d6a037d4771179015e2bf80068023005c23e4007800e018c008805505cd00f628e834115f9001e03180d7002e001c0ee803c800f005c031803101b6061c0038017011e156c03c80630022127401381a700ae00e4113806f046e17842858085057204cc2e48e2c80df01e40c380b1084623bc5194007802e01e40138187000e1ae401c400780c602a4008812f077e0e7c1ce80170112023c03782010406058493d8629000d01be31b8063016e0b4c03740c980b20ba474c8f311e1a3cb479184690621030e7bc8f7b0d463dca05ec4b7077902e60138f0e814b09a452e82e516b101a60568068810b285c4a48a3080ff0b346414029802e00a203ac1230005018600a864123861eba028c0170641011e2d4802b002a1ad402286bf002e02e402883bf008e018402d818700ea00dc11183cf020a150a03ad0910c7221dc4308c7080a3005c01481868057005435a86bb005613a403a8166808f00341df40298052000402383b3058e0ea42bf807f0109011e014804700fe0e9c014804700fe0eac0008011000200a402392bd00fd011e02886df0dda00a40008047076a31e4042c9fb006e0a4425082f5285e037a023c001008d0146086843500520fbc1f983e500a21d840138045017a088a028c10d005216a41f783f307ca00542a381b1036e06248cc8b8d00a20eac1da8419092a035411186b102c901462d480150002014429583870456003a028c001002a101c2dd804784321dba014c84707ca151c1f7804707e6299ca2480510ec206240149375021901461e7836309a6180c102404787e60fbc02383a900a1011e1f7854726d651241f28047010a49c412740478a8e0f9453383ef07e604340529449000208141c78047079e04a414c86790d6223f2023c3f307de23842a3936b28920f94000804705320b240b14047891e27ec33c8047076a0e9c439829f0192399c0d580c31cd901461f28001058e0edc02883cf06c6088c2bf84f313f6123c7078db5205e030c81b410d80020434087806b108d043e0008f84821b079415682b304e103960728212821716fc5e240ef8d8e044c17440eb80ee0192037c06f11b60a3c4a740e782fa12b409c40e580c6069403b820e819b026413e8686800b1c3c00240cb9bca1c4c87880cb01ca039c33882f9118e42e4066809081cf1c4c8b740e580ee3792065cde50002199c10580e505fa009c389916d09f6029406540e59bca0004333820b1bca009c18040e180320442063c0c7143a0b8c50d40c785de0b9455340c183e20bcc18740a78a26109a03bc055014e01dc3338541254e0cda05dc53107ae07fa053c0150cce01542a092470c1e490c23b85eb02761ac41818497034e43e203bc6670475015633280c10a82005412483ad00aa029c2988c77192600ac05d8077036612da05dc66501824dec30740a783e6085202ac055049200ac3da405580aa092401583b30176) (q (ReplayFast.packedGroup 6 0x114088814d001e0044013834700760b9413886691c5100ee303860900820354022810d004e01b426f850f0fc61fa486e873300a22b145528aab04c2079c01d4051833e34a41268aa080770be40dc81948023003c01e8045008e181c304804100da035426f8347021a009c0088abb1a522a7a007c03d008e181c304804100da03542d784df005a01142fd803b001e015c086802700230bbc415400f829a041c19e806f01be046405880ad0e12143c90480a10fce1f8c02f8c6b0f921eec1c88479082210b41e391e3198e003c008403b807a011401680470c0e182402080d509be0d1c0a6810d0a1e1f9c39f83cb169e00ea01ec04500a20d1c01e4051808e181c304804100da03542d784df008a18dc01b8347144a286450f81d50e1203345e08099212e31aa023c347008e011401684ad06762872023c49d0c0e182402086ed005a0114065823f05fa10841988041019612749e086070c121bb411f82fd005a011c22480510d22510488c4051895a28ba023c0410196127430386090dda08fc17e81e880831adc26080410e1e0db2020c33b0d6e1c3c2608505008a0d1c06382dc805b0114048804100a2137c016870f008e02442608505008a029416e80ff19aa000a028c02d0093001438786c6808f0014016870f008e137c36340478122181c30480270006035402380490212468c06e4049808e02440018045014e335455b404781220114020c34706762ada019c6271a9a035a016c02d0f021e343478091008a04445598033000608a438582e9027a1852016c0910d1a1a3c33f8045022200cc11482e901f600b40a482a100823e9c214800280830114347803304521ad403b807480670444030402d94ae040c557402ba236019a00ec1a70551006e0138126802b0114155860f045e3b04886817a801f10bc00e400b87b2042c1dc4007819e0bd401b4005800e009c002800b000209b2005c5450261001e00082d1004e05540228005093a003c0038015030e043400d842900ae002c0a784c6801701141ea8ca528ea4cac0ac93570015006e00082d1008a2aec00d85fb008e05441cd8ad712762b4200dc04902aa000492d800b0272014425a83231b050056022800f004e043c0a1400f800250bc0138045002a050c002813907da020400082d102aa127400d894924b606b400780de8037168400181090852028c84d80d90066023c3b191b901090056000942f000a12742d081cb004e0054001827f00020b440aa8045012e0224054834122660fe41ea808c802b00041688045093a13bc4a48ddb0106001c0168105022238aa007c1510081002e029925b26c204e49284007800250ba002c027028600a400281090016001c02288e1028e003c27c8015227244b400d4015808a2384644400f808a23849be834f08d6027c07b805d01de136a003c143000a0424014800f07da0fd408d834f08d6027c73a805d004a001a007c143000a0424000800f0a7e005416886bc802b050c01483f908d616440158180801f050c005810d0396051406f80290776003c1a7846b00ba17ac097814a801f00042d084df05a2044c08f878f102620649ae848d019d00160a180290002001400a800f008211ac09482770a7e01f4470808b03024dac1cd887280fb000400280150082050c014800f08d604a413b853f0ad6002c00180a30b4201142d4810f039601f41a0839b023a3ad42d793fa8083151460085eb0321003e0028001001d00560028001002a003e1688c01001d0056a2e80050016050c0148001069e04a4001801504ee14fc051807d021e01149be88e10e2a022c2cf936b02ae08c42ea90e70276185c020861b024901f62b58003000216840e58bcd06821e3c75a87650b6600cc93f918f2202086c0f78257018a01f425040a38852022200ac1290002300402285a90056043c1a380ec800b002c0a180290b420054051834f000610a404481d7000a17ec2a28151025a4df404d80f5068613d4340808e800b000400240a380020b441f488e101c610644c2815b0cf1005600581430052000400a82d107d2238484d80e308320c4c3b0911b0886445c22381a9036e13e411b80a308ce117499e80af02560c7c41780c8802b000400a80058cf20014045815b87620ee200ac54500ba054409685eb0b22005443941578b5a512445941558052050a0a8c60703a504ce9f7813280c32fac19a82e8800f001c03040bb800e0a7a00ac0150175053e00381b481c70054071414d800e124204ec015013903fe00380fe8123001c0484005802a00120a5c01504f500be00a802e811b001c046408b800e022a011c007002a008a0a3c007091104de00a8136828b001c16f413f800e0a4209ec007050903c600380f08273001c43b40f5802a03d208cc007023104ce00a8294825f00540ab412b802a0672094c00703910256003809481bb001c06e4125800e1662090c0071051010e00380428083001c02040df800e037a01fc007007d003e003800e806f001c01b411d802a162a08dc0070ad9045e00387ae8227001c1b1410f800e0e12086c0070445042e00389548213001c1e74101800e1dba07dc00710d103be00a8fa081d700546ac40e7802a14f2072c0150a6d036e00a853281af005429640d5802a1342069c0070e8d033e00389fa8183005421940bd800e19aa05bc0150811) (ReplayFast.packedGroup 5 0x38b47158e21080a097c3fd8c3e805f050c014838f0a920e9c01183e7026e000c334860f008a02ea014c001005222e2016c155117100a613680330052008c436402987e2050c1368001002217240148d9d1b2e008c6c38471000500a6014814304da000400885c9005a0fc41f383a7000600bc01b80351e8e008c2388e20806f3d4401184711c4500d62e485851906214c2d3402f9eaa07ac7a5402d80520fc41f3814304da000400880c30b9200bc1d3802d0006180c8088f5500fe3dda019c3b500530fc40a18033022a000c014886c80670384136402980521724008402f9b3a1a8c6cb402d9e961a8c7a3402584420ba2003c027000a001c00288b8800f008c0a1826d004a04e40bf85f5221603f415180070166301c3da40238002008a008c0111e3e0ab479940118022008e45c80198032008601280bd0f69004671782b31e65003e2a9815e801700442508037021204fc00782710042002c6214011806e0bbc17980df0df2033a007c0fd09420d6409a8010800f037c010827105d2001c00781468043008c192802100660f141e193770222177c66f82ab01d200bc01a83a4804700cc01d80218bbe0034010805b128603a40118325076a00cc00281110556013404a87b5007e0842011c04b006e03f401682e102220034022860f0226008c17e814128d6037a016c00d022200b46e3802d001e042408980df08ea00da016c037027e00b4067403b84320402019c023006615fc080403380ee0154250803705e6033a016c2f30941008e08484ad006d004605c82810022094402c4011800a0872007c00f00ee01540088274801f008c007802d000a1acc9e0806b004e062a016c0230cd23792011c005001e1c3c3638011004619a410c8027008a1a3c06882ce804700443048023018200b401383c3073a04040a1402d8c12008c008821317de0f0a011c00f00910046022800f002200141da84010236045c04e4011801e181c304870f000a004437686e701aa01b40118c5d263a09741fb4023801e0044303860900da00b40228111004600cc055809e8067181c304806d0ffa011408880d5009600b41d580ab028600dc05d810d01be384c71086210325008e17e800c8023001400786070c121c3c019801100760eac0998207004500ee387803300220cb4260868f0b020114088800f005a036c2f7828706fa3032019c70f01ca01ea008c00d0c0e182411f8629220a0114387801101e631bc0694011808a044400786070c1208fc42d9105005a0044013809e802300141d5803307fa4a3c249400f804e003c016804502220ba43fc814302220ba421480fa801f00b401e8107008e))) (q (ReplayFast.packedGroup 4 0x6445c87b500e6086c0008027000e007c00680f100b6005c16280e70046054c307801500860b2c2734017800e0064013801104a2016479182af08fa01dc00b4007803200040038077017d001e00e8001004e0084011847d2216086411c8007147d0076016802700220004128802502462a1a009c019117200a43da802700220004018801304a2117a009c01d0bd601cc0098521045e2d040154031804e004412881f8803322e40138087003209b2014c027076a00a2017c2511e4500a602a80288043008445c4013803a17ac99c84b526ae0c340158013087e05c2000c001008a222407d8027012d005e2c4812302d10006022811100020d4c1384001800201ac00d4007800e011400b80971791005e17086f9000e01141778097172d001e00280450062018c0178017006a026c256803305de128401c804f0766015400380f91e1d00ce022802f002e00cc18b4035808a00c4384802f002e0b8485f87910e7e01a417d80650796026a017c045005d00ce02282ef002d00be6e38068805b009c014c029000a00440a180790b9212aa014c219000200440a1802d0052008c1288f23000200442e481690d3a30c42b3402d804638b415985888053050c014835f00460004008802d0b920dfa016c02d000200441d3814300460fc41f3802f1c46) (q (ReplayFast.packedGroup 3 0x240138011000e169400c8001001a008c1838078801b22e40498009004e004400385a500321ed4039800b11924b2c92c81cf016e068403b85d301d60f12005c009004e004400385a50032015400980028013006445c87b5001203c41518c068013009c00880070b4a00640058077072a12ac0048029075e003c6b2802e8013009c00880070b4a232496588c9001622e400f87b501e200340048073004e004400385a505f649640d0844900e1002e45c87b501e200340138011000e169423e910b001607bc5ad400b816a49fc00581428013009c00880070b4a006445c87b50002008c021847d2216183c0048b5a800f) (ReplayFast.packedGroup 1 0x5004e004400385a511721ed403980010042048400d800b1192000c234802e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35733 : (runProg 6 (evenMask 217) (s35733,get4 s35733 0) p35733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h22 h26 h48 h76 h82 h86 h88 h90 h94 h100 h102 h104 h106 h120
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u26 (R u22 (R u18 Z875 18) 22) 26)
  have u2 := (R u26 (R u22 (R u18 Z881 18) 22) 26)
  have u50 := (R u26 (R u22 (R u18 Z882 18) 22) 26)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35733 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u17 17),Z3813,(R Z7729 u94 94),(R (R (R u1 Z18 1) u2 2) u17 17)⟩,⟨Z966,(R Z4884 u106 106),Z966,Z966⟩,⟨(R (R u102 Z1976 102) u104 104),Z6026,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u26 Z2981 26),(R Z7020 u104 104),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z247,(R Z4076 u76 76),Z247,Z247⟩,⟨(R u22 Z1197 22),(R Z5049 u76 76),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2204,Z6298,Z2204,Z2204⟩,⟨(R u63 Z3127 63),Z7162,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u26 Z469 26),Z4426,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R Z1442 u90 90),(R Z5262 u20 20),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6500 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),(R Z7492 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z710,(R Z4728 u120 120),Z710,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5730,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2695 u120 120),Z6712,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3589,(R Z7571 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,Z7762,(R u65 Z63 65)⟩,⟨(R u22 Z1027 22),(R (R Z4914 u76 76) u106 106),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2029,Z6080,Z2029,Z2029⟩,⟨(R u63 Z3037 63),(R Z7086 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4138,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1291 26),Z5094,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2245,(R (R Z6360 u88 88) u94 94),Z2245,Z2245⟩,⟨Z3189,(R Z7316 u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z531 15),(R Z4486 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1495 u94 94),(R Z5302 u20 20),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2526 113),Z6548,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3328,(R Z7511 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z738 15),Z4755,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u100 Z1799 100),(R Z5822 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2753,(R Z6818 u94 94),Z2753,Z2753⟩,⟨Z3637,Z7632,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3978,Z7833,(R u65 Z127 65)⟩,⟨(R u22 Z1085 22),(R Z4955 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2128,Z6124,Z2128,Z2128⟩,⟨Z3086,(R Z7111 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z365,Z4188,Z365,Z365⟩,⟨Z1356,(R Z5165 u106 106),Z1356,Z1356⟩,⟨Z2303,(R Z6400 u88 88),Z2303,Z2303⟩,⟨Z3224,(R (R Z7400 u88 88) u94 94),Z3224,Z3224⟩⟩,⟨⟨Z589,(R Z4542 u120 120),Z589,Z589⟩,⟨(R u22 Z1514 22),Z5463,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2569 113),Z6600,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3436,(R Z7530 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z757 79),Z4800,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1868 100),(R Z5854 u120 120),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2855 u120 120),Z6898,(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3688,Z7674,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4028,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1154,(R (R Z5009 u76 76) u120 120),Z1154,Z1154⟩,⟨Z2147,Z6244,Z2147,Z2147⟩,⟨Z3109,Z7135,Z3109,Z3109⟩⟩,⟨⟨(R u1 Z414 1),Z4318,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,(R (R Z5219 u20 20) u120 120),Z1394,Z1394⟩,⟨(R u48 Z2349 48),(R Z6452 u94 94),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3251 127),(R Z7440 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z671,(R Z4656 u106 106),Z671,Z671⟩,⟨Z1627,(R Z5629 u120 120),Z1627,Z1627⟩,⟨(R u113 Z2633 113),Z6660,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3506,(R (R Z7551 u88 88) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4842 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1923,Z5980,Z1923,Z1923⟩,⟨(R u49 Z2926 49),(R Z6958 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3756,(R Z7703 u94 94),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,Z7737,(R u65 Z22 65)⟩,⟨Z1005,(R Z4891 u120 120),Z1005,Z1005⟩,⟨Z1983,Z6040,Z1983,Z1983⟩,⟨Z3002,Z7027,Z3002,Z3002⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4096 u76 76) u106 106),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1235,(R Z5056 u76 76),Z1235,Z1235⟩,⟨(R Z2214 u47 47),Z6314,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3151 127),Z7169,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4444 u106 106),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5267 u20 20),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u48 Z2468 48),(R Z6512 u94 94),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7499 u88 88),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z719,(R (R Z4734 u20 20) u76 76),Z719,Z719⟩,⟨(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),(R Z5736 u106 106),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50)⟩,⟨(R u49 Z2717 49),Z6742,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3596,(R Z7582 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,Z7775,(R u65 Z70 65)⟩,⟨(R Z1070 u86 86),(R Z4920 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u48 Z2050 48),Z6092,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z3051 127),(R Z7090 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4146,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z5120 u106 106),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2252,(R Z6368 u88 88),Z2252,Z2252⟩,⟨Z3197,(R Z7343 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z556 79),Z4496,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1501 26),(R (R Z5310 u20 20) u120 120),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2530 113),Z6562,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3355,(R (R (R Z7515 u88 88) u94 94) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z744 79),Z4762,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1847 100),Z5831,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u102 Z2787 102),(R Z6837 u94 94),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3644,(R Z7637 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z139,Z3990,Z7839,Z139⟩,⟨(R u22 (R u18 Z1089 18) 22),(R Z4964 u76 76),(R u22 (R u18 Z1089 18) 22),(R u22 (R u18 Z1089 18) 22)⟩,⟨(R Z2134 u106 106),Z6136,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3093,(R Z7118 u94 94),Z3093,Z3093⟩⟩,⟨⟨Z375,(R Z4206 u20 20),Z375,Z375⟩,⟨Z1366,(R Z5173 u106 106),Z1366,Z1366⟩,⟨(R Z2317 u47 47),(R Z6408 u94 94),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R Z3228 u94 94),(R Z7408 u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z621 15),Z4552,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 (R u22 Z1518 22) 26),(R (R Z5491 u106 106) u120 120),(R u26 (R u22 Z1518 22) 26),(R u26 (R u22 Z1518 22) 26)⟩,⟨(R u113 Z2575 113),Z6616,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,(R Z7537 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z761 15),Z4807,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1887,(R Z5872 u120 120),Z1887,Z1887⟩,⟨Z2871,(R Z6932 u88 88),Z2871,Z2871⟩,⟨Z3710,Z7684,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4042,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1176 u88 88),(R Z5031 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2151,Z6256,Z2151,Z2151⟩,⟨Z3113,Z7144,Z3113,Z3113⟩⟩,⟨⟨(R u65 Z434 65),Z4328,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,(R (R Z5240 u20 20) u106 106),Z1400,Z1400⟩,⟨Z2355,Z6472,Z2355,Z2355⟩,⟨(R u127 Z3255 127),Z7451,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z690,Z4676,Z690,Z690⟩,⟨Z1631,(R Z5640 u120 120),Z1631,Z1631⟩,⟨Z2645,Z6676,Z2645,Z2645⟩,⟨Z3531,(R Z7556 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R (R Z938 u17 17) u20 20),Z4853,(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R u102 Z1958 102),Z5994,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2943 113),(R Z6982 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3761,(R (R Z7713 u94 94) u104 104),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3842,(R Z7753 u104 104),(R u65 Z27 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4901 u120 120),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2001 u47 47),(R Z6048 u88 88),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7034,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4110 u76 76) u120 120),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1277,(R Z5062 u20 20),Z1277,Z1277⟩,⟨Z2230,Z6340,Z2230,Z2230⟩,⟨(R u127 Z3162 127),(R Z7293 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4460 u120 120),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1465,(R Z5291 u20 20),Z1465,Z1465⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6520 u94 94),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3294 127),(R Z7503 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4743 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1765,(R Z5744 u120 120),Z1765,Z1765⟩,⟨(R u113 Z2732 113),(R Z6782 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3616,(R Z7587 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,Z7804,(R u1 Z91 1)⟩,⟨Z1075,(R (R Z4926 u20 20) u76 76),Z1075,Z1075⟩,⟨Z2086,Z6106,Z2086,Z2086⟩,⟨(R u127 Z3062 127),(R Z7094 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4162 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z5133,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R u48 Z2261 48),(R (R Z6374 u88 88) u104 104),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3201,(R Z7352 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z574,Z4508,Z574,Z574⟩,⟨(R u26 Z1506 26),(R Z5436 u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2534 113),(R Z6576 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,(R (R Z7519 u88 88) u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z748 79),(R Z4769 u20 20),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1854 100),(R (R Z5840 u106 106) u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z2814 63),Z6873,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3651,(R Z7641 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u20 20) u36 36),Z4002,Z7850,(R (R (R Z164 u2 2) u20 20) u36 36)⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z4985 u76 76),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z2139,Z6150,Z2139,Z2139⟩,⟨Z3097,(R Z7123 u94 94),Z3097,Z3097⟩⟩,⟨⟨Z390,(R (R Z4228 u20 20) u106 106),Z390,Z390⟩,⟨Z1371,(R Z5180 u120 120),Z1371,Z1371⟩,⟨Z2327,Z6430,Z2327,Z2327⟩,⟨(R u63 Z3234 63),Z7422,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4632,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5497,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),Z6628,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,(R Z7542 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4812,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1894 u38 38),Z5922,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2880,Z6944,Z2880,Z2880⟩,⟨Z3719,(R (R Z7690 u94 94) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4050 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1181,(R (R Z5037 u76 76) u106 106),Z1181,Z1181⟩,⟨Z2155,Z6272,Z2155,Z2155⟩,⟨Z3117,(R Z7152 u104 104),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z446 65),Z4352,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1407 26),(R Z5246 u20 20),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u48 Z2364 48),Z6482,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3259 127),Z7479,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z694,Z4692,Z694,Z694⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5656 u106 106),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R (R (R Z2671 u20 20) u36 36) u50 50),Z6688,(R (R (R Z2671 u20 20) u36 36) u50 50),(R (R (R Z2671 u20 20) u36 36) u50 50)⟩,⟨Z3550,(R Z7560 u88 88),Z3550,Z3550⟩⟩,⟨⟨Z949,Z4858,Z949,Z949⟩,⟨(R u102 Z1968 102),(R Z6002 u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2953 113),(R Z6986 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3765,(R Z7718 u94 94),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,Z7757,(R u65 Z31 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4906 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2024 u104 104),Z6064,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3024 63),(R Z7082 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4118 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1285 u90 90),(R Z5071 u20 20),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2240,(R Z6352 u88 88),Z2240,Z2240⟩,⟨(R u127 Z3166 127),(R (R Z7309 u88 88) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z512,Z4470,Z512,Z512⟩,⟨Z1490,(R (R Z5296 u20 20) u106 106),Z1490,Z1490⟩,⟨(R u49 Z2515 49),(R Z6528 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,(R Z7507 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z731 15),(R Z4749 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1789 u36 36),(R Z5817 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6803 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3620,Z7625,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R Z7818 u104 104),(R u65 Z116 65)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R (R Z4932 u20 20) u76 76),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z2108,(R Z6116 u88 88),Z2108,Z2108⟩,⟨Z3073,Z7104,Z3073,Z3073⟩⟩,⟨⟨Z356,Z4172,Z356,Z356⟩,⟨(R u26 (R u18 Z1308 18) 26),Z5143,(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2295,(R Z6388 u88 88),Z2295,Z2295⟩,⟨Z3211,(R Z7381 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z585,(R Z4528 u106 106),Z585,Z585⟩,⟨Z1510,(R Z5457 u106 106),Z1510,Z1510⟩,⟨(R u113 Z2538 113),Z6592,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,(R Z7525 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4777 u20 20) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1864 100),(R Z5845 u106 106),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u127 Z2847 127),(R Z6894 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3670,Z7651,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4008,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1129,(R Z5000 u76 76),Z1129,Z1129⟩,⟨Z2143,Z6164,Z2143,Z2143⟩,⟨Z3105,Z7128,Z3105,Z3105⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4242 u20 20) u120 120),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1389,(R Z5191 u120 120),Z1389,Z1389⟩,⟨Z2344,Z6440,Z2344,Z2344⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7435 u94 94),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4646,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5601 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),(R Z6644 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,(R (R Z7547 u88 88) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z786 79),(R Z4835 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1901 102),Z5960,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2884,(R Z6954 u88 88),Z2884,Z2884⟩,⟨Z3733,(R Z7694 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4062 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1190,(R (R Z5044 u76 76) u120 120),Z1190,Z1190⟩,⟨Z2159,Z6290,Z2159,Z2159⟩,⟨Z3121,(R Z7157 u104 104),Z3121,Z3121⟩⟩,⟨⟨(R u65 Z452 65),Z4366,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1427,(R (R Z5255 u20 20) u120 120),Z1427,Z1427⟩,⟨(R u102 Z2383 102),Z6492,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3264,Z7486,Z3264,Z3264⟩⟩,⟨⟨Z702,Z4708,Z702,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5688 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2683 100),Z6702,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3572,(R Z7564 u88 88),Z3572,Z3572⟩⟩,⟨⟨Z960,(R Z4880 u120 120),Z960,Z960⟩,⟨(R (R u102 Z1972 102) u104 104),Z6016,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2961,(R Z6990 u94 94),Z2961,Z2961⟩,⟨Z3794,(R Z7725 u94 94),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R Z7730 u94 94),(R u65 Z19 65)⟩,⟨Z967,(R (R Z4886 u106 106) u120 120),Z967,Z967⟩,⟨Z1977,Z6028,Z1977,Z1977⟩,⟨(R u26 Z2984 26),Z7022,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4080 u76 76),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1198 22),(R Z5050 u76 76),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R Z2210 u47 47),Z6302,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 Z3128 63),Z7163,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4428,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5263 u20 20),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6504 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),(R (R Z7494 u88 88) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z712,Z4730,Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5732 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,Z6719,Z2700,Z2700⟩,⟨Z3591,Z7573,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,Z7763,(R u65 Z65 65)⟩,⟨Z1063,(R Z4916 u76 76),Z1063,Z1063⟩,⟨(R u48 Z2038 48),Z6084,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u127 Z3045 127),(R Z7087 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4140,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R Z5095 u106 106),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2246,(R Z6362 u88 88),Z2246,Z2246⟩,⟨Z3194,(R Z7318 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z550 79),(R Z4488 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1496 u94 94),(R (R Z5304 u20 20) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2527 113),Z6552,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,(R (R Z7512 u88 88) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4757,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u100 Z1800 100),Z5823,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u22 Z2757 22),Z6827,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3639,(R Z7633 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3980,Z7835,(R u65 Z128 65)⟩,⟨(R u22 Z1086 22),(R (R Z4959 u76 76) u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2130 u106 106),(R Z6126 u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3087,Z7112,Z3087,Z3087⟩⟩,⟨⟨Z366,(R Z4194 u20 20),Z366,Z366⟩,⟨Z1362,Z5167,Z1362,Z1362⟩,⟨Z2304,Z6402,Z2304,Z2304⟩,⟨(R Z3225 u94 94),(R (R Z7404 u88 88) u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z590,(R Z4544 u120 120),Z590,Z590⟩,⟨(R u22 Z1515 22),(R Z5481 u106 106),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2570 113),(R Z6604 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3437,(R (R Z7532 u88 88) u104 104),Z3437,Z3437⟩⟩,⟨⟨Z758,Z4802,Z758,Z758⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z5860 u120 120),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2860,Z6900,Z2860,Z2860⟩,⟨Z3691,Z7677,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4032,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1167,(R Z5010 u76 76),Z1167,Z1167⟩,⟨Z2148,Z6248,Z2148,Z2148⟩,⟨Z3110,Z7136,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z415 1),Z4320,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1395 26),(R Z5220 u20 20),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u48 Z2351 48),Z6456,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3252 127),(R Z7441 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z686,(R (R Z4664 u106 106) u120 120),Z686,Z686⟩,⟨Z1628,Z5630,Z1628,Z1628⟩,⟨(R u113 Z2634 113),Z6664,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3527,(R Z7552 u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4846 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1955 102),Z5984,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2929 49),(R Z6971 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3758,(R Z7704 u94 94),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,Z7740,(R u65 Z23 65)⟩,⟨Z1006,Z4892,Z1006,Z1006⟩,⟨Z1984,Z6042,Z1984,Z1984⟩,⟨(R Z3012 u106 106),Z7028,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4098 u76 76),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u26 Z1236 26),(R Z5058 u20 20),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2217,Z6328,Z2217,Z2217⟩,⟨(R u127 Z3152 127),Z7170,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z481 u2 2),Z4448,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨Z1447,(R (R Z5285 u20 20) u106 106),Z1447,Z1447⟩,⟨(R u48 Z2469 48),(R Z6514 u94 94),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R u63 Z3273 63),(R Z7500 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4736 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R (R Z1736 u2 2) u36 36) u50 50),(R Z5737 u106 106),(R (R (R Z1736 u2 2) u36 36) u50 50),(R (R (R Z1736 u2 2) u36 36) u50 50)⟩,⟨(R u49 Z2719 49),Z6744,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,(R Z7583 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3875,Z7786,(R Z87 u82 82)⟩,⟨(R Z1071 u86 86),(R (R Z4922 u20 20) u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6096,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3056 127),(R Z7091 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4148,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1298 26),(R Z5124 u120 120),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u48 Z2254 48),(R Z6370 u88 88),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3198,(R Z7348 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z557 79),(R Z4502 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1502 22),(R (R Z5311 u20 20) u120 120),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2531 113),Z6564,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,(R (R Z7516 u88 88) u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z745 79),Z4763,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1848 100),(R Z5835 u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u102 Z2796 102),(R Z6838 u94 94),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3645,(R Z7638 u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,Z3992,Z7841,Z141⟩,⟨(R u22 Z1090 22),(R Z4980 u76 76),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2135,Z6140,Z2135,Z2135⟩,⟨Z3094,(R Z7120 u94 94),Z3094,Z3094⟩⟩,⟨⟨Z377,(R Z4210 u20 20),Z377,Z377⟩,⟨Z1367,(R (R Z5175 u106 106) u120 120),Z1367,Z1367⟩,⟨(R Z2318 u47 47),Z6410,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3229 u94 94),(R Z7409 u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4624 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1519 26),(R Z5492 u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2594,Z6620,Z2594,Z2594⟩,⟨Z3454,(R Z7538 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4808,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1891,Z5882,Z1891,Z1891⟩,⟨Z2872,Z6934,Z2872,Z2872⟩,⟨Z3713,Z7685,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4044,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1177 u88 88),(R (R Z5033 u76 76) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2152,Z6260,Z2152,Z2152⟩,⟨Z3114,Z7146,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z437 65),Z4340,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1401,(R Z5241 u20 20),Z1401,Z1401⟩,⟨Z2358,Z6474,Z2358,Z2358⟩,⟨(R u127 Z3256 127),Z7459,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z691,(R Z4682 u120 120),Z691,Z691⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5644 u120 120),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2647,Z6680,Z2647,Z2647⟩,⟨Z3533,(R Z7557 u88 88),Z3533,Z3533⟩⟩,⟨⟨(R (R Z940 u17 17) u20 20),Z4854,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u102 Z1959 102),Z5996,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2946 113),(R Z6983 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3762,(R (R Z7714 u94 94) u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,Z7754,(R u65 Z28 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4902 u120 120),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2002 u47 47),Z6052,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7054 u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4112 u76 76) u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1280,(R Z5065 u20 20),Z1280,Z1280⟩,⟨Z2236,Z6342,Z2236,Z2236⟩,⟨(R u127 Z3163 127),(R Z7296 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4464,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1469,(R (R Z5292 u20 20) u106 106),Z1469,Z1469⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6522 u94 94),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u127 Z3297 127),(R Z7504 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4744 u76 76) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1782,Z5746,Z1782,Z1782⟩,⟨(R u113 Z2733 113),(R Z6794 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3617,Z7596,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,Z7807,(R u1 Z92 1)⟩,⟨(R u22 (R u18 Z1077 18) 22),(R (R Z4929 u20 20) u76 76),(R u22 (R u18 Z1077 18) 22),(R u22 (R u18 Z1077 18) 22)⟩,⟨Z2087,Z6108,Z2087,Z2087⟩,⟨(R u127 Z3063 127),(R Z7096 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4164 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 (R u18 Z1305 18) 26),Z5137,(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R Z2266 u36 36),(R (R Z6376 u88 88) u104 104),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3203,Z7364,Z3203,Z3203⟩⟩,⟨⟨Z579,Z4510,Z579,Z579⟩,⟨(R u26 Z1507 26),(R Z5440 u120 120),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2535 113),Z6580,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,(R (R Z7520 u88 88) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z749 79),(R Z4771 u20 20),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1858 100),(R Z5841 u106 106),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u63 Z2815 63),Z6876,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3661,(R Z7642 u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u20 20) u36 36),Z4004,(R (R (R Z165 u2 2) u20 20) u36 36),(R (R (R Z165 u2 2) u20 20) u36 36)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R (R Z4988 u76 76) u120 120),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨Z2140,Z6152,Z2140,Z2140⟩,⟨Z3099,(R Z7124 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R Z400 u88 88),(R Z4230 u20 20),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1375,(R Z5184 u120 120),Z1375,Z1375⟩,⟨Z2329,Z6432,Z2329,Z2329⟩,⟨(R u63 Z3236 63),(R Z7423 u94 94),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4638 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5506 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),(R Z6632 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3462,(R Z7544 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z766 15),Z4827,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1896 u38 38),(R Z5926 u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2881,(R Z6947 u88 88),Z2881,Z2881⟩,⟨Z3722,(R Z7691 u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4052 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1184 22),(R (R (R Z5039 u76 76) u106 106) u120 120),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2156,Z6276,Z2156,Z2156⟩,⟨Z3118,(R Z7153 u104 104),Z3118,Z3118⟩⟩,⟨⟨(R u65 Z447 65),(R Z4358 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1410 26),(R Z5247 u20 20),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2367,Z6484,Z2367,Z2367⟩,⟨(R u127 Z3260 127),Z7480,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z695,(R Z4698 u120 120),Z695,Z695⟩,⟨(R Z1657 u88 88),Z5658,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R (R Z2673 u20 20) u36 36) u50 50),Z6692,(R (R (R Z2673 u20 20) u36 36) u50 50),(R (R (R Z2673 u20 20) u36 36) u50 50)⟩,⟨Z3551,(R Z7561 u88 88),Z3551,Z3551⟩⟩,⟨⟨Z950,(R Z4876 u106 106),Z950,Z950⟩,⟨(R u102 Z1969 102),(R Z6004 u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2955 113),(R Z6987 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3767,(R Z7721 u94 94),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3860,Z7758,(R u65 Z32 65)⟩,⟨Z1023,(R Z4908 u76 76),Z1023,Z1023⟩,⟨(R Z2025 u104 104),Z6068,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3025 63),(R Z7083 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4120 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1286 u90 90),(R Z5072 u20 20),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2241,(R Z6354 u88 88),Z2241,Z2241⟩,⟨Z3175,(R Z7311 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z518 15),Z4472,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1491,(R (R Z5297 u20 20) u106 106),Z1491,Z1491⟩,⟨(R u49 Z2516 49),(R Z6532 u94 94),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3319,(R Z7508 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z732 15),(R Z4750 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1796 100),(R Z5818 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2744 113),(R Z6804 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3632,Z7626,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R Z7824 u104 104),(R u65 Z117 65)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R (R (R Z4934 u20 20) u76 76) u120 120),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z2121,Z6118,Z2121,Z2121⟩,⟨Z3080,Z7106,Z3080,Z3080⟩⟩,⟨⟨Z357,(R Z4178 u120 120),Z357,Z357⟩,⟨(R u26 Z1311 26),(R Z5145 u120 120),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2300,(R Z6394 u88 88),Z2300,Z2300⟩,⟨Z3214,Z7388,Z3214,Z3214⟩⟩,⟨⟨Z586,Z4532,Z586,Z586⟩,⟨(R u26 (R u22 Z1511 22) 26),Z5458,(R u26 (R u22 Z1511 22) 26),(R u26 (R u22 Z1511 22) 26)⟩,⟨(R u113 Z2539 113),Z6596,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3432,(R Z7526 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4781 u20 20) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5846 u106 106),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u127 Z2849 127),Z6895,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3680,(R Z7670 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4018,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1130,(R Z5004 u76 76),Z1130,Z1130⟩,⟨Z2144,Z6168,Z2144,Z2144⟩,⟨Z3106,Z7131,Z3106,Z3106⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4244 u20 20) u120 120),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1390,(R Z5211 u20 20),Z1390,Z1390⟩,⟨Z2345,Z6444,Z2345,Z2345⟩,⟨(R u127 Z3248 127),(R Z7436 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4648,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5605 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),(R Z6648 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3467,(R (R Z7548 u88 88) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z787 79),Z4836,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1905 102),Z5968,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2885,(R Z6955 u88 88),Z2885,Z2885⟩,⟨Z3735,(R Z7695 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4064 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1191,(R Z5045 u76 76),Z1191,Z1191⟩,⟨Z2189,Z6292,Z2189,Z2189⟩,⟨Z3122,Z7158,Z3122,Z3122⟩⟩,⟨⟨Z455,Z4368,Z455,Z455⟩,⟨Z1429,(R Z5256 u20 20),Z1429,Z1429⟩,⟨Z2384,(R Z6494 u94 94),Z2384,Z2384⟩,⟨(R u63 Z3265 63),(R Z7489 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z704,(R Z4722 u120 120),Z704,Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5705 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2687 100),Z6704,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3575,(R Z7565 u88 88),Z3575,Z3575⟩⟩,⟨⟨Z961,Z4881,Z961,Z961⟩,⟨(R (R u102 Z1973 102) u104 104),Z6020,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2965,(R Z6991 u94 94),Z2965,Z2965⟩,⟨Z3795,(R Z7726 u94 94),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R Z7731 u94 94),(R u65 Z20 65)⟩,⟨Z969,(R Z4887 u106 106),Z969,Z969⟩,⟨Z1978,Z6030,Z1978,Z1978⟩,⟨(R Z2986 u50 50),Z7023,(R Z2986 u50 50),(R Z2986 u50 50)⟩⟩,⟨⟨(R (R Z269 u2 2) u38 38),(R Z4092 u76 76),(R (R Z269 u2 2) u38 38),(R (R Z269 u2 2) u38 38)⟩,⟨Z1202,(R (R Z5054 u76 76) u120 120),Z1202,Z1202⟩,⟨(R Z2211 u47 47),Z6310,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u63 Z3138 63),Z7165,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z472,Z4438,Z472,Z472⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5265 u20 20) u120 120),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6508 u94 94) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7496 u88 88),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z715,Z4732,Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5733 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6720 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3593,Z7577,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,Z7765,(R u65 Z66 65)⟩,⟨Z1065,(R (R Z4918 u76 76) u120 120),Z1065,Z1065⟩,⟨(R u48 Z2039 48),Z6088,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u127 Z3049 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4142,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1294 26),(R Z5099 u120 120),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u48 Z2248 48),(R Z6364 u88 88),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3195,(R Z7319 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z551 79),Z4492,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1497 u94 94),(R Z5305 u20 20),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2528 113),Z6556,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,(R (R Z7513 u88 88) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z742 79),Z4760,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,(R Z5825 u120 120),Z1817,Z1817⟩,⟨(R u22 Z2768 22),(R Z6829 u94 94),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3641,(R Z7634 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3982 u20 20),Z7836,(R u65 Z129 65)⟩,⟨(R u22 (R u18 Z1087 18) 22),(R Z4960 u76 76),(R u22 (R u18 Z1087 18) 22),(R u22 (R u18 Z1087 18) 22)⟩,⟨(R Z2131 u106 106),(R Z6128 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3091,Z7116,Z3091,Z3091⟩⟩,⟨⟨Z369,(R Z4202 u20 20),Z369,Z369⟩,⟨Z1363,(R Z5169 u120 120),Z1363,Z1363⟩,⟨Z2312,Z6404,Z2312,Z2312⟩,⟨(R Z3226 u94 94),(R Z7406 u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z591,Z4548,Z591,Z591⟩,⟨Z1516,(R Z5488 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2572 113),Z6608,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3439,(R Z7534 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z759 15),Z4805,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5861 u120 120),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2865,(R Z6921 u94 94),Z2865,Z2865⟩,⟨Z3697,Z7680,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4038 u120 120),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1168,(R (R Z5029 u76 76) u106 106),Z1168,Z1168⟩,⟨Z2149,(R Z6250 u94 94),Z2149,Z2149⟩,⟨Z3111,Z7139,Z3111,Z3111⟩⟩,⟨⟨(R u1 Z424 1),Z4322,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1397 26),(R Z5236 u20 20),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u48 Z2352 48),Z6460,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3253 127),(R Z7442 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,(R Z4668 u106 106),Z688,Z688⟩,⟨Z1629,(R (R Z5635 u106 106) u120 120),Z1629,Z1629⟩,⟨(R u113 Z2635 113),Z6668,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3528,(R Z7553 u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4851,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1956 102),(R Z5986 u94 94),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2932 49),Z6977,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3759,(R Z7707 u94 94),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,Z7744,(R u65 Z24 65)⟩,⟨Z1016,(R Z4895 u120 120),Z1016,Z1016⟩,⟨(R Z1998 u47 47),Z6044,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z3013 u90 90),Z7029,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z284,(R Z4100 u76 76),Z284,Z284⟩,⟨Z1273,(R Z5060 u20 20),Z1273,Z1273⟩,⟨Z2219,Z6332,Z2219,Z2219⟩,⟨(R u127 Z3153 127),Z7171,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4452,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1452,(R (R Z5289 u20 20) u120 120),Z1452,Z1452⟩,⟨(R u48 (R Z2475 u47 47) 48),(R Z6516 u94 94),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7501 u88 88) u94 94),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4738 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5740 u120 120),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2727 113),Z6746,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3614,(R Z7584 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3876,Z7788,Z88⟩,⟨(R Z1072 u86 86),(R (R Z4924 u20 20) u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2083,Z6098,Z2083,Z2083⟩,⟨(R u127 Z3057 127),(R Z7092 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4158,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 (R u18 Z1299 18) 26),Z5127,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R u48 Z2255 48),(R Z6372 u88 88),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3199,(R Z7349 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R Z562 u76 76),(R Z4504 u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1504,(R Z5312 u20 20),Z1504,Z1504⟩,⟨(R u113 Z2532 113),Z6568,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,(R (R Z7517 u88 88) u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z746 79),(R Z4765 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1852 100),(R Z5836 u120 120),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6868 u104 104),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3647,(R Z7639 u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z146,Z3998,Z7845,Z146⟩,⟨(R u22 Z1091 22),(R Z4983 u76 76),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2137,(R Z6144 u104 104),Z2137,Z2137⟩,⟨Z3095,(R (R Z7121 u94 94) u104 104),Z3095,Z3095⟩⟩,⟨⟨Z378,(R Z4212 u20 20),Z378,Z378⟩,⟨Z1369,(R Z5176 u106 106),Z1369,Z1369⟩,⟨(R Z2319 u47 47),Z6412,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3232 63),(R Z7410 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4628,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1520 22),(R Z5493 u106 106),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2595 49),Z6624,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3456,(R (R Z7539 u88 88) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z763 15),(R Z4810 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1892 u38 38),Z5890,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2875,(R Z6935 u94 94),Z2875,Z2875⟩,⟨Z3716,(R Z7688 u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4046,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1179 u88 88),(R Z5034 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2153,Z6264,Z2153,Z2153⟩,⟨Z3115,Z7148,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z440 65),(R Z4344 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,(R (R Z5244 u20 20) u120 120),Z1404,Z1404⟩,⟨(R u48 Z2360 48),Z6476,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3257 127),(R Z7469 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z692,(R Z4684 u120 120),Z692,Z692⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5650 u120 120),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R (R Z2668 u36 36) u50 50),Z6684,(R (R Z2668 u36 36) u50 50),(R (R Z2668 u36 36) u50 50)⟩,⟨Z3536,(R Z7558 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z4856 u120 120),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u102 Z1960 102),Z5998,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2947 113),(R Z6984 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3763,(R (R Z7716 u94 94) u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3848,Z7755,(R u65 Z29 65)⟩,⟨(R Z1020 u82 82),Z4903,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2015,Z6056,Z2015,Z2015⟩,⟨(R (R Z3017 u90 90) u106 106),Z7070,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4114 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1282 u90 90),(R (R Z5066 u20 20) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2237,Z6346,Z2237,Z2237⟩,⟨(R u127 Z3164 127),Z7305,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4466,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1470,(R (R Z5293 u20 20) u106 106),Z1470,Z1470⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z6524 u94 94),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨(R (R Z3316 u112 112) u120 120),(R (R Z7505 u88 88) u104 104),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4745 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1783,(R Z5750 u120 120),Z1783,Z1783⟩,⟨(R u113 Z2738 113),(R (R Z6795 u88 88) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3618,(R Z7617 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,Z7811,(R u1 Z104 1)⟩,⟨(R u22 Z1078 22),(R (R (R Z4930 u20 20) u76 76) u106 106),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2096,Z6110,Z2096,Z2096⟩,⟨Z3068,(R Z7100 u104 104),Z3068,Z3068⟩⟩,⟨⟨Z349,Z4168,Z349,Z349⟩,⟨(R u26 (R u18 Z1306 18) 26),Z5140,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R u100 Z2276 100),(R Z6380 u88 88),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3208,Z7365,Z3208,Z3208⟩⟩,⟨⟨Z580,Z4512,Z580,Z580⟩,⟨(R u22 Z1508 22),(R Z5447 u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2536 113),Z6584,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3397,(R (R Z7521 u88 88) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z750 79),(R Z4773 u20 20),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1859 100),(R Z5842 u106 106),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u63 Z2826 63),Z6880,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3663,Z7646,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u20 20) u36 36),Z4006,(R (R (R Z167 u2 2) u20 20) u36 36),(R (R (R Z167 u2 2) u20 20) u36 36)⟩,⟨(R u22 Z1096 22),(R Z4989 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2141,Z6156,Z2141,Z2141⟩,⟨Z3100,(R Z7126 u94 94),Z3100,Z3100⟩⟩,⟨⟨(R Z401 u104 104),(R Z4232 u20 20),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1376,Z5186,Z1376,Z1376⟩,⟨Z2342,Z6436,Z2342,Z2342⟩,⟨(R u63 Z3237 63),Z7432,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4640 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5507 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6636 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3463,(R Z7545 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4830,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u102 Z1899 102),Z5942,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2882,(R (R Z6948 u88 88) u94 94),Z2882,Z2882⟩,⟨Z3724,(R Z7692 u94 94),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4054 u20 20) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1185 22),(R (R Z5040 u76 76) u106 106),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2157,Z6280,Z2157,Z2157⟩,⟨Z3119,(R Z7155 u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z449 65),(R Z4360 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1413,(R Z5250 u20 20),Z1413,Z1413⟩,⟨(R Z2373 u38 38),Z6488,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3261 127),Z7481,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z696,(R Z4700 u120 120),Z696,Z696⟩,⟨Z1659,(R Z5660 u120 120),Z1659,Z1659⟩,⟨(R u100 Z2681 100),Z6696,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3563,(R Z7562 u88 88),Z3563,Z3563⟩⟩,⟨⟨Z951,Z4877,Z951,Z951⟩,⟨(R u102 Z1970 102),Z6008,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2956 113),(R Z6988 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3773,(R Z7722 u94 94),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3861,Z7759,(R u65 Z34 65)⟩,⟨(R u22 Z1025 22),(R Z4910 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2027 u104 104),Z6072,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3031 63),(R (R Z7084 u88 88) u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4124 u20 20),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1287,Z5089,Z1287,Z1287⟩,⟨Z2242,(R Z6356 u88 88),Z2242,Z2242⟩,⟨Z3177,(R (R Z7313 u88 88) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z519 15),Z4482,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1492,(R Z5298 u20 20),Z1492,Z1492⟩,⟨(R (R u49 (R Z2524 u17 17) 49) u50 50),Z6536,(R (R u49 (R Z2524 u17 17) 49) u50 50),(R (R u49 (R Z2524 u17 17) 49) u50 50)⟩,⟨Z3320,(R Z7509 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z735 15),(R Z4751 u20 20),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1797 100),(R (R Z5820 u106 106) u120 120),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2745 113),(R Z6805 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3633,Z7629,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3974 u76 76),(R Z7825 u104 104),(R u65 Z118 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R (R Z4935 u20 20) u76 76),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z2122,Z6120,Z2122,Z2122⟩,⟨Z3082,(R Z7107 u94 94),Z3082,Z3082⟩⟩,⟨⟨Z359,(R Z4180 u120 120),Z359,Z359⟩,⟨Z1341,Z5146,Z1341,Z1341⟩,⟨Z2301,(R Z6396 u88 88),Z2301,Z2301⟩,⟨Z3217,Z7389,Z3217,Z3217⟩⟩,⟨⟨Z587,Z4534,Z587,Z587⟩,⟨(R u26 Z1512 26),(R Z5461 u120 120),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2540 113),Z6597,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3433,(R Z7527 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z754 79),(R Z4782 u20 20),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5850 u106 106) u120 120),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u127 Z2850 127),Z6896,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3684,(R Z7671 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z179,Z4020,Z179,Z179⟩,⟨Z1142,(R (R Z5005 u76 76) u106 106),Z1142,Z1142⟩,⟨Z2145,(R Z6240 u88 88),Z2145,Z2145⟩,⟨Z3107,Z7132,Z3107,Z3107⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4248 u20 20),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1392,(R Z5214 u20 20),Z1392,Z1392⟩,⟨Z2347,Z6448,Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R (R Z7437 u94 94) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4652 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5606,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),(R Z6652 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,(R (R Z7549 u88 88) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z792 79),Z4837,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1906 102),Z5970,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2912,(R Z6956 u88 88),Z2912,Z2912⟩,⟨Z3739,(R Z7696 u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4072 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1192,(R Z5046 u76 76),Z1192,Z1192⟩,⟨Z2191,(R Z6294 u88 88),Z2191,Z2191⟩,⟨Z3123,Z7159,Z3123,Z3123⟩⟩,⟨⟨Z459,Z4422,Z459,Z459⟩,⟨Z1438,(R Z5260 u20 20),Z1438,Z1438⟩,⟨(R u102 Z2394 102),(R Z6496 u94 94),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3266 63),(R (R Z7490 u88 88) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z706,(R Z4724 u120 120),Z706,Z706⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5725 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2689 100),Z6706,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3578,(R Z7566 u88 88),Z3578,Z3578⟩⟩,⟨⟨Z964,Z4882,Z964,Z964⟩,⟨(R (R u102 Z1974 102) u104 104),Z6022,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2977,Z6999,Z2977,Z2977⟩,⟨Z3799,(R Z7727 u94 94),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R Z7732 u94 94),(R u65 Z21 65)⟩,⟨Z1004,(R Z4888 u106 106),Z1004,Z1004⟩,⟨Z1980,Z6032,Z1980,Z1980⟩,⟨Z2992,Z7026,Z2992,Z2992⟩⟩,⟨⟨Z275,(R (R Z4094 u76 76) u106 106),Z275,Z275⟩,⟨(R Z1207 u20 20),(R (R Z5055 u76 76) u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2212 u47 47),Z6312,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3140 63),Z7166,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4440,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1445 u76 76),(R Z5266 u20 20),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u48 Z2465 48),(R Z6510 u94 94),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u63 Z3271 63),(R Z7498 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4733 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1712,(R (R Z5735 u106 106) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2712 49),(R Z6734 u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3595,(R (R Z7581 u94 94) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,Z7767,(R u65 Z68 65)⟩,⟨Z1069,(R Z4919 u76 76),Z1069,Z1069⟩,⟨Z2040,Z6090,Z2040,Z2040⟩,⟨(R u127 Z3050 127),(R Z7089 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4144,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 (R u18 Z1296 18) 26),Z5116,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R u48 Z2249 48),(R Z6366 u88 88),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3196,Z7341,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z555 79),Z4494,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R Z5306 u20 20),Z1499,Z1499⟩,⟨(R u113 Z2529 113),Z6560,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3353,(R (R Z7514 u88 88) u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z743 79),(R Z4761 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1846 100),(R Z5829 u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2774 u38 38) u50 50),(R (R Z6832 u94 94) u104 104),(R (R Z2774 u38 38) u50 50),(R (R Z2774 u38 38) u50 50)⟩,⟨Z3642,(R (R Z7636 u94 94) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3984 u20 20),Z7837,(R u65 Z130 65)⟩,⟨(R u22 (R u18 Z1088 18) 22),(R (R Z4963 u76 76) u120 120),(R u22 (R u18 Z1088 18) 22),(R u22 (R u18 Z1088 18) 22)⟩,⟨(R Z2133 u106 106),Z6132,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3092,Z7117,Z3092,Z3092⟩⟩,⟨⟨Z372,(R Z4204 u20 20),Z372,Z372⟩,⟨Z1364,(R Z5172 u106 106),Z1364,Z1364⟩,⟨Z2313,(R Z6406 u94 94),Z2313,Z2313⟩,⟨(R Z3227 u94 94),(R Z7407 u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z618,Z4550,Z618,Z618⟩,⟨(R u26 (R u22 Z1517 22) 26),(R Z5489 u106 106),(R u26 (R u22 Z1517 22) 26),(R u26 (R u22 Z1517 22) 26)⟩,⟨(R u113 Z2573 113),Z6612,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3451,(R Z7535 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z760 15),(R Z4806 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,(R Z5867 u120 120),Z1871,Z1871⟩,⟨Z2866,Z6930,Z2866,Z2866⟩,⟨Z3703,Z7681,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4040 u120 120),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1171,(R Z5030 u76 76),Z1171,Z1171⟩,⟨Z2150,(R Z6252 u94 94),Z2150,Z2150⟩,⟨Z3112,Z7141,Z3112,Z3112⟩⟩,⟨⟨(R u1 Z426 1),Z4326,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1398 26),(R Z5239 u20 20),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2354,Z6464,Z2354,Z2354⟩,⟨(R u127 Z3254 127),(R Z7443 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z689,(R Z4672 u106 106),Z689,Z689⟩,⟨Z1630,(R Z5636 u106 106),Z1630,Z1630⟩,⟨(R u113 Z2636 113),Z6672,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3530,(R Z7555 u88 88),Z3530,Z3530⟩⟩,⟨⟨Z917,(R Z4852 u106 106),Z917,Z917⟩,⟨(R u102 Z1957 102),(R Z5988 u94 94),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2940 113),Z6980,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3760,(R Z7710 u94 94),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,Z7747,(R u65 Z25 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4897,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z1999 u47 47),(R Z6046 u88 88),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R (R Z3014 u90 90) u106 106),Z7033,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4104 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1274,(R Z5061 u20 20),Z1274,Z1274⟩,⟨Z2224,Z6338,Z2224,Z2224⟩,⟨(R u127 Z3154 127),Z7172,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4458 u120 120),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1464,(R Z5290 u20 20),Z1464,Z1464⟩,⟨(R u48 (R Z2476 u47 47) 48),(R Z6518 u94 94),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨(R u127 Z3291 127),(R Z7502 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4740 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5741,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2731 113),(R Z6779 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3615,(R Z7586 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3878,Z7793,(R u1 Z90 1)⟩,⟨(R Z1074 u86 86),(R (R Z4925 u20 20) u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2084,Z6100,Z2084,Z2084⟩,⟨(R u127 Z3061 127),(R Z7093 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4160,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z5131 u106 106),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2258,(R (R Z6373 u88 88) u104 104),Z2258,Z2258⟩,⟨Z3200,(R Z7351 u94 94),Z3200,Z3200⟩⟩,⟨⟨Z569,Z4506,Z569,Z569⟩,⟨(R u26 (R u22 Z1505 22) 26),Z5432,(R u26 (R u22 Z1505 22) 26),(R u26 (R u22 Z1505 22) 26)⟩,⟨(R u113 Z2533 113),Z6572,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3380,(R (R Z7518 u88 88) u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z747 79),Z4766,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1853 100),(R Z5838 u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2806,Z6870,Z2806,Z2806⟩,⟨Z3649,(R Z7640 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u36 36),Z4000,Z7846,(R (R Z163 u2 2) u36 36)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R (R Z4984 u76 76) u106 106),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨Z2138,Z6148,Z2138,Z2138⟩,⟨Z3096,(R Z7122 u94 94),Z3096,Z3096⟩⟩,⟨⟨Z380,(R (R Z4226 u20 20) u106 106),Z380,Z380⟩,⟨Z1370,(R Z5177 u106 106),Z1370,Z1370⟩,⟨Z2326,Z6416,Z2326,Z2326⟩,⟨(R u63 Z3233 63),(R Z7412 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4630,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5496 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2596 49),Z6625,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3458,(R Z7541 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z764 15),Z4811,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1893 u38 38),Z5918,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2878,(R Z6939 u104 104),Z2878,Z2878⟩,⟨Z3718,(R Z7689 u94 94),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4048,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1180 u88 88),(R (R Z5036 u76 76) u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2154,(R Z6268 u104 104),Z2154,Z2154⟩,⟨Z3116,Z7151,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z441 65),Z4348,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1406 26),(R Z5245 u20 20),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u48 Z2361 48),Z6480,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3258 127),(R Z7472 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z693,Z4686,Z693,Z693⟩,⟨(R Z1655 u94 94),(R Z5651 u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R (R Z2670 u20 20) u36 36) u50 50),Z6686,(R (R (R Z2670 u20 20) u36 36) u50 50),(R (R (R Z2670 u20 20) u36 36) u50 50)⟩,⟨Z3545,(R Z7559 u88 88),Z3545,Z3545⟩⟩,⟨⟨Z948,Z4857,Z948,Z948⟩,⟨(R u102 Z1967 102),Z6000,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2952 113),(R (R Z6985 u94 94) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3764,(R (R Z7717 u94 94) u104 104),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,Z7756,(R u65 Z30 65)⟩,⟨(R Z1021 u88 88),(R (R Z4904 u20 20) u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2016,(R Z6060 u94 94),Z2016,Z2016⟩,⟨Z3018,Z7081,Z3018,Z3018⟩⟩,⟨⟨Z300,(R Z4116 u76 76),Z300,Z300⟩,⟨(R Z1283 u90 90),(R (R Z5070 u20 20) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2238,(R Z6350 u88 88),Z2238,Z2238⟩,⟨(R u127 Z3165 127),(R Z7308 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4468,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1471,(R (R (R Z5295 u20 20) u106 106) u120 120),Z1471,Z1471⟩,⟨(R u49 Z2514 49),(R Z6526 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R Z7506 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4748 u76 76) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1788 u36 36),(R Z5751 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2739 113),(R Z6802 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3619,Z7622,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,Z7814,(R u65 Z115 65)⟩,⟨(R u22 Z1080 22),(R (R Z4931 u20 20) u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2107,(R Z6114 u88 88),Z2107,Z2107⟩,⟨Z3071,Z7102,Z3071,Z3071⟩⟩,⟨⟨Z353,Z4170,Z353,Z353⟩,⟨(R u26 Z1307 26),(R Z5141 u106 106),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6384 u88 88),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3209,Z7366,Z3209,Z3209⟩⟩,⟨⟨Z581,Z4524,Z581,Z581⟩,⟨(R u22 Z1509 22),(R Z5451 u120 120),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2537 113),Z6588,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3399,(R (R Z7524 u88 88) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z751 79),(R Z4776 u20 20),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1860 100),(R (R Z5844 u106 106) u120 120),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 Z2846 127),(R Z6887 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3665,Z7648,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z173,Z4007,Z173,Z173⟩,⟨(R u22 Z1100 22),(R (R Z4995 u76 76) u106 106),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2142,Z6160,Z2142,Z2142⟩,⟨Z3101,(R Z7127 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4236 u20 20),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1388,(R Z5190 u120 120),Z1388,Z1388⟩,⟨Z2343,Z6438,Z2343,Z2343⟩,⟨(R u63 Z3238 63),(R Z7434 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4644,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5600,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2621 113),(R Z6640 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3464,(R (R Z7546 u88 88) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4831 u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u102 Z1900 102),Z5956,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2883,(R (R Z6952 u88 88) u104 104),Z2883,Z2883⟩,⟨Z3729,(R Z7693 u94 94),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4056 u20 20) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1186 22),(R (R Z5041 u76 76) u106 106),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2158,Z6288,Z2158,Z2158⟩,⟨Z3120,(R Z7156 u104 104),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z450 65),Z4364,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1425,(R (R Z5251 u20 20) u106 106),Z1425,Z1425⟩,⟨(R u102 Z2382 102),Z6490,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3263 127),Z7485,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z697,Z4704,Z697,Z697⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5662,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2682,Z6700,Z2682,Z2682⟩,⟨Z3566,(R Z7563 u88 88),Z3566,Z3566⟩⟩,⟨⟨Z952,Z4878,Z952,Z952⟩,⟨(R (R u102 Z1971 102) u104 104),Z6012,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2958 113),(R Z6989 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3793,(R Z7723 u94 94),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3863,Z7761,(R u65 Z62 65)⟩,⟨(R u22 Z1026 22),(R Z4913 u76 76),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R Z2028 u104 104),(R Z6076 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3036 63),(R Z7085 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4130,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 (R u18 Z1290 18) 26),Z5091,(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨(R u48 Z2243 48),(R (R Z6358 u88 88) u94 94),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3183,(R Z7315 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z524 15),Z4484,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1494 u94 94),(R (R Z5300 u20 20) u120 120),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2525 113),(R Z6544 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,(R Z7510 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z736 15),Z4753,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u100 Z1798 100),(R Z5821 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2750,Z6816,Z2750,Z2750⟩,⟨Z3635,Z7631,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3976 u76 76),(R Z7826 u104 104),(R u65 Z126 65)⟩,⟨(R u22 Z1084 22),(R (R Z4936 u20 20) u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2125,Z6122,Z2125,Z2125⟩,⟨Z3085,Z7108,Z3085,Z3085⟩⟩,⟨⟨Z364,Z4184,Z364,Z364⟩,⟨Z1355,Z5147,Z1355,Z1355⟩,⟨Z2302,(R Z6398 u88 88),Z2302,Z2302⟩,⟨Z3220,(R Z7399 u88 88),Z3220,Z3220⟩⟩,⟨⟨Z588,Z4536,Z588,Z588⟩,⟨(R u26 Z1513 26),Z5462,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2568 113),Z6598,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3434,(R Z7529 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z755 79),(R Z4783 u20 20),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5851 u106 106) u120 120),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u127 Z2852 127),Z6897,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3686,Z7673,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4024 u106 106),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1153,(R Z5006 u76 76),Z1153,Z1153⟩,⟨Z2146,Z6242,Z2146,Z2146⟩,⟨Z3108,Z7133,Z3108,Z3108⟩⟩,⟨⟨Z406,(R Z4252 u20 20),Z406,Z406⟩,⟨Z1393,(R (R Z5215 u20 20) u106 106),Z1393,Z1393⟩,⟨Z2348,(R Z6450 u94 94),Z2348,Z2348⟩,⟨(R u127 Z3250 127),(R Z7439 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4654 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1606,Z5626,Z1606,Z1606⟩,⟨(R u113 Z2632 113),Z6656,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3505,(R (R Z7550 u88 88) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4838,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u102 Z1907 102),(R Z5974 u88 88),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2920 49),(R Z6957 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3745,(R Z7700 u94 94),Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z244,(R Z4074 u76 76),Z244,Z244⟩,⟨(R u22 Z1196 22),(R (R Z5048 u76 76) u120 120),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2203,(R Z6296 u88 88),Z2203,Z2203⟩,⟨Z3124,Z7161,Z3124,Z3124⟩⟩,⟨⟨Z463,Z4424,Z463,Z463⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5261 u20 20) u106 106),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6498 u94 94),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7491 u88 88),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z708,(R Z4726 u120 120),Z708,Z708⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5729 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2693 100),Z6708,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3579,(R Z7567 u94 94),Z3579,Z3579⟩⟩,⟨⟨Z965,(R Z4883 u106 106),Z965,Z965⟩,⟨(R u102 Z1975 102),Z6024,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u26 Z2978 26),(R Z7017 u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3800,(R Z7728 u94 94),Z3800,Z3800⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35733 ok35733)
