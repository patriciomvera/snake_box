import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s31603 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 90165322580004) (lf 57349)) (node (lf 101716168319113) (lf 1008898681950502936) (lf 101716168319113) (lf 101716168319113)) (node (lf 981897982089117834) (lf 122607492284428) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943819) (lf 1098989367538212938) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033517067) (lf 10940022812) (lf 6936804527508742930474) (lf 5033517067)) (node (lf 102816619585683) (lf 7084387479601361141788) (lf 102816619585683) (lf 102816619585683)) (node (lf 7852433491) (lf 1004400584444756004) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867093) (lf 1062924286098276360) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84626873552489231146975240) (lf 1008926174237950042) (lf 9002839868166017318962) (lf 84626873552489231146975240)) (node (lf 66524279119913) (lf 1135012667535654964) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733439131) (lf 1062954526829281322) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 828760191729549324) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4362346525) (lf 16643981364) (lf 4362346525) (lf 4362346525)) (node (lf 1564735) (lf 9298276025712291807322) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 105015709335608) (lf 843843) (lf 843843)) (node (lf 3326229) (lf 801722100888240148) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597579) (lf 3539291) (lf 7231970443788607258660) (lf 1597579)) (node (lf 8633913991695749628042) (lf 1116992771199516696) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436383245) (lf 120952655151116) (lf 5436383245) (lf 5436383245)) (node (lf 1135039063399416036) (lf 1098993765584724050) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1204243) (lf 14631067738) (lf 882803388063301680) (lf 1204243)) (node (lf 64324987412501) (lf 9298167905236374257692) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045589) (lf 990882084351082532) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982863572) (lf 909808493555515404) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 15944730714125) (lf 15033171992) (lf 9002893914660080746552) (lf 15944730714125)) (node (lf 136352328261800) (lf 8855301946572114755638) (lf 136352328261800) (lf 136352328261800)) (node (lf 6510321749) (lf 122609103093808) (lf 6510321749) (lf 6510321749)) (node (lf 1139544861982818492) (lf 945859281344233484) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1466531) (lf 117660629778496) (lf 1466531) (lf 1466531)) (node (lf 869299194305118368) (lf 860278797419986952) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990819) (lf 1062952873400721468) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 6936804515414115024916) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3309929) (lf 1062939679261524004) (lf 11074084997)) (node (lf 7315267597) (lf 1080977167783411736) (lf 7315267597) (lf 7315267597)) (node (lf 131405532684431) (lf 1004396185324437524) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040714415) (lf 666607512983797768) (lf 16040714415) (lf 16040714415))) (node (node (lf 29139004497941) (lf 117653515821080) (lf 103361072824368) (lf 29139004497941)) (node (lf 31339772796967) (lf 7896161319033439420456) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 1004403883113906214) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9150697582724241866934) (lf 90166933094412) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121508719730837) (lf 138548935098396) (lf 1098981670956695612) (lf 121508719730837)) (node (lf 9224227824150619963546) (lf 9150593972437638709312) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218709) (lf 134153237332016) (lf 139103322218709) (lf 139103322218709)) (node (lf 1958111) (lf 115454224498700) (lf 1958111) (lf 1958111))) (node (node (lf 127005338443943) (lf 131955623329876) (lf 127005338443943) (lf 127005338443943)) (node (lf 15369674949) (lf 909832137216704520) (lf 15369674949) (lf 15369674949)) (node (lf 16443547845) (lf 1062957277017636932) (lf 16443547845) (lf 16443547845)) (node (lf 3506487) (lf 1062930883168305172) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 846767994779959334) (lf 13355835527)) (node (lf 1071961176664260750) (lf 1117024657037197336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020455122562727954) (lf 1004418175557320724) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 6789140484234552836104) (lf 7852679251) (lf 7852679251))) (node (node (lf 116558702747780) (lf 138549404860468) (lf 1062960569982206000) (lf 116558702747780)) (node (lf 9076653869361651826838) (lf 9298140893534214635566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967255) (lf 122606687420454) (lf 8120967255) (lf 8120967255)) (node (lf 8389615675) (lf 93463857414156) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319063) (lf 113261375242286) (lf 1062957271447568452) (lf 1319063)) (node (lf 4362575901) (lf 9150548947436481200212) (lf 4362575901) (lf 4362575901)) (node (lf 1827035) (lf 105015306682418) (lf 1827035) (lf 1827035)) (node (lf 3195139) (lf 738671709728833556) (lf 3195139) (lf 3195139))) (node (node (lf 31338833174537) (lf 138554572243056) (lf 31338833174537) (lf 31338833174537)) (node (lf 1622212) (lf 105013292728332) (lf 1622212) (lf 1622212)) (node (lf 1108016365720617126) (lf 108858631249990) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522881) (lf 747687705076613156) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286739) (lf 3293523) (lf 1098968476816900132) (lf 286739)) (node (lf 101166412513416) (lf 963865983540641816) (lf 101166412513416) (lf 101166412513416)) (node (lf 5436432453) (lf 107764957872140) (lf 5436432453) (lf 5436432453)) (node (lf 15772246187) (lf 122610311200848) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624369291) (lf 11678277678) (lf 7231970447087142141994) (lf 13624369291)) (node (lf 1089971177395601554) (lf 7896071240443822080028) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51132995624981) (lf 1004406082002976804) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389332) (lf 882780300735184904) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 6107389979) (lf 1135043456478969976) (lf 1098976173398556722) (lf 6107389979)) (node (lf 66524816023577) (lf 1080977167783411764) (lf 66524816023577) (lf 66524816023577)) (node (lf 8191345281055680184474) (lf 105015306240048) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245789) (lf 846777889042399244) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6510092321) (lf 123157516910646) (lf 6510092321) (lf 6510092321)) (node (lf 516143) (lf 9298276037806919712880) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 1099000916973879352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 891794094777827348) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3440993) (lf 846766896878944292) (lf 1089541)) (node (lf 7315267627) (lf 1135009369000722456) (lf 7315267627) (lf 7315267627)) (node (lf 7315628101) (lf 14966128652) (lf 7315628101) (lf 7315628101)) (node (lf 138554371817700) (lf 1062970465587028060) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5570207763) (lf 16107462768) (lf 846777889042399280) (lf 5570207763)) (node (lf 31339638464533) (lf 819747494782468136) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330785941) (lf 1062954526426628132) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023543) (lf 1098959680723648524) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569877) (lf 92369446043676) (lf 1098979471933440056) (lf 51131384569877)) (node (lf 94905178124558541550665770) (lf 9150666024534118629430) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321693) (lf 14965932080) (lf 6510321693) (lf 6510321693)) (node (lf 1056863) (lf 1098981670956531724) (lf 1056863) (lf 1056863))) (node (node (lf 125905424130181) (lf 136352327729216) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115624272032) (lf 105012487651336) (lf 106115624272032) (lf 106115624272032)) (node (lf 7852597349) (lf 1099000917242314812) (lf 7852597349) (lf 7852597349)) (node (lf 3359023) (lf 8707691946493453205524) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 801731996492890150) (lf 13221798021)) (node (lf 7315365901) (lf 1080980466318344216) (lf 7315365901) (lf 7315365901)) (node (lf 1071978770998018190) (lf 860288693830090772) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856716849) (lf 74770012012552) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801187861) (lf 89620667072540) (lf 107757508788272) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 9150548923247225389096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986667591) (lf 1004410480183771174) (lf 7986667591) (lf 7986667591)) (node (lf 66528306077753) (lf 91262686642188) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 990895282853224602) (lf 105564391079976) (lf 9003074060844199149628) (lf 990895282853224602)) (node (lf 4362575931) (lf 7896161339924160348238) (lf 4362575931) (lf 4362575931)) (node (lf 1135030266232520916) (lf 860290894866645042) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658067577) (lf 1062964968028782604) (lf 8658067577) (lf 8658067577))) (node (node (lf 8486322024707362447522) (lf 123159664394326) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630279) (lf 1004418174752014344) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1098986069003329604) (lf 1892455) (lf 1892455)) (node (lf 3309881) (lf 9002956945263654748180) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1122313) (lf 3416479) (lf 1062940778772955174) (lf 1122313)) (node (lf 4362477615) (lf 7822176177757792567324) (lf 4362477615) (lf 4362477615)) (node (lf 133605361361107) (lf 81370840555540) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 747672308155727880) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838921751) (lf 927847087293972544) (lf 129749620490288) (lf 5838921751)) (node (lf 31339772813337) (lf 864791188308672564) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510256153) (lf 1099000915765919782) (lf 6510256153) (lf 6510256153)) (node (lf 16980599003) (lf 97859890708492) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269911) (lf 123156980039726) (lf 8707854105766852788298) (lf 1269911)) (node (lf 8389107765) (lf 9150593983432754987092) (lf 8389107765) (lf 8389107765)) (node (lf 6510321745) (lf 1099000916571226162) (lf 6510321745) (lf 6510321745)) (node (lf 3318163) (lf 6936723450620822208532) (lf 3318163) (lf 3318163))) (node (node (lf 26940786647049) (lf 819740897712504856) (lf 26940786647049) (lf 26940786647049)) (node (lf 1622152) (lf 90166329114636) (lf 1622152) (lf 1622152)) (node (lf 108807751488355205487820840) (lf 1098987168514957382) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260741) (lf 6789167521225479897124) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3227993) (lf 801730898994544676) (lf 1204357)) (node (lf 32438747488267) (lf 116553870114840) (lf 32438747488267) (lf 32438747488267)) (node (lf 6241738821) (lf 108858027065356) (lf 6241738821) (lf 6241738821)) (node (lf 893035) (lf 990907379560972370) (lf 893035) (lf 893035))) (node (node (lf 237581) (lf 12215148598) (lf 9002857878166480322602) (lf 237581)) (node (lf 31339638579237) (lf 7896134290838605381660) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241820741) (lf 891817740586237988) (lf 6241820741) (lf 6241820741)) (node (lf 136905641320661) (lf 9003074032256896827400) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14698127515) (lf 426008) (lf 846777891995222072) (lf 14698127515)) (node (lf 136902151184567) (lf 1080980466318344244) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810525) (lf 105015977410608) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 990893079265738764) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 123158188531868) (lf 105565599039546) (lf 123158188531868) (lf 123158188531868)) (node (lf 1564847) (lf 105015977697340) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 891817742196850748) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 81370840170516) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 882795693897973796) (lf 4630585349)) (node (lf 4093992973) (lf 981890277923356696) (lf 4093992973) (lf 4093992973)) (node (lf 1695823) (lf 134153237331980) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 1099000919389798492) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 16644595832) (lf 990893079265738800) (lf 12013707411)) (node (lf 64325524299813) (lf 1080956277062271016) (lf 64325524299813) (lf 64325524299813)) (node (lf 134705007206597) (lf 1099000915631702052) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130791) (lf 801730896981164044) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663780156267462668) (lf 105563585773596) (lf 9003074058645175894072) (lf 85837127663780156267462668)) (node (lf 103916399648923) (lf 7896134310629814681664) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718556701) (lf 120959097602096) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138689183988937637950) (lf 107759119400972) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 125355399856260) (lf 119860592590926) (lf 125355399856260) (lf 125355399856260)) (node (lf 680003) (lf 860288693024784392) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 909834883244310596) (lf 7315693637) (lf 7315693637)) (node (lf 3162419) (lf 8707709960891962720276) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764803079) (lf 3195253) (lf 91264834207782) (lf 4764803079)) (node (lf 25841409253391) (lf 1080981565829988376) (lf 25841409253391) (lf 25841409253391)) (node (lf 7584096337) (lf 1004410478975811604) (lf 7584096337) (lf 7584096337)) (node (lf 62129454063665) (lf 1062924286097981448) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83418980840616371656237060) (lf 927831143905607708) (lf 1062957271447273520) (lf 83418980840616371656237060)) (node (lf 135802102669491) (lf 9150666016837537234984) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553951430) (lf 1004413778718703654) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775554745) (lf 91266444738572) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 270359) (lf 123156577386536) (lf 990899676335702084) (lf 270359)) (node (lf 33539064504349) (lf 8265105228598277226574) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135028616763703452) (lf 891817741525762098) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658034801) (lf 1099008059235991564) (lf 8658034801) (lf 8658034801))) (node (node (lf 1384489) (lf 123159932829786) (lf 1384489) (lf 1384489)) (node (lf 14430101703) (lf 105012488110088) (lf 14430101703) (lf 14430101703)) (node (lf 7047274535) (lf 122608834707526) (lf 7047274535) (lf 7047274535)) (node (lf 3506491) (lf 9003074038853966594068) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188972293469052934) (lf 3359103) (lf 828755793683021866) (lf 1188972293469052934)) (node (lf 4362477609) (lf 8264925057125391384604) (lf 4362477609) (lf 4362477609)) (node (lf 8929206034056162730178) (lf 1098959680724262932) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880275) (lf 8707610875103090622472) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642887) (lf 1008919577168183374) (lf 1098993765584617520) (lf 14429642887)) (node (lf 66524816023607) (lf 1116992771199516724) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549291054145634328) (lf 860288695306485802) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16846250203) (lf 108856349163532) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237135) (lf 12214255668) (lf 129749620686928) (lf 1237135)) (node (lf 139101174472891) (lf 9150566962934502342742) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709958095008) (lf 891817741928415288) (lf 123709958095008) (lf 123709958095008)) (node (lf 3211529) (lf 6567806583544469602324) (lf 3211529) (lf 3211529))) (node (node (lf 57727112224777) (lf 1080949679992307736) (lf 57727112224777) (lf 57727112224777)) (node (lf 7181295691) (lf 105014769303564) (lf 7181295691) (lf 7181295691)) (node (lf 13282196226605860028456) (lf 945866985240674378) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3211591) (lf 8707628904894762926116) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 828752496758816804) (lf 1204359)) (node (lf 837765199679471754) (lf 136347495333912) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241738765) (lf 122609103093772) (lf 6241738765) (lf 6241738765)) (node (lf 8389501029) (lf 115455701016658) (lf 8389501029) (lf 8389501029))) (node (node (lf 11745222791) (lf 13825761358) (lf 1098971775352045610) (lf 11745222791)) (node (lf 33538661834773) (lf 8043744272225569259548) (lf 33538661834773) (lf 33538661834773)) (node (lf 5704818709) (lf 945860936114782244) (lf 5704818709) (lf 5704818709)) (node (lf 136905641205973) (lf 81367081844748) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14698111115) (lf 13825064984) (lf 882806687403638840) (lf 14698111115)) (node (lf 1116998273120780456) (lf 1080983764853276724) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6241869909) (lf 122608700391472) (lf 6241869909) (lf 6241869909)) (node (lf 1139548161054703836) (lf 882808885621522444) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 417827) (lf 136351925076026) (lf 417827) (lf 417827)) (node (lf 96718788228421268288241696) (lf 860268901815189512) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892547) (lf 1004418178241675324) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 7231925398996240449556) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 90166933454884) (lf 2483200005)) (node (lf 3288637453) (lf 1135012667535654936) (lf 3288637453) (lf 3288637453)) (node (lf 100949364644900102929432590) (lf 1004392886789505044) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943823) (lf 134148204068959) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161436819) (lf 100060054863896) (lf 882808885621522480) (lf 14161436819)) (node (lf 93091568025198314593337380) (lf 8855301938875533361192) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364932) (lf 122606686961702) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880247) (lf 891802890870751244) (lf 16577880247) (lf 16577880247))) (node (node (lf 121508719730843) (lf 119857237147676) (lf 9002893916859104002108) (lf 121508719730843)) (node (lf 102816351084699) (lf 9150539929242110165056) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890977949) (lf 6980100144) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056383) (lf 111056043720716) (lf 2056383) (lf 2056383))) (node (node (lf 88859811084653856798556166) (lf 138552290541646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 882810539452432392) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 990899676537126980) (lf 6778560549) (lf 6778560549)) (node (lf 3424565) (lf 8707745989688981749780) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 6936804525309719674918) (lf 10134560903)) (node (lf 131403384971431) (lf 1135026961187029016) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033618214931) (lf 105013293219860) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175186156) (lf 8707529810309797806088) (lf 16175186156) (lf 16175186156))) (node (node (lf 954848892909928580) (lf 1008898686447255592) (lf 1098987168514752560) (lf 954848892909928580)) (node (lf 135801968320663) (lf 8855301942174068244526) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 990896932522786854) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712122552) (lf 801734195516096524) (lf 16712122552) (lf 16712122552))) (node (node (lf 778267) (lf 11677368366) (lf 8707809066472044118084) (lf 778267)) (node (lf 68723570860061) (lf 9150566958536455831630) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 945860937054306354) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 6789140490831622602772) (lf 8657969217) (lf 8657969217))) (node (node (lf 57727112241189) (lf 131956428636256) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430036103) (lf 1062972116733624328) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 990900782491205702) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 6789149506826970382372) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92368171745412) (lf 3539327) (lf 93465468076074) (lf 92368171745412)) (node (lf 1466419) (lf 963856087936040988) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 860280998322323492) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 846751500763267080) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759285257) (lf 1117009263874179107) (lf 134148204068912) (lf 31337759285257)) (node (lf 35737953542185) (lf 954868679756480564) (lf 35737953542185) (lf 35737953542185)) (node (lf 51133398278219) (lf 1004410480452206634) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558109) (lf 120952453464076) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1826959) (lf 14362001460) (lf 1099008059235991656) (lf 1826959)) (node (lf 138551351550138) (lf 9150666042126304673878) (lf 138551351550138) (lf 138551351550138)) (node (lf 942181) (lf 122607895183416) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 765693305882492948) (lf 3178773) (lf 3178773))) (node (node (lf 57728185999369) (lf 837761893560287256) (lf 57728185999369) (lf 57728185999369)) (node (lf 129207314800843) (lf 6375735308) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040960235) (lf 111057654505546) (lf 16040960235) (lf 16040960235)) (node (lf 3359055) (lf 846766893926055972) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 155653) (lf 3162451) (lf 990882084149395492) (lf 155653)) (node (lf 101166412513444) (lf 1080956277062172696) (lf 101166412513444) (lf 101166412513444)) (node (lf 1053955576127045770) (lf 122607894986764) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943787) (lf 1099000918181838922) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 13087506460) (lf 828755795293700138) (lf 11476787339)) (node (lf 133603213631667) (lf 7822257242551085383708) (lf 133603213631667) (lf 133603213631667)) (node (lf 5704933397) (lf 860288694903832612) (lf 5704933397) (lf 5704933397)) (node (lf 68727597867061) (lf 828737103596027912) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269787) (lf 1008926176385433690) (lf 8707709977384637136946) (lf 1269787)) (node (lf 66524279119897) (lf 954876376337989684) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003407855819) (lf 1062972119015325738) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672121417788) (lf 846774590507466764) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6509830173) (lf 16912449588) (lf 6509830173) (lf 6509830173)) (node (lf 532543) (lf 9150666047623862812768) (lf 532543) (lf 532543)) (node (lf 843811) (lf 101162049855544) (lf 843811) (lf 843811)) (node (lf 3490073) (lf 828743699055116308) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3318163) (lf 7305757420083579682852) (lf 1335443)) (node (lf 3288686629) (lf 864793387331960856) (lf 3288686629) (lf 3288686629)) (node (lf 7315628113) (lf 122610311200780) (lf 7315628113) (lf 7315628113)) (node (lf 1135039063399416036) (lf 1099000918718709842) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1543675923) (lf 15033720928) (lf 97861903990832) (lf 1543675923)) (node (lf 33538930286629) (lf 9298239962830412316700) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327135043605) (lf 1004423674189283364) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117027414004498644) (lf 990873288056143884) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 18143888187405) (lf 16107044888) (lf 8707773031077955321912) (lf 18143888187405)) (node (lf 1531963) (lf 9150449851752004452406) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 5369225264) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056891) (lf 990895278289027084) (lf 1056891) (lf 1056891))) (node (node (lf 1351717) (lf 119859653066816) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 1004393985495842824) (lf 106115624304824) (lf 106115624304824)) (node (lf 8929278100447367282850) (lf 1062952873400983612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 7231952420594004721684) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3342697) (lf 1098968476817358884) (lf 13221568645)) (node (lf 4093943821) (lf 1117005965339246616) (lf 4093943821) (lf 4093943821)) (node (lf 1071978770998051014) (lf 105013292957716) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8855513644349823500462) (lf 738665108095467528) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46731190542357) (lf 136352529055768) (lf 1062952873400696880) (lf 46731190542357)) (node (lf 30239992635415) (lf 8265096200508301541416) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653250196) (lf 860290894061338662) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2039929) (lf 1062939679260966924) (lf 2039929) (lf 2039929))) (node (node (lf 846764701413228692) (lf 95668786282536) (lf 9003002003250161090620) (lf 846764701413228692)) (node (lf 9224227823600260169882) (lf 9150666030031676768320) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890928797) (lf 134155384815664) (lf 123709890928797) (lf 123709890928797)) (node (lf 1958079) (lf 120952453726220) (lf 1958079) (lf 1958079))) (node (node (lf 100616656707719) (lf 136353669906516) (lf 100616656707719) (lf 100616656707719)) (node (lf 14295801989) (lf 1004413776705437704) (lf 14295801989) (lf 14295801989)) (node (lf 16443547813) (lf 1062957271447494724) (lf 16443547813) (lf 16443547813)) (node (lf 3522871) (lf 1098959680724140052) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 8707709970787567370278) (lf 11208417415)) (node (lf 1071961176664227982) (lf 1135043453861691416) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410953392339) (lf 990873288258060308) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 738665111048454152) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237015) (lf 1135007172595253302) (lf 115454224498736) (lf 1237015)) (node (lf 9076653868811560468630) (lf 9150593962542034059310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510272537) (lf 1062954526560845862) (lf 6510272537) (lf 6510272537)) (node (lf 8255135803) (lf 93465468026892) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319055) (lf 116559910174766) (lf 9003074065242245660740) (lf 1319055)) (node (lf 8389140541) (lf 8265123246295321624660) (lf 8389140541) (lf 8389140541)) (node (lf 1827031) (lf 1062954527366152242) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 8707601874500905631764) (lf 3219847) (lf 3219847))) (node (node (lf 57728185999399) (lf 138555109113976) (lf 57728185999399) (lf 57728185999399)) (node (lf 13289160840) (lf 81370235961356) (lf 13289160840) (lf 13289160840)) (node (lf 66527500754985) (lf 1062958370959122502) (lf 66527500754985) (lf 66527500754985)) (node (lf 3547567) (lf 8707610890496253411364) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342675) (lf 6789203550022498926628) (lf 77978150488493595035746308)) (node (lf 101166412497032) (lf 1008901980485435416) (lf 101166412497032) (lf 101166412497032)) (node (lf 6241787979) (lf 107758515421196) (lf 6241787979) (lf 6241787979)) (node (lf 1941613) (lf 12818645072) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 13087653934) (lf 846770193803214890) (lf 13624500363)) (node (lf 1089973376418857106) (lf 8265006121918684200988) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135158341) (lf 882810541331480612) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434528969722038816768052) (lf 74773770665992) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10537361555) (lf 10469212184) (lf 1098976173398753330) (lf 10537361555)) (node (lf 66524279021593) (lf 963886874261880884) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029675162) (lf 122607492284464) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245757) (lf 882806686598234124) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12953329821) (lf 131953610063926) (lf 12953329821) (lf 12953329821)) (node (lf 1581247) (lf 122604673818632) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 882810542942093372) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 81369229557780) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3473761) (lf 8707709969688055742500) (lf 872488965)) (node (lf 4093992997) (lf 927847081589604376) (lf 4093992997) (lf 4093992997)) (node (lf 6241689613) (lf 129755190755340) (lf 6241689613) (lf 6241689613)) (node (lf 138554573168868) (lf 1062972122370768988) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5570453523) (lf 16107044931) (lf 882806686598234160) (lf 5570453523)) (node (lf 64325255864357) (lf 864783491727261736) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 1062939679261450276) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147447) (lf 747687700647411724) (lf 8121147447) (lf 8121147447))) (node (node (lf 85835946946058649289785356) (lf 95667980976156) (lf 9002956965054864048184) (lf 85835946946058649289785356)) (node (lf 94905178124558541550665754) (lf 7822284280641524072506) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 115461539381296) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 909834881834975244) (lf 1007735) (lf 1007735))) (node (node (lf 92370051022980) (lf 138551351017536) (lf 92370051022980) (lf 92370051022980)) (node (lf 565315) (lf 122604673695752) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 891820491177246788) (lf 7047258181) (lf 7047258181)) (node (lf 3408175) (lf 9002839851673342902292) (lf 3408175) (lf 3408175)))) (node (node (node (lf 882795696851320965) (lf 3506545) (lf 828753594659766310) (lf 882795696851320965)) (node (lf 11068532865974057385996) (lf 1117009263874179096) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 6510223439) (lf 828743701672427540) (lf 6510223439) (lf 6510223439)) (node (lf 62129722695761) (lf 828737101985054728) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 83418980732527781374738436) (lf 819744752848519196) (lf 945863679390810160) (lf 83418980732527781374738436)) (node (lf 93696104730989123407757334) (lf 9150566937645734903848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839052823) (lf 891817740720455718) (lf 5839052823) (lf 5839052823)) (node (lf 8121131065) (lf 828753594659684364) (lf 8121131065) (lf 8121131065))) (node (node (lf 990895282651873428) (lf 113260972589096) (lf 909834882237677636) (lf 990895282651873428)) (node (lf 35738222026781) (lf 8043735292514105196622) (lf 35738222026781) (lf 35738222026781)) (node (lf 1008927827197329564) (lf 1004406082942500914) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658067569) (lf 1062970465587003404) (lf 8658067569) (lf 8658067569))) (node (node (lf 8486285992611741450374) (lf 131955757547606) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504854511682) (lf 990896930509520904) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449944167) (lf 1099000917779185732) (lf 7449944167) (lf 7449944167)) (node (lf 3359035) (lf 9003001981259928535060) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188963496369373188) (lf 3441021) (lf 1098969576328790054) (lf 1188963496369373188)) (node (lf 7583703087) (lf 8264898035527627112476) (lf 7583703087) (lf 7583703087)) (node (lf 120410819158163) (lf 1062930883168428052) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846332147) (lf 6567788562548890320904) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159251) (lf 1135012670153392192) (lf 134148203872304) (lf 12282159251)) (node (lf 66524279136309) (lf 954863182198259764) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120868889) (lf 105014769352746) (lf 8120868889) (lf 8120868889)) (node (lf 16980598971) (lf 101158828245004) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269903) (lf 131953073193006) (lf 1062964968028782672) (lf 1269903)) (node (lf 68723570810909) (lf 9298167936022699835476) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321697) (lf 860290895269298232) (lf 6510321697) (lf 6510321697)) (node (lf 3326211) (lf 8707610881700160389140) (lf 3326211) (lf 3326211))) (node (node (lf 57727649128485) (lf 864776894657298456) (lf 57727649128485) (lf 57727649128485)) (node (lf 1605768) (lf 122606552645644) (lf 1605768) (lf 1605768)) (node (lf 13282160193960349040680) (lf 1099000917913403462) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293509) (lf 6936741473815424745508) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 801730900605157412) (lf 1335429)) (node (lf 102816082649227) (lf 117653515960344) (lf 102816082649227) (lf 102816082649227)) (node (lf 7315480645) (lf 122608834625548) (lf 7315480645) (lf 7315480645)) (node (lf 8389533805) (lf 990907373118521426) (lf 8389533805) (lf 8389533805))) (node (node (lf 5301985295) (lf 12483584058) (lf 8707746001783609655338) (lf 5301985295)) (node (lf 31339638579221) (lf 8265096193911231774748) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852499029) (lf 1004411579561197604) (lf 7852499029) (lf 7852499029)) (node (lf 139104664576213) (lf 738671705165299724) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12550627475) (lf 12214255640) (lf 8707709980683172020280) (lf 12550627475)) (node (lf 136901614297257) (lf 981902372551442484) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321755) (lf 122608163455024) (lf 6510321755) (lf 6510321755)) (node (lf 139104664527037) (lf 101162049536012) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 303139) (lf 116560715481146) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 105012487356424) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1004411581171810364) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 1062930883168043028) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 8707745998485074772004) (lf 1409392645)) (node (lf 7315365931) (lf 1008911876090232856) (lf 7315365931) (lf 7315365931)) (node (lf 44535523139655) (lf 134148203995148) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194343) (lf 129749620686943) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 16912769148) (lf 101162049536048) (lf 14161191059)) (node (lf 64325524299797) (lf 7084369471799921393704) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510330671253) (lf 860280998456541222) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130775) (lf 828752495148040204) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736230924) (lf 113260167282716) (lf 8117450201319434911804) (lf 85837127663781805736230924)) (node (lf 138001394393267) (lf 7896161332227578953792) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369885) (lf 120952655151152) (lf 8389369885) (lf 8389369885)) (node (lf 2056439) (lf 1062957271447273484) (lf 2056439) (lf 2056439))) (node (node (lf 1368103) (lf 123159127523406) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 1004403881100640264) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 1004413780731969604) (lf 7315693605) (lf 7315693605)) (node (lf 3309875) (lf 9002857866071852417044) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617368583) (lf 3277173) (lf 91266444820518) (lf 2617368583)) (node (lf 91277957943850287122169870) (lf 1117010363385823256) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513271053890756686) (lf 1004411578487455764) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 111225898279995991998988336) (lf 1098953083653816328) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117108525670547) (lf 1134996726765027356) (lf 1098986069003108400) (lf 117108525670547)) (node (lf 101717107859607) (lf 9298239969427482083368) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 122606687223846) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712122612) (lf 1062940778772611084) (lf 16712122612) (lf 16712122612))) (node (node (lf 270351) (lf 131952670539816) (lf 107759119499332) (lf 270351)) (node (lf 68723570860085) (lf 9150548944137946316878) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232471708) (lf 1004411580500721714) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658034785) (lf 6272631656766815633428) (lf 8658034785) (lf 8658034785))) (node (node (lf 26940786663461) (lf 131956025983066) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503843527) (lf 74773770788872) (lf 15503843527) (lf 15503843527)) (node (lf 7986798663) (lf 945864786217418822) (lf 7986798663) (lf 7986798663)) (node (lf 3522875) (lf 6272640672762163413028) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1188972293469052932) (lf 3383707) (lf 846770192460939306) (lf 1188972293469052932)) (node (lf 7583703081) (lf 819740897712701468) (lf 7583703081) (lf 7583703081)) (node (lf 8043744303020015894674) (lf 1099000914557960212) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880243) (lf 6789167505832317108232) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429905047) (lf 1008919579315667022) (lf 1062970465587003440) (lf 14429905047)) (node (lf 31339772715033) (lf 864793387331960884) (lf 31339772715033) (lf 31339772715033)) (node (lf 1549304248285167640) (lf 1004403883382341674) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16846119099) (lf 111055640854540) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564823) (lf 12885426228) (lf 134148204068944) (lf 1564823)) (node (lf 139100906021021) (lf 8855446079352376918102) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709958095008) (lf 1004411580903374904) (lf 123709958095008) (lf 123709958095008)) (node (lf 3260681) (lf 6789167512429386874900) (lf 3260681) (lf 3260681))) (node (node (lf 31339370061833) (lf 1116978477548142616) (lf 31339370061833) (lf 31339370061833)) (node (lf 7181393995) (lf 93464864047116) (lf 7181393995) (lf 7181393995)) (node (lf 7315742795) (lf 1004418179181199434) (lf 7315742795) (lf 7315742795)) (node (lf 3260743) (lf 9002776810074652622884) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 828752498369429540) (lf 1335431)) (node (lf 1053944579064422562) (lf 864791188308672536) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7315480589) (lf 14965932044) (lf 7315480589) (lf 7315480589)) (node (lf 1024109) (lf 1062964968028889170) (lf 1024109) (lf 1024109))) (node (node (lf 13892706439) (lf 14228414548) (lf 1062942977796407338) (lf 13892706439)) (node (lf 64325524299827) (lf 8265105201110486532124) (lf 64325524299827) (lf 64325524299827)) (node (lf 7852433429) (lf 945846088077295652) (lf 7852433429) (lf 7852433429)) (node (lf 139104664461525) (lf 828743699054886924) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14698373275) (lf 14227767320) (lf 7748515317645549535288) (lf 14698373275)) (node (lf 136352328261814) (lf 1080987063388209204) (lf 136352328261814) (lf 136352328261814)) (node (lf 8389369947) (lf 108864469516336) (lf 8389369947) (lf 8389369947)) (node (lf 1139548161054703804) (lf 891816085010481164) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1351843) (lf 138550948364346) (lf 1351843) (lf 1351843)) (node (lf 96718788228421268288176160) (lf 1004384089891045384) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1892515) (lf 990896933999181884) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 801722102901522452) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 1062939679261327396) (lf 4630683653)) (node (lf 7315267621) (lf 963883575726948376) (lf 7315267621) (lf 7315267621)) (node (lf 131405532717255) (lf 860278798225293332) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943791) (lf 1099008064269221996) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 102259078152216) (lf 891816085010481200) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 9150449844055423057960) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990909030104334484) (lf 860285396503117862) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781975) (lf 909817289648668684) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914654638229) (lf 123155772080156) (lf 8707773033276978577468) (lf 103914654638229)) (node (lf 7010609527555859234970) (lf 9298113881832055013440) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766869) (lf 129755190755376) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023663) (lf 990902974870536204) (lf 2023663) (lf 2023663))) (node (node (lf 88859811120682653817520134) (lf 117661971955796) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 1004410478170505224) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1004423676336767044) (lf 16443613413) (lf 16443613413)) (node (lf 3359031) (lf 9002893894868871446548) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208302727) (lf 3375481) (lf 828753596270444582) (lf 11208302727)) (node (lf 131403384971407) (lf 1080987063388209176) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020456222141603906) (lf 122605479264276) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974510) (lf 6125057697579801018376) (lf 1974510) (lf 1974510))) (node (node (lf 116558702747794) (lf 1134999476013858856) (lf 111056043720752) (lf 116558702747794)) (node (lf 7010591510958326464662) (lf 9150449847353957941294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510272597) (lf 1004423674323501094) (lf 6510272597) (lf 6510272597)) (node (lf 16712106168) (lf 828755793682972684) (lf 16712106168) (lf 16712106168))) (node (node (lf 778263) (lf 100067235512366) (lf 9002956971651933814852) (lf 778263)) (node (lf 4362575925) (lf 9150593980134220103758) (lf 4362575925) (lf 4362575925)) (node (lf 778327) (lf 1004418177570586674) (lf 778327) (lf 778327)) (node (lf 8657838145) (lf 6936714443421567451156) (lf 8657838145) (lf 8657838145))) (node (node (lf 31339370061863) (lf 136354475212896) (lf 31339370061863) (lf 31339370061863)) (node (lf 127008023109831) (lf 1098983321566609416) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 990900776048754758) (lf 16577781959) (lf 16577781959)) (node (lf 3440961) (lf 6936723459416915230756) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2885787659) (lf 1335363) (lf 1062942977795948586) (lf 2885787659)) (node (lf 32439284441139) (lf 1080949679992504348) (lf 32439284441139) (lf 32439284441139)) (node (lf 1744981) (lf 105014366699556) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 882780298319101960) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677893641) (lf 1008923975214694486) (lf 1099008059235991600) (lf 1677893641)) (node (lf 35737953542169) (lf 963875879145439284) (lf 35737953542169) (lf 35737953542169)) (node (lf 104576584825608357357961242) (lf 891817740988891178) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 6979715084) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8191210140627507527822) (lf 14630469684) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1135012671898730652) (lf 9150593986731289870426) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 827459) (lf 945860937456959544) (lf 827459) (lf 827459)) (node (lf 3195157) (lf 8117333085738890510356) (lf 3195157) (lf 3195157))) (node (node (lf 101716168335525) (lf 864783491727163416) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410416439435) (lf 14965669900) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846266603) (lf 122609103339594) (lf 16846266603) (lf 16846266603)) (node (lf 3408207) (lf 882795691481890852) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 286725) (lf 3195219) (lf 90166933192740) (lf 286725)) (node (lf 92919873962120) (lf 1116985074618007576) (lf 92919873962120) (lf 92919873962120)) (node (lf 1053962173196812426) (lf 103360468844556) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250187) (lf 122609640030288) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624270987) (lf 11275624488) (lf 8707691958588081111082) (lf 13624270987)) (node (lf 837769598262853778) (lf 9297996768450533867548) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995625029) (lf 1004403882979688484) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528305913909) (lf 828737105206640648) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3959660571) (lf 1135026963804553306) (lf 9002857882564526833714) (lf 3959660571)) (node (lf 35737953443865) (lf 963883575726948404) (lf 35737953443865) (lf 35737953443865)) (node (lf 120410684874907) (lf 1098983323848310826) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792886373586534460) (lf 990889780730806284) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4362346521) (lf 105565330604086) (lf 4362346521) (lf 4362346521)) (node (lf 516155) (lf 9298240000213807661152) (lf 516155) (lf 516155)) (node (lf 942187) (lf 1062972119954849848) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 846758097833033748) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3375457) (lf 7453331372673524531236) (lf 1597587)) (node (lf 4094042155) (lf 954865381221548056) (lf 4094042155) (lf 4094042155)) (node (lf 6241787917) (lf 12818645004) (lf 6241787917) (lf 6241787917)) (node (lf 131957302051044) (lf 120959097700444) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1812111379) (lf 15033983072) (lf 1062947375842476080) (lf 1812111379)) (node (lf 33538930286613) (lf 7084333443002902364200) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510330785989) (lf 105014367158308) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135041812513980628) (lf 81370839941132) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 33537050976269) (lf 16643981336) (lf 101162049732664) (lf 33537050976269)) (node (lf 33539064487979) (lf 9150539923744552026166) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555767837) (lf 12818448432) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056887) (lf 103361072824332) (lf 1056887) (lf 1056887))) (node (node (lf 3557105701) (lf 123158187999296) (lf 3557105701) (lf 3557105701)) (node (lf 869299194305118368) (lf 860280996443275272) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876069) (lf 1062972120223285308) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 828743700665794580) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 9003074047650059616292) (lf 11074183301)) (node (lf 7315365925) (lf 963886874261880856) (lf 7315365925) (lf 7315365925)) (node (lf 999912930287337614) (lf 860285395295158292) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974385) (lf 747672307484426248) (lf 1974385) (lf 1974385))) (node (node (lf 46732801155093) (lf 138549404860440) (lf 1098981670956531760) (lf 46732801155093)) (node (lf 93694038668630720082395158) (lf 9150539916047970631720) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 1004406082137194534) (lf 1761367) (lf 1761367)) (node (lf 70926621122665) (lf 1098968476816801804) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 990879889489084564) (lf 11274715176) (lf 1062952873401057340) (lf 990879889489084564)) (node (lf 1548349) (lf 9298239982621621616704) (lf 1548349) (lf 1548349)) (node (lf 139103322218653) (lf 860288695843356722) (lf 139103322218653) (lf 139103322218653)) (node (lf 1827007) (lf 6979977228) (lf 1827007) (lf 1827007))) (node (node (lf 100617059360903) (lf 138552693194836) (lf 100617059360903) (lf 100617059360903)) (node (lf 15369543813) (lf 945860934235734024) (lf 15369543813) (lf 15369543813)) (node (lf 15369543845) (lf 1062972120760156228) (lf 15369543845) (lf 15369543845)) (node (lf 3178809) (lf 8117513229723985657876) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13356032135) (lf 3375485) (lf 882796793409601574) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 756690502795198492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605092925651) (lf 1004423673115541524) (lf 133605092925651) (lf 133605092925651)) (node (lf 8255332403) (lf 738665112659066888) (lf 8255332403) (lf 8255332403))) (node (node (lf 3691192343) (lf 864793393975787578) (lf 120952453726256) (lf 3691192343)) (node (lf 1515577) (lf 9298167915131978907694) (lf 1515577) (lf 1515577)) (node (lf 8120885273) (lf 1062972118746890278) (lf 8120885273) (lf 8120885273)) (node (lf 16980599027) (lf 1062942977795899404) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564833) (lf 117659421818926) (lf 990902974870585418) (lf 1564833)) (node (lf 68723839311901) (lf 9150566961834990714964) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827023) (lf 1062972119552196658) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 9002749779680795328532) (lf 3285391) (lf 3285391))) (node (node (lf 57727112241161) (lf 756690501989793816) (lf 57727112241161) (lf 57727112241161)) (node (lf 13289160840) (lf 122605478772748) (lf 13289160840) (lf 13289160840)) (node (lf 66528037642281) (lf 1062972120894373958) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 9002758795676143108132) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3178841) (lf 6936777502612443775012) (lf 1106053)) (node (lf 1400875) (lf 100059182432280) (lf 1400875) (lf 1400875)) (node (lf 7315529803) (lf 122608700391436) (lf 7315529803) (lf 7315529803)) (node (lf 68727060930667) (lf 14966128720) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 909820593553129611) (lf 1335348) (lf 846770195413827626) (lf 909820593553129611)) (node (lf 8929061901273685835922) (lf 8855301932278463594524) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 46734814781461) (lf 882795693293994020) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676543674628493180980) (lf 1062924286098538504) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10537361547) (lf 11274616856) (lf 9003074055346641010738) (lf 10537361547)) (node (lf 94300641405253634983526424) (lf 981901273039798324) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9224371956933029609626) (lf 105015708942384) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180253) (lf 909828284765110284) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15100813469) (lf 136351656640566) (lf 15100813469) (lf 15100813469)) (node (lf 1564859) (lf 12818571276) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 882808887433527356) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 945837291111579668) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 9002857874867945439268) (lf 1409359877)) (node (lf 2885984269) (lf 954868679756480536) (lf 2885984269) (lf 2885984269)) (node (lf 7315431437) (lf 129749620613132) (lf 7315431437) (lf 7315431437)) (node (lf 1957999) (lf 1098999268176199772) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 16107724912) (lf 909828284765110320) (lf 10134659219)) (node (lf 64325255864341) (lf 954855485616848936) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 1062972118612672548) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 765702099425329164) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736280084) (lf 10469408796) (lf 8707854095871248138296) (lf 85837127663781805736280084)) (node (lf 94905178124558541550600218) (lf 9298023806540972556346) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369941) (lf 115455096930352) (lf 8389369941) (lf 8389369941)) (node (lf 1007727) (lf 107757508788236) (lf 1007727) (lf 1007727))) (node (node (lf 125355601207458) (lf 116562057658446) (lf 125355601207458) (lf 125355601207458)) (node (lf 581699) (lf 860285394489851912) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 1004411581708681284) (lf 7047258149) (lf 7047258149)) (node (lf 3457327) (lf 7231970434992514236436) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3539313) (lf 846767993437683750) (lf 1105927)) (node (lf 1433647) (lf 981902372551442456) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 1004403881905946644) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695729) (lf 846751500762972168) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 83418980840614172431630340) (lf 837759151358033948) (lf 990899676335603760) (lf 83418980840614172431630340)) (node (lf 101717107957927) (lf 8855446054063609479208) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 1004411579695415334) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121032761) (lf 846767993437601804) (lf 8121032761) (lf 8121032761))) (node (node (lf 990895282853224596) (lf 116559507521576) (lf 8117477227315245695044) (lf 990895282853224596)) (node (lf 68723839311931) (lf 8265096221399022469198) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811344028) (lf 882810542271004722) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658067553) (lf 129749620686860) (lf 8658067553) (lf 8658067553))) (node (node (lf 8486322021408760414342) (lf 136353804124246) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736546106338197510) (lf 990866691188293640) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986815079) (lf 909835989198389318) (lf 7986815079) (lf 7986815079)) (node (lf 3391803) (lf 1062930883168501780) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188972292462395396) (lf 3506557) (lf 1062940778773151782) (lf 1188972292462395396)) (node (lf 35737416622121) (lf 9150341751067296202780) (lf 35737416622121) (lf 35737416622121)) (node (lf 133605361377491) (lf 1062972117538930708) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 7231871349203642138632) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642899) (lf 954876381639639118) (lf 990907372917112880) (lf 14429642899)) (node (lf 35737953558569) (lf 963870381587218484) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120967193) (lf 860285396771553322) (lf 8120967193) (lf 8120967193)) (node (lf 16846315739) (lf 103358119936012) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564827) (lf 136351119769646) (lf 1062970465587003472) (lf 1564827)) (node (lf 8389107741) (lf 9150666041026793046100) (lf 8389107741) (lf 8389107741)) (node (lf 106390194929471084095471648) (lf 1004406083345154104) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3350935) (lf 9002758786880050085908) (lf 3350935) (lf 3350935))) (node (node (lf 31338833158153) (lf 963856087935844376) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 105014500835340) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004648) (lf 111063492853834) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3342661) (lf 765702101975515172) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3293529) (lf 9002812838871671652388) (lf 1597573)) (node (lf 129205167055019) (lf 123151745187864) (lf 129205167055019) (lf 129205167055019)) (node (lf 5033730061) (lf 111063492804620) (lf 5033730061) (lf 5033730061)) (node (lf 8389533805) (lf 1004423677276291154) (lf 8389533805) (lf 8389533805))) (node (node (lf 11745222795) (lf 12886237248) (lf 8117477213021594533930) (lf 11745222795)) (node (lf 64325255864371) (lf 8855392004271011168284) (lf 64325255864371) (lf 64325255864371)) (node (lf 6241820693) (lf 909832139095752740) (lf 6241820693) (lf 6241820693)) (node (lf 139104933028069) (lf 747678904554258444) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14698111123) (lf 12482723864) (lf 9002857885863061717048) (lf 14698111123)) (node (lf 136902151184553) (lf 1008923970718318644) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725987057755) (lf 107764957872176) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664395965) (lf 1062950674377408524) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 319523) (lf 123157785346106) (lf 319523) (lf 319523)) (node (lf 35738222010417) (lf 74773166129160) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925351) (lf 1004413780195098684) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 1098959680723877908) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 9002893903664964468772) (lf 2483134469)) (node (lf 7315218445) (lf 1080969471201902616) (lf 7315218445) (lf 7315218445)) (node (lf 100949364644900102929465414) (lf 134155384815628) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194319) (lf 129757338239080) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 95660598911000) (lf 1062950674377408560) (lf 12013723795)) (node (lf 64324987297813) (lf 9150404808059149271080) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206549) (lf 1004396186532397094) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130743) (lf 846766893925957644) (lf 16712130743) (lf 16712130743))) (node (node (lf 103914386186389) (lf 116558702215196) (lf 882808888037507132) (lf 103914386186389)) (node (lf 103916399583387) (lf 8265096213702441074752) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890978005) (lf 122610311200816) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056431) (lf 1098986069003108364) (lf 2056431) (lf 2056431))) (node (node (lf 30239724216359) (lf 131955220676686) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 860290892048072712) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 945863680263340100) (lf 7852564549) (lf 7852564549)) (node (lf 3375413) (lf 7748515297854340235284) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4765048839) (lf 3309941) (lf 1062940778772693030) (lf 4765048839)) (node (lf 91277957943850287122137102) (lf 1008926169741606936) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728595) (lf 909808494965243924) (lf 1728595) (lf 1728595)) (node (lf 16175186156) (lf 6051198663690790535176) (lf 16175186156) (lf 16175186156))) (node (node (lf 117108525670533) (lf 837761900606865448) (lf 108857020432432) (lf 117108525670533)) (node (lf 135802102669479) (lf 819750793317351470) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 945860936248999974) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905708437688) (lf 1098969576328445964) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 778273) (lf 136350717116456) (lf 1062957271447371844) (lf 778273)) (node (lf 4094124061) (lf 9298122896727891165262) (lf 4094124061) (lf 4094124061)) (node (lf 1826911) (lf 1004413779524010034) (lf 1826911) (lf 1826911)) (node (lf 8658034753) (lf 738671705970737172) (lf 8658034753) (lf 8658034753))) (node (node (lf 31338833174565) (lf 136354072559706) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893165191) (lf 1062954524547579912) (lf 13893165191) (lf 13893165191)) (node (lf 6912794663) (lf 945864779774967878) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 747687701318516772) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11342520455) (lf 3408255) (lf 93463857463338) (lf 11342520455)) (node (lf 7583834161) (lf 837755296490618908) (lf 7583834161) (lf 7583834161)) (node (lf 8929188018558074372242) (lf 860278799299035172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315731) (lf 6936741458422261956616) (lf 16846315731) (lf 16846315731))) (node (node (lf 963870385950048390) (lf 1135020366734786638) (lf 1098999263142838320) (lf 963870385950048390)) (node (lf 66524279136297) (lf 954865381221548084) (lf 66524279136297) (lf 66524279136297)) (node (lf 1549304248956256280) (lf 1004406082405629994) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2072701) (lf 5369102348) (lf 2072701) (lf 2072701))) (node (node (lf 1826967) (lf 13825065012) (lf 1099008059235991632) (lf 1826967)) (node (lf 139101174472861) (lf 9150593984532266614870) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101313184) (lf 1004413779926663224) (lf 15101313184) (lf 15101313184)) (node (lf 3293449) (lf 6936741465019331723284) (lf 3293449) (lf 3293449))) (node (node (lf 57728186064937) (lf 92362466721816) (lf 57728186064937) (lf 57728186064937)) (node (lf 58829979639883) (lf 122606955347980) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742763) (lf 1004423676739420234) (lf 7315742763) (lf 7315742763)) (node (lf 3293511) (lf 801730896981262372) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204363) (lf 3473755) (lf 8707691955289546227748) (lf 1204363)) (node (lf 1053937981793255562) (lf 954863182198259736) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6241787973) (lf 115455096930316) (lf 6241787973) (lf 6241787973)) (node (lf 139104396091627) (lf 1062972121699680338) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892968591) (lf 14228676692) (lf 828760191729549360) (lf 13892968591)) (node (lf 29140480991253) (lf 8265123215508996046876) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327672045637) (lf 1004418176631062564) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298276040563618513108) (lf 846758097832804364) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8043618171440365453450) (lf 14362001432) (lf 8117450199120411656248) (lf 8043618171440365453450)) (node (lf 136351858475176) (lf 1135039055815114804) (lf 136351858475176) (lf 136351858475176)) (node (lf 6241869853) (lf 122608834625584) (lf 6241869853) (lf 6241869853)) (node (lf 1139548161054572732) (lf 909830483788398604) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1368227) (lf 113262583201856) (lf 1368227) (lf 1368227)) (node (lf 96718788228421268019740704) (lf 860277697908342792) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990891) (lf 990895278490615868) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 801722104512135188) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 1098968476817162276) (lf 4630814725)) (node (lf 4094042125) (lf 981897974504865816) (lf 4094042125) (lf 4094042125)) (node (lf 113813078204559) (lf 1004393986301149204) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 1099008059235991647) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 105557411520536) (lf 103359462211632) (lf 1220629)) (node (lf 93091568025198314593222676) (lf 9298023796645367906344) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269653364884) (lf 1004400584578973734) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781943) (lf 90165322481676) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506840682645) (lf 131951865233436) (lf 103361072988220) (lf 121506840682645)) (node (lf 9224227824150620029098) (lf 8265105220901695832128) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733455517) (lf 129749620613168) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023647) (lf 111057654333452) (lf 2023647) (lf 2023647))) (node (node (lf 100617059377319) (lf 119860995244116) (lf 100617059377319) (lf 100617059377319)) (node (lf 5704818693) (lf 891817738707189768) (lf 5704818693) (lf 5704818693)) (node (lf 15906676933) (lf 107764958167108) (lf 15906676933) (lf 15906676933)) (node (lf 3408183) (lf 8117477200926966628372) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355786375) (lf 3424633) (lf 828753597881057318) (lf 13355786375)) (node (lf 855780147877691534) (lf 1117015860944044056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102157552558725185994768402) (lf 945860935041040404) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1974508) (lf 6272631650169745866760) (lf 1974508) (lf 1974508))) (node (node (lf 116558232961156) (lf 102265520603188) (lf 990902974870536240) (lf 116558232961156)) (node (lf 9076653869361651925158) (lf 8265105211006091182126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120885333) (lf 105014501376038) (lf 8120885333) (lf 8120885333)) (node (lf 2056315) (lf 846770192460890124) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614215221262) (lf 102266258800686) (lf 8707854102468317904964) (lf 86441664369572614215221262)) (node (lf 35738221977629) (lf 9150666037728258162766) (lf 35738221977629) (lf 35738221977629)) (node (lf 778319) (lf 990896933328093234) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 7231862348601457147924) (lf 3162371) (lf 3162371))) (node (node (lf 26940786663433) (lf 138553498501216) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466157489704943750) (lf 1098953083654496264) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 1004423676470984774) (lf 16577781927) (lf 16577781927)) (node (lf 3473729) (lf 7231871364596804927524) (lf 3473729) (lf 3473729)))) (node (node (node (lf 5033271307) (lf 1335320) (lf 1098971775351783466) (lf 5033271307)) (node (lf 92487031301390908245950482) (lf 1134992876326256668) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6241820755) (lf 122606552743972) (lf 6241820755) (lf 6241820755)) (node (lf 2007157) (lf 74772159791112) (lf 2007157) (lf 2007157))) (node (node (lf 3825410069) (lf 1008923977362178134) (lf 6936804531906789441586) (lf 3825410069)) (node (lf 66524816023605) (lf 1080969471201902644) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608357357895706) (lf 1004411579963850794) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366077) (lf 129749620228108) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1318945) (lf 15033172020) (lf 1318945) (lf 1318945)) (node (lf 138551150198940) (lf 9298167939321234718810) (lf 138551150198940) (lf 138551150198940)) (node (lf 876647) (lf 1004418177973239864) (lf 876647) (lf 876647)) (node (lf 3277077) (lf 8707628896098669903892) (lf 3277077) (lf 3277077))) (node (node (lf 92919941079177) (lf 954855485616750616) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314768011) (lf 105015306240012) (lf 129207314768011) (lf 129207314768011)) (node (lf 15906726091) (lf 1062960575552520266) (lf 15906726091) (lf 15906726091)) (node (lf 3457359) (lf 891802890870849572) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155655) (lf 3277139) (lf 1062939679261065252) (lf 155655)) (node (lf 828755251310133384) (lf 864786790262095896) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8634058124478159274122) (lf 122608163454988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 120959097602128) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476885643) (lf 13087604776) (lf 9002839863767970807850) (lf 11476885643)) (node (lf 1089973376620322978) (lf 7822284264148849655836) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045651) (lf 860290893927120932) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329169461) (lf 8707709954294892953608) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6107144219) (lf 1135030262339436640) (lf 9002893911361545863218) (lf 6107144219)) (node (lf 66524816023593) (lf 981897974504865844) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675210) (lf 1099000916034355242) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245805) (lf 1062947375842476044) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6509830169) (lf 116560447045686) (lf 6509830169) (lf 6509830169)) (node (lf 516151) (lf 9298276029010826690656) (lf 516151) (lf 516151)) (node (lf 942147) (lf 1098983324787834936) (lf 942147) (lf 942147)) (node (lf 3391773) (lf 882786895388868628) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 846766895268331556) (lf 7158066364012550996100)) (node (lf 3288686605) (lf 963872580610506776) (lf 3288686605) (lf 3288686605)) (node (lf 7315529741) (lf 6980100108) (lf 7315529741) (lf 7315529741)) (node (lf 138554573168874) (lf 120953259155548) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 3422724115) (lf 16107044899) (lf 1098976173398310960) (lf 3422724115)) (node (lf 64325524332597) (lf 8855220874082240544808) (lf 64325524332597) (lf 64325524332597)) (node (lf 134705007206611) (lf 90166933577764) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982748884) (lf 1062930883167813644) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 51129237020685) (lf 16912449560) (lf 1062950674377605176) (lf 51129237020685)) (node (lf 94902964506261946789871642) (lf 8265105215404137693238) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8389402717) (lf 6375997488) (lf 8389402717) (lf 8389402717)) (node (lf 1056879) (lf 1062952873400696844) (lf 1056879) (lf 1056879))) (node (node (lf 88255274414891845003001860) (lf 131954281152576) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115624304800) (lf 1004396184519131144) (lf 106115624304800) (lf 106115624304800)) (node (lf 7315726437) (lf 1098983325056270396) (lf 7315726437) (lf 7315726437)) (node (lf 3457325) (lf 7748461254658811691028) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 6936741474914936373286) (lf 13221666949)) (node (lf 7315169293) (lf 1008922871206674456) (lf 7315169293) (lf 7315169293)) (node (lf 1071978770998050958) (lf 1004400583371014164) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856946281) (lf 765686706262343688) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29139004465157) (lf 756694358065217564) (lf 909834881834975280) (lf 29139004465157)) (node (lf 93696104730989123407855654) (lf 8265105207707556298792) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839151175) (lf 882810541465698342) (lf 5839151175) (lf 5839151175)) (node (lf 8121131113) (lf 765703198936973324) (lf 8121131113) (lf 8121131113))) (node (node (lf 8117414157133615939732) (lf 100066832859176) (lf 1098981670956892220) (lf 8117414157133615939732)) (node (lf 35738222026805) (lf 9298276011418640646208) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053717661) (lf 1004403883919212594) (lf 139103053717661) (lf 139103053717661)) (node (lf 1126035162746568894) (lf 129749620490252) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 6715398561535624495238) (lf 119861129461846) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026937276495052932) (lf 945830694914506760) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1099008066820014244) (lf 1098986074036666436) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3277113) (lf 8707809040083765051412) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 91266445082662) (lf 7305658333200028598407)) (node (lf 3288719401) (lf 7084306414808068325404) (lf 3288719401) (lf 3288719401)) (node (lf 118211795902611) (lf 105013293416468) (lf 118211795902611) (lf 118211795902611)) (node (lf 7718199347) (lf 8707601867903835865096) (lf 7718199347) (lf 7718199347))) (node (node (lf 3691175955) (lf 1135009371618508858) (lf 6979977264) (lf 3691175955)) (node (lf 35737953558581) (lf 9150666020136072118318) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120967253) (lf 1098983323579875366) (lf 8120967253) (lf 8120967253)) (node (lf 16980599019) (lf 1098971775351734284) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826977) (lf 119858445107246) (lf 1062960569982255178) (lf 1826977)) (node (lf 4094074909) (lf 8855446078252865290324) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 1098983324385181746) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 747678905225494548) (lf 3293443) (lf 3293443))) (node (node (lf 31339370061861) (lf 85765396856856) (lf 31339370061861) (lf 31339370061861)) (node (lf 13289160840) (lf 105014366601228) (lf 13289160840) (lf 13289160840)) (node (lf 13282196226605860044900) (lf 1098987173548294214) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195205) (lf 765702099828031524) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 7231925407792333471780) (lf 1138821)) (node (lf 3959808043) (lf 105557411659800) (lf 3959808043) (lf 3959808043)) (node (lf 5436432397) (lf 108864469516300) (lf 5436432397) (lf 5436432397)) (node (lf 8389501035) (lf 134155384815696) (lf 8389501035) (lf 8389501035))) (node (node (lf 1946263563) (lf 1597492) (lf 8707709972986590625834) (lf 1946263563)) (node (lf 33538930286643) (lf 9298023790048298139676) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135158293) (lf 1004410480049553444) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028083) (lf 1062924286098735112) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12550643867) (lf 11677319192) (lf 846777890384609336) (lf 12550643867)) (node (lf 106115288719529) (lf 1008922871206674484) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956382669815962) (lf 122607894986800) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067180221) (lf 101160438923276) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15101075617) (lf 138550679928886) (lf 15101075617) (lf 15101075617)) (node (lf 1564855) (lf 105013293342740) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 1004410481660166204) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 990873288056373268) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 882795692287361060) (lf 2483101701)) (node (lf 7315218469) (lf 963875879145439256) (lf 7315218469) (lf 7315218469)) (node (lf 7315628045) (lf 129757338238988) (lf 7315628045) (lf 7315628045)) (node (lf 7449731119) (lf 1098999263142862940) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 16644333688) (lf 101160438923312) (lf 10403094675)) (node (lf 33538661720085) (lf 1008898681950601256) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704470319253) (lf 1098983323445657636) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130803) (lf 90163174998028) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663781805736280076) (lf 100066027552796) (lf 1062950674377801784) (lf 85837127663781805736280076)) (node (lf 103916399648939) (lf 8265105217603160948794) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241820701) (lf 122609640030256) (lf 6241820701) (lf 6241820701)) (node (lf 1007711) (lf 990899676335603724) (lf 1007711) (lf 1007711))) (node (node (lf 1026913085091496068) (lf 117661569302606) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 614467) (lf 1004400582565707784) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 909834889686761540) (lf 7852630117) (lf 7852630117)) (node (lf 3506479) (lf 846758099175309332) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617319431) (lf 3178869) (lf 882796790993518630) (lf 2617319431)) (node (lf 26941189349415) (lf 1008923970718318616) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192783) (lf 1004406080929234964) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 74773770108936) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 83418980840616371454885892) (lf 864780749122306076) (lf 107759119401008) (lf 83418980840616371454885892)) (node (lf 101717107957911) (lf 9150593959243499175976) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 909832139229970470) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950943288) (lf 91264834125836) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 270363) (lf 117659019165736) (lf 8707773037675025088580) (lf 270363)) (node (lf 4094124085) (lf 9150539936938691559502) (lf 4094124085) (lf 4094124085)) (node (lf 1135030266232520860) (lf 1004410480989077554) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067521) (lf 134148204068876) (lf 8658067521) (lf 8658067521))) (node (node (lf 8486322024707295297670) (lf 138552827412566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504384708614) (lf 1004423672310235144) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 1004413780866187334) (lf 7047274567) (lf 7047274567)) (node (lf 3440955) (lf 1098959680724336660) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740061028098481635332) (lf 3539325) (lf 9003074048749571244070) (lf 9740061028098481635332)) (node (lf 62126769446959) (lf 9297915703657241051164) (lf 62126769446959) (lf 62126769446959)) (node (lf 120410953375891) (lf 1098983322371915796) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662515) (lf 747672311913824264) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159239) (lf 963883580894396494) (lf 1062964968028782640) (lf 12282159239)) (node (lf 35737953558553) (lf 1080963973643681844) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549304248956272724) (lf 1004400584847409194) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16846315707) (lf 107756703318028) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826971) (lf 138550143057966) (lf 1098999263142838352) (lf 1826971)) (node (lf 106115557187741) (lf 8265123247394833252438) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101313244) (lf 1004410481391730744) (lf 15101313244) (lf 15101313244)) (node (lf 3178761) (lf 765693303735009300) (lf 3178761) (lf 3178761))) (node (node (lf 57728185999397) (lf 1008892084880637976) (lf 57728185999397) (lf 57728185999397)) (node (lf 6107553867) (lf 122606686879756) (lf 6107553867) (lf 6107553867)) (node (lf 13282196226605860044840) (lf 122609103142986) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3162439) (lf 765702103586127908) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3342681) (lf 6936804524210208047140) (lf 1138823)) (node (lf 129204361715851) (lf 131948911951896) (lf 129204361715851) (lf 129204361715851)) (node (lf 7315628107) (lf 111057050353676) (lf 7315628107) (lf 7315628107)) (node (lf 925805) (lf 115461539561554) (lf 925805) (lf 925805))) (node (node (lf 13892706443) (lf 13087801408) (lf 1062942977796210730) (lf 13892706443)) (node (lf 33538661834789) (lf 9298113862040845713436) (lf 33538661834789) (lf 33538661834789)) (node (lf 7852433477) (lf 122606553006116) (lf 7852433477) (lf 7852433477)) (node (lf 139104933028053) (lf 765693303332175884) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12550627467) (lf 12885426200) (lf 7453367412465659838520) (lf 12550627467)) (node (lf 105565532897448) (lf 1008926169741606964) (lf 105565532897448) (lf 105565532897448)) (node (lf 53332555816989) (lf 107758515421232) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104127525053) (lf 1098979471933243404) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 352291) (lf 131953878499386) (lf 352291) (lf 352291)) (node (lf 96716463925156082222497824) (lf 122604673400840) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990887) (lf 945860937725395004) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 6936777493816350752788) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630618117) (lf 3260771) (lf 8117477209723059650596) (lf 4630618117)) (node (lf 4094042149) (lf 1116998268757737496) (lf 4094042149) (lf 4094042149)) (node (lf 100949364644900102929465358) (lf 860277698713649172) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194287) (lf 134153237332072) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013756563) (lf 100059182293016) (lf 1098979471933243440) (lf 12013756563)) (node (lf 93089501971846011145191444) (lf 8264979106917989695528) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 105014500917286) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880279) (lf 882795691481792524) (lf 16577880279) (lf 16577880279))) (node (node (lf 121506572230805) (lf 117658213859356) (lf 8707746011679214305340) (lf 121506572230805)) (node (lf 138001394393259) (lf 8855392024062220468288) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218715) (lf 12818645040) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056415) (lf 1062958370958917644) (lf 2056415) (lf 2056415))) (node (node (lf 88859811120685952419553314) (lf 136353267253326) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663171) (lf 1004406080123928584) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 1004418178778546244) (lf 7852564517) (lf 7852564517)) (node (lf 3391797) (lf 8117450179329202356244) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9597689991) (lf 3342709) (lf 1098969576328527910) (lf 9597689991)) (node (lf 96218744414351) (lf 1117012562409111576) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033618231379) (lf 1004413777510744084) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175186156) (lf 666607517010395144) (lf 16175186156) (lf 16175186156))) (node (node (lf 85771907383428) (lf 927833893154439208) (lf 1062958370958917680) (lf 85771907383428)) (node (lf 135801968418983) (lf 954858784151732270) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553853078) (lf 1004418176765280294) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905708437688) (lf 93461709930508) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 221207) (lf 138549740404776) (lf 8117513256112264724548) (lf 221207)) (node (lf 8389107771) (lf 8265123242996786741326) (lf 8389107771) (lf 8389107771)) (node (lf 794719) (lf 122607492530226) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 6567779561946705330196) (lf 8657969249) (lf 8657969249))) (node (node (lf 22542605918217) (lf 138553095848026) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503909063) (lf 1062924286098661384) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 1004418178912763974) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 6567788577942053109796) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11342520453) (lf 3473791) (lf 990885382684278826) (lf 11342520453)) (node (lf 62126769446953) (lf 864776894657495068) (lf 62126769446953) (lf 62126769446953)) (node (lf 8929206032956583854226) (lf 1004393987374891044) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315699) (lf 828737101985349640) (lf 16846315699) (lf 16846315699))) (node (node (lf 31337759301653) (lf 1008922875703066708) (lf 129749620686896) (lf 31337759301653)) (node (lf 66524279136281) (lf 1135009369000722484) (lf 66524279136281) (lf 66524279136281)) (node (lf 1794139) (lf 882810541734133802) (lf 1794139) (lf 1794139)) (node (lf 68727732084829) (lf 115454224236556) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1564815) (lf 14227767348) (lf 9003002015344788996178) (lf 1564815)) (node (lf 105565801365660) (lf 9298167937122211463254) (lf 105565801365660) (lf 105565801365660)) (node (lf 843877) (lf 105015709139000) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 7231889370199221420052) (lf 3326217) (lf 3326217))) (node (node (lf 57727649128457) (lf 819747494782369816) (lf 57727649128457) (lf 57727649128457)) (node (lf 50033081278475) (lf 12818186252) (lf 50033081278475) (lf 50033081278475)) (node (lf 7181262891) (lf 111063493050442) (lf 7181262891) (lf 7181262891)) (node (lf 3342663) (lf 828752495148138532) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335435) (lf 3490139) (lf 9002839860469435924516) (lf 1335435)) (node (lf 1053944578863022218) (lf 1080963973643681816) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7315529797) (lf 122609640030220) (lf 7315529797) (lf 7315529797)) (node (lf 139104396091621) (lf 1098993770618060882) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 927837190347636870) (lf 14362632278) (lf 846774590507466800) (lf 927837190347636870)) (node (lf 64324987412517) (lf 9298140883638609985564) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995510293) (lf 990896932388569124) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982863588) (lf 882786895388639244) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1286173) (lf 14630469656) (lf 8707746009480191049784) (lf 1286173)) (node (lf 1116998273120780456) (lf 7822284278442500816950) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725718605853) (lf 111063492804656) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548160517701820) (lf 103359462211596) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1400995) (lf 116561118134336) (lf 1400995) (lf 1400995)) (node (lf 106115557171361) (lf 1004392885984198664) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925283) (lf 105015977771068) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 9002812830075578630164) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3260777) (lf 8707854084876131860516) (lf 10000343173)) (node (lf 7315365937) (lf 1008919572671741976) (lf 7315365937) (lf 7315365937)) (node (lf 131405532717199) (lf 860280997248581652) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911023) (lf 1099008066416705644) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004465171) (lf 113260637044760) (lf 990895278289027120) (lf 29139004465171)) (node (lf 1499191) (lf 9150512894450206359592) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 860288695038050342) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577650871) (lf 990882084149297164) (lf 16577650871) (lf 16577650871))) (node (node (lf 121508719763613) (lf 136349911810076) (lf 1062952873400860732) (lf 121508719763613)) (node (lf 9224227824150620029082) (lf 9150548936441364922432) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766813) (lf 129757338239024) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023615) (lf 1062960569982205964) (lf 2023615) (lf 2023615))) (node (node (lf 96218610196615) (lf 123159530176596) (lf 96218610196615) (lf 96218610196615)) (node (lf 11953940565910645915652) (lf 1004411577682149384) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676901) (lf 107759119622212) (lf 15906676901) (lf 15906676901)) (node (lf 3424567) (lf 81370840432660) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 8707691956389057855526) (lf 11208351879)) (node (lf 1071961176664260774) (lf 1135030259721961496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438002440724053245970) (lf 945837291984273428) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 738665108900970504) (lf 1990771) (lf 1990771))) (node (node (lf 954848892909928580) (lf 105564055535668) (lf 111057654333488) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 9150548926545760272430) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839167513) (lf 91266445205542) (lf 5839167513) (lf 5839167513)) (node (lf 8389615707) (lf 882798990016725004) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319067) (lf 105564793733166) (lf 9003002007648207601732) (lf 1319067)) (node (lf 68723839311925) (lf 8265105231896812109908) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843423) (lf 1004423675128807474) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 738671708118220820) (lf 3187075) (lf 3187075))) (node (node (lf 57727649128487) (lf 136355548954736) (lf 57727649128487) (lf 57727649128487)) (node (lf 13356277897) (lf 1099000913752653832) (lf 13356277897) (lf 13356277897)) (node (lf 15503777959) (lf 108864469794886) (lf 15503777959) (lf 15503777959)) (node (lf 3506497) (lf 747687703466000420) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2885804043) (lf 1597464) (lf 6936777505910978658346) (lf 2885804043)) (node (lf 92487031319405306755432466) (lf 7084369465202851627036) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5704933445) (lf 860285396368900132) (lf 5704933445) (lf 5704933445)) (node (lf 68727329415221) (lf 74773770403848) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3825410057) (lf 1117010363385823267) (lf 8707691962986127622194) (lf 3825410057)) (node (lf 31339638497305) (lf 1116998268757737524) (lf 31339638497305) (lf 31339638497305)) (node (lf 121510733439179) (lf 909832139498405930) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419772) (lf 134148203610124) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2214830105) (lf 16107044916) (lf 2214830105) (lf 2214830105)) (node (lf 138551351550108) (lf 9298239996915272777818) (lf 138551351550108) (lf 138551351550108)) (node (lf 942183) (lf 1004423675531460664) (lf 942183) (lf 942183)) (node (lf 3293461) (lf 9002776801278559600660) (lf 3293461) (lf 3293461))) (node (node (lf 101716168335497) (lf 963862685005709336) (lf 101716168335497) (lf 101716168335497)) (node (lf 1053962173398212802) (lf 97862910623756) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906726059) (lf 1062972121162809418) (lf 15906726059) (lf 15906726059)) (node (lf 3490127) (lf 909817289648767012) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p31603 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x158428545098ac21422286c5610a1915be2af856e8ae7157c2b95269876a49a2922c3b9248948be0cf922ea407170c901520d831648328e5c563239505360d0814ca39f0e3c8e74807808e201a940c6370cb509860e381cd0bb2098293fc25d013201e293ec03b077d1efe42f87be835f071c0e4800d0b1606ba93dc68b24f30efc3f58854a4ef029c510527583160e9a939c77f10a949c62ee86d4a4df16f41e3526d8c3a187c2d1526b82320382934c0650bbe0f72933c099012a009a1dfc3ab077d15c62a08570a4cb09cc4d3526393ee1952930c4810936125c7da4475877211d292fc19b0082491c2c591b2a4bb06041a58105025920c60c18831025a1e363f1878ca4b71bac19e4ab389ce13745634a1b89d6139c26e8a4e93ef18cc31885a290bb217c42e42f585ea286c4fd82f113ed286e18482f715650bd618582f5060e286a92cc05b007e01e2908c5c52421495e7dd848322b54956399871894430eac01d80cd24260efa23ac67908e90c161828a20a4a7158c35d83d709ad49466398e23091a372a591d0d31f2a12348784475817211d255ac3b70c12168a19fc38d067d0c16591830505de2ad2591cabb05e62c8a927c049078d28865108a0505da28da926c0b308ed492e9219246a493006403c524780b60732922c5610ac611c2921c5dd0bb21d1a13ec19904f9490611f82491d5d48fe1dc80b308e948f6375833ea4770ee423a52398b9e014491bc5ed00de48d6420877590461dd21a0c38d068148ce1c686eb068148c60878148a45f1824045821ea45b1d24341870084c70e44131522b8716062c1d041b18336170c0d84233846648a476e82291e4d48a68be82251dc908ce76b8eed04663bf2847c23d211d489e2d585eca44b097c911c63f0c76168a57fc4c709e52bc65788aff1e5e104c7a54aff95e22bfc2088f329e7716ac1df4e73833607ec16f81ce95ff105c578cf3f1e7610a47954a199ce603ec7b94a0da336283450c8ae906122bc250cc2ef05ee2bfa506d19b143228341788a0ea443011406b521f8e661b6290ec1f703ba3b42738ce711d02077c747521ba09e07948675219883210548ae47eb90461faa90bc5c30d3d1dfe411877ea42b16ec389869ea4271fb43c0c7d50f01484602491b2a33f177c8cf43a58716063c1d2520f831e0e9a906c375074d482e3a78398a41347d43a35207876a15942b183dca40b03ec24d80cc8f6321843d85203833601140d745758abe063c2ba52018b461a3c31051ff817211e2164c387059147f63b887e680c30ed4030809d07b947ee166919ea3f31f5c3d4c8730f5147de413878790d21e1a8fac6e70dca168a8f9d00120a2075c73e51f18c02190a0e5c19d0395467e0ce919ea29743a420990da87530e2c18883a89e5b47c48aa8f2d229547c68f8841508263d1a8f8d167085a3ce28f7c38b075147b6374853f0e3d47ae08384fc9e5b106c2098f2ca36b159404e91b4888f0ed4131844700ca0f728b6c6ed08d2142a8a8d15122aa10ac7a35151885210bc7964ecfa0d210b47674f439e8645b42169150a3cf155c0c491e70ada47a63ef882d905e20b28f3c1890739479637181090655478e2af85430ae147860c783a8829b19e405c82888297052c0af814ca3bf0a8425180a7019d47762d681a6a3b7175402a83cea3b31e543b8c8630ee1475e31b8658a3ab1bac3a351d38ebe1f928e8c7170c4d473e35f80f305bd473624780a9019d472e35f80f309a947263cb877d908a1df28e3c6350cb147160b1816104c61cec17051c38c6e098a070c6e90a15036e070801101b547068e0823b047239428e0ce430482399a8dfc55f0ae913d6365849309e91da61db8768a37b46ec06b47698c12022c20147638b521dc43ba87630ed22144420868b0afe17b28ddc0af015a05ea8dcc19b03f606aa8dbc7130c4d46d63208446a3130e4413047f5834246223d1c565088d1db63b687a28fdf208c3fa475f8ebe1fba8d9c19b035d46c636385ec800b001400085d10371469e3f788611075201e1d991a68ecb1d9440351af8b9e0f3241ec763107946b62f6857f0d111fc63b187f0a3571b1c77f51a98b8a46923cfc8630f3d469e2e084b7078d09761c8825c8f3b21843ce51a5833606c2315c5d10bd903c607680f1004d189e315858d0c4d468e07780eb004d0e9e1c583a6a3431ba4088850aa33f01940e6519d86de062c1d3439b87060e6a353c0b105111a86353858f0d41466e8cd919d06060bac50d519da3362c8c1748a36a3370bf417382fb144146668cb8ed7048e41ea8cbc23b0472088c77251959d5e401c11a8fe6a327067412b8218a323411480482411d89423e1208227211d463e27484e709b6294a8c6c34f1655462e328864f225d4626058866f0511448e0b081690291445e8c49123085a445a8c4c41b082a447a8c2c16302d60522880c2cd0635402e8059101230a40b41489104a017402c153828f054640528c3d187054e0a8c8045185852a0aac8065101a30a402e880829b0562402a880d01f052e44028c3cff7056242da8c2d01721fa0a7c88a5183a306193c32590c0a307430c3289144a303017c031817aa2ff09bc4b64fc588fe12447e24e55a2fe3954015802f1d2539568bf8e55006a39028bfc02d006600e4721517d849208fc1198ed6a2f708cc11f82451fcd) (ReplayFast.packedGroup 6 0x48f29a6c66f0d454d2e2a2818d2461211e41a88468d5b03a4356815d0f820b229a4c46309a94d1e2dd869ea68b013c0dd532f8c824cba9a1c25d02e20b8a9a0c6df0e054c8e991812ca67f097410991a2a67b0a04933482b8ffa20aa085c10b01a605128f2c27b23c94cee13d832aa67302c4142533781e6135a99ad2410e014cce3e18838a4971d3492541c584c606fc0e2831ca663499c131532f813a098a996c6ad05914cae8da922f25094ca600c80d6a64f05ac3d15325861e47ba991c78b0fa14c864378700a63f05ac286531d907a20ca98cc1bd04be097439d9318a63706f4131931982e20b8298bc46323954a1604e9284a62b20f43f3531381160872973c38d25cd4c4601f9205004d4c3e01f920500f14c361ea8444a617044429c8148a52706249495309816203728a5d14b21914c1e2c6859d0d454c162e181aca6070104980c5bf23494bfe1ea8448a5fb0f441f052fb9032209a95fd2bf077d4be6874824520014bde0e28281004d4bd6085810d004d4bce40c87fa908f211c32952f1821e48ca977cef91dde104477952ed841e41ca975c6b70e8d4ba61f784378c5e10da973c6ef067e4b963398746a5c718bc12952e1808a469296fc5ed25bb20f43ca50dda1ba10ac20c90c6a1bb433420a90dca5b71ba429b871ea5b319a435152d78a561d342b652d5820a1b8419652d38bfe086a968c2391dc14b3e1cd8703259b214c3ec52cb841e0cb2964c00b0fee0f3a963c1b304094b1612e82630c76087a961c7170add4b060d392bf8f361fb295ec6e307de13f295dd1a305c14ae60498438a56f1bcc28752b5a3460b6a959cebd1dc2088c77a47d58c261d2c29981070dbe0fbc38187d509f921be3c6886ea563091c77052af85020b6a956c05b03954aae370874d0a4e186c925d24b0ad94aa62df81aca54f044428647d58faa21b2952c11b0de61432951c3d108894a86061812ca53f0f44224873b09ad4a760c0929b8eb20e6a94cc54525114a5e3ad839aa52b01048d952938eb60e6c8f4d1e90ad94a4602b8078a51f43342108ef8a51b107c777484d8fc22132945c75d0fc94a260c68572909715b4416884aa50f18dc8c452858c82462212ac62f04a92c8e9308b22a4cb1d943f4525790a620da925c7032483214c413522983ca4012912c38b23c148660c691bea41742d4855842d1dd5481602b805902f548063b3878ea3d7005c03c51e78b6a49ea8efc3d109ad216636f8858a3bb18d432d51c5808206aa8d7d21107d546b631b825ea2a302e433c828a888f0e442234e739ce6072a7a1c5bb24013cee2d491ac84c3067413048798722489243bc19d249521d6930925690e708f49144871805a48121c1c38323cd21a68a88f428ae3157c2b8486784e24992431c41b243121860188f3a860b091492042f585ea0c1242fc383241521662ac91ea909305948e2482f875a46ba411c19323b9207e01d91de8fc71ac4369439d87060e72129c38904a515b62ab856c87970eb41e543cf875a0f3a165c387059506ee0ca81ba836f06540db41b9832a06e212ac38904a90b1e1c382c6858b0e1c1624329870a0ca20d3c193034d09fe0cc827e87330e0c1cc439787060e5a22fc3b108bd0f361d683cc88b70ec422d445d8762117227ec55909f910de2ae84368ed71f8c3b547e18fc61f823e9c7e30fa51f0e3f187c282bb20bc0ae478b905e1e2a3ffc82f0ffd1f56417881e8f0720bc3c1400b8faa002a3cdc7d50f351dde3ea87768ecf208c3b3481590462052404c82310111ff642487fc8f5b21243d647a790921e9a3dcc85f0f71214e4348866903321a440c47cd90d21f323dbc8690f6d20d643988348ff321cc3fc47cb90e61f2a3ddc8730f75211642288529027211440947c7908a1f1a400c8591001203e431880e8f2321843c8475d90c21d72401c86110051cc643b8730907321e4398483790ea1cc241ac8710e61162641b8588906720d42c44791906616223c7c8390b1105763c7815c8ed71e440ae400b8ed6002a3b3c76700151d863b0800a8ebb1d740055283808e12cc1e34327870a0c9a195c38506550cb61c2832c89f7156427d44358aba10d221cc55d087111861d884609f8b12647e2526f876649ba935c56124d5497e0fe925ea4b70e3492d40e18ac20382923c19d248d493e1d9924e956b067c55a523d871a48f2926c3b9249947ee2ef91faa3ff19e48ff51e3831a478a8f2c38523c9476e1d691daa2db15848b651c38722470a8d0c53f234146e602291b884bf0e4412f4265872209920d5c19b035506b60cd81ac8433067c10c421d833e087210dc19f0435141e2b08506878f0ecc1e34407876e101a200c3b708010ffe1db83fe8d4f068435344458aca1112221c565088511262b2844885bb0e3c16e42e1871e0b82171c38f05c511c61dc847086870e341a1433d871a0cf219dc38d067507360ce81cc839306740e441cf833a073a10fc19f043d464e0419192850b0684142428983420a2223cc3b908f111ce1dc8472838f06740e344d98ac6136226bc56309ad13562b184d485b70e3c16d42df871e0b7a8cec38d23390a360d0828c850f0684143428b83420a2a110c19f04410f761da83dc88070edc2014405876e101223bc3b908ed13462b184d089a7158c26943a387160e8a1d0c38b0741143e2b0850e8a17)) (q (ReplayFast.packedGroup 6 0xe3c1c88449196e493c1e3800d001e004401480470086071c0e781d10b2a165c1108403051a02042078b9399fe08b464a4081984a2f846078bfd182a2e4c5f38bf1075a066414e80a700a2020441187670f3132de9d38cb719b2331c6718ce78e7205b425584b10a1533660b28ce70ae6336420593a71b9a37dc0b987430e7e135c6718569095637c432d8d1f098e19445b953a7871e0e44698c5df00ca073a673ccb702e61cfc25884a509aa49a4671c165237e32dc39f86d307d24e740ff935d19bb337436686cb1c6d33766c086c71b0d336665b8e2502da1ce428681650ae61d0c32d8d310ca226d44ec916513a5335601c82a901f24722663c38f07220ffc2008cc38b2a32ee00b81ce996f1d0c0bb838f072211241e983d5039d32ce2e783ca98eb1b1c24d868a98770e341c780b90cf20a325f6c5fd0c412c061c6839125a52bde93980cc864b0334939868a84db09b465b832519c609045f646fd871a0e2c1bc4325871a0e2c1928379064a2fb461d838d02ca05b41c58cc3028604949e4838d071e2bda192cc3b071a0e3c37e8cc3064a2bde159829919ce32ec53ec66f050d0c965f68c3b0dfa330c092816502da050c1c5832514ed1bf61c6816502da0e2c1a5c71727950c961c6816502da330c1b08143069229d2136c26d18ea0114192930119c50c961928cc719ce0e3c1c6933919761ce41c5860b1966330c38d829b0dfa2c0453e834b15ed32ce192838d07160dda192ccc7071e0e3499c8cbb04da31d4022873907220e2c8d2858d0b7e086c6718cb3064a050438c8378864b182c6738739071a330c38d829b0dfa0c9457b4cc784da31d4574c04503610bce00e80dc84db0bcc65d826d053a0a5c14f8c3b1986339c5748cc7071a0e2c9d380da998f050466c8bed0856201c6634ae995d2333e1c78ba187160c6a136c26d03a233742d68ba1198e00f441187990fd60efc23d849908fe124424b8c3b19aa3364673866d249a13fc667841517d94ece33687110d492e8666e87431742338c65b86570c9a25fa5d0cba1034609b41028ccb8b7a4eea5d0ccdd0b5a2ba413681d1071e0e2c23d93c718764ecc01c88230f321e543bf883d019a0c6c36185ed0b9e03ec66583df17414f2e0a28376a79329dc53a834d14f94f1e66e873f096e339c9e2c6d327871b1c4c051c9819a472441153c18d860c6a9dfc5cf00a20f3a9dac039275f03348e481a6a7531cfc36c53a58b9e489a9d1c667273f02ac22f4cbf81660372574c1a3040609b2179c26d03a20e341c7838b050e053499c866f19aa30ec673848f056a00e42db81a70f2e21149da86c30636283465f426d85e632ec9cf826c95ab21143cb42f395aa31d41c7838b275209b61c782f307162ba4554839104d92b56179838f07220e2c56a93c11976484466393bf05e60e3c1c58ce7274a30ec9d9803b09464ebc574866304fa1ecc3d8877f109e0334345830927454f061c6838f050e0a142c7801123654ebe9cf82a119754e96673838d071e0e2c99c93af19760a5465f8319a75a0c6256ad3a515d22aa4136c26d15a94efe66e85ad0b5631d49088cc685e70e3c1c5831705e54ef62e093bb80860f1a9dcc6630d154ede3898378a76b0e341c782870cbe19bc3458ce6a7670e341c780a1014e0a1465d53ab8cda4932179d3ab071632fc176d3b305da0bcc50753b393ea0bbc55553b1871e0e2c18b53af99ce0e3c1c58cdd275a260418c86c9197d4eb639f86d2a7570e3c39f838b273e32ec9d58c75274a339c14a8cbf0da60c629d5d39f19760e3c1c593a985224e8a9d3c69706f54e969cf8cbb071e0e2c9018c3b05264e8e18b8cbe84db09b465b53a18082170c8d9539f871a0e3c14382852672163c3378011187646cc67382b518e94e761c783912737016c0e35399870a1b8441a5397833e067412f52e58cee4b929cac6e10e054e4e349869b24454e468df81630f454e3e3058658a71b17fc3104437812610da2c4c7650b114e2e39d8656a66b145436f874d03064b5c1b59334a71301bc8ec81a6a70f046c379850aa70b1a5c36b5383820a1b841955381831e15ca9bfc74d0a2a15b28b2c51307de112c8b2537d862a47ba9bdc7cd106d4de687b8e8f03d241029bbc1ed20093a162dc83be9cc33984742901b03d242ca742c1f703e23fda730ce771d0a07ac730537581e2135a165c2f701ca1aac1655373a6e6091c1209004a6e73bec11d8ec0a6e34dc4775823b1d654dc612382411fed4dbe78a823920394db682090f704723d329b5c6170c362e129b4d369225e1b2c8bc53698d8e1b34898536789ca13ac5af53658c2a1c128b4c6df249545365788863229a10b48b44a9f8a4e14a42898a9ea07f090481f536388c613429b0c5270a52148454b535f830a0d7c3a782fb073147861c7830f23c14d764ed844b136d4bfe04d863525fd4d6e0878340a6b31d5c30a86df0a2a1c0a9abc44d16b54d569aa8b5d96ba2e0a9aac9db089e26da9a9c641013a1122996c22d18f54bc67fc8eed045a41ca074c0e926594a5e09d91baa3f3083c1a486e302124a5c19687cd0fb11c9e393929926a11f762ff821c84a747e412947a786e64bc23d2c189252d1c9e94c93528497083c1a4824b0f4a1e9c3d487dd04a61c9c1cd535393b6112c8ee89b696bb112c5ae535193b611444ef534f821e) (ReplayFast.packedGroup 6 0xe341c7873f07220e2c04088b709ae023c0e381c92762013400b80190b2a165c2e486d904420a3417a8cf11a8a35c46c08bb1042235ec2c38667035d084625684ab1892361c05382a1102a49cc43841af875a11ec1e787f70fe61d940d78c49095a4e7c6bd41af832e0e341c8802d014e03ec0058a2704222822047c26d010222dc047873f274e05cc26b847b071a05941c781d1035e1f8c1628b9917a2173c4f68bdb095612c46738bc50ae6131c0548bcb0d861a4436c828703f62eb45ce86670b5a117c2f6883d10092f2e5cc80a9098e2f2c2e789f3175a199c22f88050fe20f2c2188cc7178213e45268b7117c313b45b749f3871a0e3c53e49ed8b9e16a436385ed107620fc4018845102a2eb461d8bc5098e02a4330845e902b16a41508c3e858b2ff404081af102a0b145f0805103a211ec1c7838b005a03ec03787730efa204c4f6831b1c6e03ec1c7838b19ba360457f919b1c2e21c461d80a71ac127b60e8802d01f6034461842c5902a074423d8165095612c46738573058a00b402880fb00de1dbc3af880313da385c26380a9079e15fc22f49ed8b9e20bc1e78431098e331c7088df109ea0fbc2708a54858b01440e8873f274e05cc26b838f0716319c62e85cf098e0f3c3af883b058a1b3418d8c48902b01440e8847b071a0e3c39f86c30da61a4436c84ab050e07ec40a8c6718ba31142e784c70156199c4e6c3cf08be23063b287f2917b16b445ad2df10452056016805101f601bc3b9881315fe385c6ac8c9519311f8e13693a7181d13d652b851314b906be5fe8081116e11ec9d3873902ca05b439f8807250612b4369850b0ae622d40d78ddf1bce37646e985a90d8e19843f186c703a24e9c42a8857102a1e6c45e8c9103f635c407f84f50a26295a45ec38d071e00bc411829f2672354245dc5a90bda20fc42287e38d12149c28d8b7a835f05942b9816d0e72142c39f86d3274e05cc26b88bb1c4a385c26387e30e7e1b4c1c7838b035d22ee028873f0da607449d3817309ae0e3c1c585cf1176387c26383cf0ebe20ec0d782c587220e2c2f78adf167e09bc16248bb8b9e16a436385ed10761d7c41783cf0862131c6638df107de295c45cc4e316f522d60b2857302da1ce4285873f0da605cc26b88b4916f2ff49d3817302ca1cfc9ce81ff1c1646fc26b8d770db21b34090408f84da2ff404093a70e721d0c0bb816d011e4a0c256850b196d22d65de8bd117b62f2c5e286c7098e1f8e5ba851316e1161e6b884c71af50b165298b75167e2dc407f875b0a260e0a0d7c31b19b9048e27284ed139104864e6892509c6276a047c26d17fa02040478c5881a316a43639238811f09b43a1873f07220e2c047939d03fe196c6928e0b1aee1b6407e86cd014728dc8bf8a60811f1cfc13693a702e6135c1c7838b011e2ef405180fd17620c5c07e8bb103f62e7411c8ba881472f44019873f0146049c5e584b1094a2f6c3698bc50d8e02962638a5281472f440b2816d0e7e028c5e284a5095605145ed86d313e5028e23d816502da131c05489ed019605143bd84b1101e2f6c3638afe811f05cc019873f04da4e9c26b847b071a0e3c1c58c2501f606bc0e887e300a201bc3b787730ebe1df42c3808f01420294051812101a20a1463f81fb0db2466c6a24121871e1cfc1c58123024222dc16282e507031b6450642c584da0e0445a82c5105e1ab43e048b7871e244a45acca503f63602356c55d01260572090c391121d023e3af83ad00660e041c783910716032c06681230242023c3ae8583116a230445b88bd079a024c2ad82e70d59161e019806f0ee61df40538587011e032a3f1d3a70e7e377c64881fb0db235c436689248b0f029c0cc838d071e01bc3b787730eba1df445c88bb04f603320d7d3a7033a0e341c783910716071c0e4804d002e00642ca859704420a342c381af062e31fc1498c828b0f03ec019847b0fc6377c67d8d51032e01ec05380cd0ef21dfc3ae8855076215ec2c38dd318ea12ac6f347e381f600cc23d87e3014e03343bd877100d51f8e1d685c900663584676819700f61f8c6ac84c701524b223f1c16502da129425581451aba1f8c6b3812713e71b1c4f94cb78892381c66384191bd9309623d93a7071e0e4465b81c9039e074402680170032309407d8033071a0e3c1c88c95045a0a1410c8cec984b00cc1c6838f1bbe03ec612806f0aee1dc43ca81a7053a0a146b04cb7871e0e2c2e48cb71bbe30940e881ed19b30c5c6c04c2581f601441d6803308f601bc3b7875f079e131c70b8c3b095630946b04cb78b2e1654019847b071a0e440f88cb719b233fc3cc8823053a08b410d8cec99ff0144019877519c703ec0374cd9871a0e3c1434cb783e20e341c780fb192a0a1c6a84c95814e0a748e44c3f8cc631d2612c193053a029c6128823034e16dc71b4c258f261e643ae877f011e033a040d3a7071a1d0c0bb838f0722493c1e3800d001e004401480470086071c0e781d10b2a165c2e48221010211242014b9390121e62040c38d071e0a340408b93075e01f461f8c95184a33ec1168c90992b2e741168ba4987f30dc1168c3e984b01441c6838f051a309463c8c7f032e029c3ae80fb0ede01ba612c051071a0e3c1468193184a1d7c3ae83cf0152029c262923b1ab130963b7806c97fb4e9c1c6874302ee))) (q (q (ReplayFast.packedGroup 6 0x485c38884bb017211e2705c5630ac2028405480a7183e300433c84789c0f16ec35086a30e2219b43378c23183e300409480a90532033a6f3c5630ac2379a6fec0b1244137de23d84a3091a30d460f8df18cda49126f6c1430a95379e05984729bbf0ee48ff4dd98b7e4a526e9c1d1255237365f581eb17f5371e15f827c9b7b0ad40d34dab8b7e06b410081fb172e2fbc027806c9b4f304c9348bee9b3f00f401d8beb1b372f946cbc5bf25c136462b085651b0f17f41ff4d818abe158438b85489af716ac2b18565274a304c934862b17dd35de208842b183135c63a687049ad71bcc08d83409acf1d3c36f92ce9ac7437497746658cca1b8413f4d61833a066c1014d5da62a17aa6acc5ab1aa31b340f185ec842307dc1084d4d824604826a4c5a918e931663bf880918b203326a2c0550371347e3e6832a9a370cbc16682849a0b117c00383ce9a030b3419f4cff8d8e13ba67dc5ff0c5133c62ff862499db17f42014ce78d12184c2f34cdd843a16540e54cd98c121012667c5490aa604442874cc7865e0a2a661d1cb051132de3cb884518e930ae2e78c2a995f0b340e64ca98ba24d12652c5cf0bd9327e3cf876099330b341444c9187ba01741f54c8386e64d2a63fc03d1d0931e61c6838b276d1186055866708c131be3888c678b761a9203fc5fd0c51014e2dd93b28017065403f8053001531761df926508bd3166272845e98930e341c79338988b4afc4114c2b80a230aa61fc5cf186130de36685ec986319442f54c2b88660f32612c0fd0199305613491f8981f173c2f54bfd8cda48ea5f8c4b701b92f9e07f8bb897630aac0d34739806222d41df426d8b6a0aac047c03d17610206040826d0e72023a5eac77700dd2f460e7800d23492f2e2ca8628978b086c66182188e731ce40fe939c811f02040478bc50b5a16ac6454bc59b7a16e4652408f8102023c1364bc18b2a18825dac14101b12aa61c6838f01620a323f1c6450bd5064e2dd87110d39023e9d3808f17960f9a047c08f2752064a176c2ed1551064e1c7838b141a0c6c641408f8fc6023c0c98bb4977b128c93b4bb58e7e2ed43698cce977301440374bb58e7e1b5466e8980974b1b54513c6c9130127b601c80f903da4e220c9c7e3011e064c0348739a74e0f9a0c9c5bb274e1ce40c98bbd174a346c38982371b211ce62dd8bd1174a34dc38982371b3d064e4f6819303de2fc20c9ca27007a0eac2dd81930e7205b41c78391034e1e4c3cc87950ebe1fac41e83bf274a11ec36186a10d461c442cb865f0b3a19b40e787910a16013400b805b079a10141f88bc093db27b43898d8b046e34524f6cdbd274e36ac2dd8ba5177200bc4f64ba5871e1cfc1c8805b1796073c2cb8b9d8db21a7a4f6c5cf0b7607c40d38795107a17ac2f686450d861bf631081738b3a1a7a047c38d07162e940478c8b1a9a2f1414b8dc7276e362a047cba5071e0e2c0478c7f17aa320c5e58b9d006205cc65786630536321c37e86f50e2e327c24e83bf0fd221149e0868882e7023c5d28c7f17aa320c1c6838b02e630dc14c89ec82e716ec9d38c9117962e740288031194a173c0b9873f09ae2ed43888c9f09220efc3f2875f079e131c64c8bdb8cda02cc257923a976b4e9c6488bcb173a01440188ca50b9e2ff45da87e5095e1d7c64c84c7079d2f561c6838b052a0a3c65789eda76e321a047c38d07162f545f38297053a0a445f8808f0b762f6c1bc89ec97fb2ed423d83be976b0e3c1c886a50b2e073c006801901b927b601e93a71b2235ac5e58bb513da0efc23d847f0d4a19b46cb4bdb807a4e9c38987111b2235ac6cd8491077e27b45da8bcb83fe4e72047cbf1007a4e9c1c6838b1bce38dc6d38c6f1b0e173c5e581ff17b6014404783bf17fa0dec38b84911c592ff60a08e2d085630c25f8c1d1273a07441c7838b19b207ac0f88ba897cf2e946b3838d07162c04676822b276e35225eacba5053e34241118b0119d92f2e1c7838b06312f16645829f1a992ec695f81a6975b014407c806e974b0e341c7839117330a1c1428597172700640e74ad5907a17aa513d3a7071e0e442e485cf039e016c5de47e38fc6322c654842d17cd1f8e3f18dc1048e30224f6c02f116f014445ac7ed0eee01b23f1c7e3116a10b41178bf0916b34041168c2a8fc71f8c45a8dfd082a30aa45ac38d072220be304808b04411f8e21684130fc6022c60a47e3871a0e4410c42118c9a17aa047c38f07161fb43f387770f3620f403788230bda0c0c361831b1b0d020613693a7071a0e3c1c880810b1616942c6858f0b8a17042de81c9039e074402680170032016c110828d0fc60f040478caf1c7608bc682408f871a0e3c14683910442023c63f8ced045e358a047c38d071e0a340b9873f0332198c26b86d3247622d404782110902374a047c6c7071a0e4411085cf011e17b463c882f107522d63318ddf194a385c017829f098e120405581a71726117a438c02f053e208a417c5cf075a1d7c3c8882f0bee17d421884031bf91f8e5ed8bd5177a2f445ce8ba5175a17d41d685cf0d8e064c3318587a63a17b2162c5f50f21023e2e785ed10861e6c1c7838b005e48e441180ff053e023a108cddf192235446f3802f0cc60a7c363868b15aa208a0e3c5ad03de0aa445a41af80220f1a047c31b1a89020613693a702e6) (ReplayFast.packedGroup 6 0xa241a1441798ca315c3a08657008a13ec2af873d0ac206c420b86d508b22b846a18d0f0d922e045c34ae182ce47bc570864d1c7e36143648275168d2b8622c855f0ac22dfc2898b8488b338ac69a8e311afe19343648b88882f01140d891b925c206ac2d2858d0b1e17140e8820108b2105c7188cdb1b762f3c70a804f09161ce220bc1790e82098c2af85610aca0ffc20b8ae119f2144c9b54cf99bfe13e470e4ae196fe09ac57044179a42105c69f4c6580062f9262bc0031b3531060a4880718192e062898b808b0f196c31340038006364462b8cf91872340c00184fb18ca47e462085f5032e169c9f693e9094a31841d8858727df074490853eda1ba4fa62168c50a7bb129c6f84c65885e319267ccd03000647e49ee93e9046a33e2306c60d0bcd4fae0a0854ea7d310b468153e7a62a489a9eed3dd21ba12cc9f3842f1c614f9e86e84fb0d8e1cf49ee86d30e6e12cc38c84fb0e82195c2af856526aa382469486fb0c9a2e229eec4b721b9340e0018c6d18ae32b42b0856507fe16349704c578006315c8fc8d02a697007406b4d03848e08b46814c579b22000e9a582390006315c9a593dd1a42106c69f53dda57e08e49ee53e58162035a9efc2391a314b3e9678a4aa7b7171492753d18ac615849e8534b98ae4f6c9ef8dff195a01148d285c526954f8e38b854ea7bf000c62b92bf27be108420a8dee879b10cc1e653e1a62a0efa9efcd97191d4f6e9ed8c570006157c2b082410492344c0a0854aa7bb346420a8d20a73f1b1c9cf87e6a7b7000c62b84b3083610b46d953d9881a383a9ebc3df19254f5601f924901b94f4e2e8804f03ca06e29e8c9c113a6115c4e553cf8ac61594028804f279b37949348ce4a39305042af8561096a47229e5c5ff043d4f1e2548de6a76f17442e793a598ee49a46494e0d8cde12d46374ded8abe15842588e0d1bd9315e62b840f18b5161e2c284b118e619843638586a7131c54352400380064e922c2c5630aca17442e78c3d24d2314a001c00308321612682c6c70d9a36222c2c4251bdd15f62c2857d1a094dee2b185650ba2173c93bccc924d236b25b8d26907cd22e62b1856519d249a46f544598ac615846e94003a6f613ec6fa8e3100fa4edc001938909f638c42d4873d24ee385436986c727620ebc2af85630ac215945a984c71bba49a41ef8cdb179e065402781e50bda20ec420875d0eea116445c806e96a7158c2b08565139b2dc41f78b52800711ec9d88001000600dc0158dbb179e49dc1ef8e151bba198426389cca76f37d49db93892783011c93753b7883638aa9d9c2391a694ec62b185650ba2173c9d4ccdb24d237729bdd3a5100e4dec9c4841926f74dec6fa53a598ca106462b446189f211829cfc83d0bcd4e2620a8dbaa6f710ac6d9536781620a2a9a5c4151b894c763fa8d64a5df0b343fa52e384024a5296fc5c325a9331e3378cc6a5ab01048d252cfa2fe157c2b18b6109c62da28bfc55f0ac638d627693669bdb157c0b3816f0ac2201c6f64e0d8e2a15221e6c0550baa0f32614c6611c3e473227dce0d1852103c21384fa9bf713b45a9481b88e6491400c8597240d199608f917e89f738d46fd400b8cc61e042da83ab0542207c053868d0d1605fc083866504fe09f428f84fb06b2039440d88210f7e1f4c3b582cb00164b525f0c55f0ac615842728be0a59b017490352c9895637c25e5c58b17954afe2de92829b03157c0b3816f0ac2152c6c08142a4ef12b46f3527380924692910c5630ac2159420083ff003a167423c5203802e39ca8fcc5610aca022c3048406a3931c542a6519b8cde0a2a71acd911c6945fe37a854ea1bb15842b2840107fe003c2c683c6948311445204e3b8ac615846ef4e3785c60c6a716cae90e3138961d3831a9c3f49cc3464a5f8a36297a5cec66f173938468f7919a9c0f024c9714dcda426032a6d5c80f0fcd094e049862f04a5367e2af85630aca272422589ae9aef1b8c9bd91e4916f4b3438041498ac6159461485ab1b56367c6e68e111aee1b0c3668c031c3e0efc3f287ed0f3a1e6c7128beb034e381c0a48b97116e304c9348bef19520afc18e41498b7600fc0a48c01052e301c38992150b3a18a20a4c5bb02ce05bc058866f269a035c90a84b50291381e5f587e7107a30a43668c030b7638b40ff8bfb17de088c11b85d117ea301c2f585ff0e26381a716c5630aca2e5c1029269116e304a712c5bb25c1387e01e803117d62e5c6bdc201240535de6d58e111b3e373461485ab07561cf46bd88410fd60efc430803d172e2fac6c88dd91aee080461186d90e2212d43504e1188f611fc6f38c1e9b9b30a40e892031b99367e6148c35092e1b1c6cf4e0b8ac6158432f8661183e374e05984789b3f16ac6e98d7b10821fac6cf83be9b5730a42d5873d17ca00ec24c83bf0fce20f46d58c350da61b1c6bd81d113020ad49548bea9b572f9461484991b561b0c01d85ab077e1f9c41e8dd31af5381e32286229b572f9401d85ab09320efc3f3883d0fda1e041dd8dab1af607444c08e07180e4854954866f17d60a746004dab97ca00ec2d58499077e1fb43bb878107761b346018be51c16387c7038c07242a19bc600829d17d64aa40e88daa9c0f2f947088e069c3f157c2b180cd09da385e2728b149c232f942b18561055e0a645f58c010cde)) (q (ReplayFast.packedGroup 6 0x4d323d9d2cd188210542168dcf1b2237922f1c3f115ee38ec69f8583198200e40f785ad034e1e643bf85858152120c6124569891e1a2a1f8d2cd199a016c055874102f205d439e819904f2161466082df039a073c0e881fd192646242d6829123f2373c1d785e3117215a40538039034e1e4c3cc877f0f6634fc33383f08f6737c423d8c248ad347e46e78ccd03fa324c68e855f0ac615846328b7f1a7e1ecc8e48ddd09f22c5c2b48b128f6708dc6c945e399821cf433e8ba48b0b4b346668c57188a1614649858111720a846668581117216a46668663168e1ec44278c748b0b311401c829d0156374468e84f58b5a07ac2f992dd034d02ae2e485d10b9e13d468192cd015631122c1d2cd0b0902ae2e885cf09ea340c05585c9199a12ec5f281fd252a16042c788b9055a0acc1508cc11bae2bda25dc29d05522bdc25d8cc08b0307f49d044f58b9e172465e84f503a207c40fb85e317ca16049038d1c8b03105c05e92110ac61cf42b0800d003246cc2c785c308f21b4c25f89c289eb02ac2e785d10b9213d457b8581199a481c0068da705420a7445c81b117c916062e885cf09ea2bdc2c08cc10156160c5f2829d19cd160e2b2856324d201a40fd921107cd1606055829105261eca27accbd00d2173c2e885c90abe158c39e85610aca160466086d901fe35fc3668a4b117219bc2c1926907ce12c427a93b08b0705d439e8ccd05c2481c00c82888b0302ac2e785d10e82157c39e8da701f6160445c86d30d8e0ad45028be503f6196c9a88cd28b03369c2e885cf1c7634fc05480fb197a02ac2e4866f0b020abc5f28345005a02f40b3816f1882050c09289e5019607ec3bd8ccd0ee2343a2c0c5d10b9e38ec69f8da7015203ec01685810b0617242b185651bae49a49038d0f198a013400c876f18821d74145807b065e32d26ebc74102f233346c982cd05120a1c00c832f2312073a6d3c5cf0ba2311257bc5630aca2bda6bfc0ab05560ab43d94cf983f648425dfc1f1034d2e8e45c8df11a7d2d1e15f82cd1aa6029c13e4b0b80760efc3f287b1014e09f41658a20918715dc2bf927b077e178c96047b3882e2f922c2cccd097707fc02d8cae815717442e780ab19f222e2055ccbd1186173c2e885770afe17242b18561015634fc1dc91ff16fe37c4255866d0b0a4dec23c803b014200641df8a21240e1f9407d8ccd177e354c3d88da6815732f446185cf0ba215fc2e4855f0ac612ec2e080ab168e2f943d98c65096e2c3c2718b0a8f672e144c0855f015200e407d8d0307be333462b82bf059a0c446a9827d1afe1ecc3bf8809019e117c08f84e3161e1a5c1bf4b47882e01248d981fb01f608045d140ab8976170465e88c30b9e17442e480ab1a062d1c5f28417009246cc0fd80a9005a074466680cd1a1e371e3b8877a968f17442e78d03197a15dc01781f1034e1e643bf877500de001c5a340ab9186173c2e8857f0b920f7c6668c5703fe016c65782bf2422354c5f280ab04fa1ecc3bf8b47968e00e40664da79b8e315a6bfc0fb1a060f7c6c98243188112ee65e85770afe4dec6bf84bb096a1614054803b14420efc3f287ed10061e0422f80cf09ca047c6d34dbb9b2649a46624da78abe15844c086970a9d12ee6bf84550b9e174425d8d9b817a31126bfd37b197a173c2e88c450aee15fc2af80a9007628841df87e51006117c2718b0e997b173c2e88d7f197a22e26bfc5cf0ba21204249849b1a7e4ec49e38c64997b11ec2e785d11be234fc2418c449187173c2e888c3188b000c6204a57807a3112461c5d10b9e3304366873d0db2158c2b0856501fa230c52b80a9014e34fc8ff8af79aa649a465e4a578b9e174466080fd0e7a1b64366855f14ba158c52984db0ac2295c2bb857f14424dec28993b11bda310445c803315ee31d269fc5630aca335c9348dd69a1f481c026806e9a07158c2b28bbf24d22e8a67cc67d0e7a4f12660c5630aca35cc9348cc090e307c44384ce7800613ec2e885cf1883158c2b28da68df7000c27d85630aca1bec2e885cf1b4d1bee5708003186a319437d82cd0d4e165c6208c5783fe491a620c5650ac649a41f44c318f3a1dba45dc1d903e22e8a37dcbf51c762b84632800309f6157c39e8561183e1bec7058bef090e076436986c711752fee2ce858f0c512fd620b8beb80062faa5f2c5630aca4eda5c4c73d0db2485237dcc6500061bec6114569898e15a46e84b87970e0a441518d4a970f35b414b8d46970b157c2b18b819702385c50a4b8189c213b450943f187e21e425bfc4af1bcd05260a48c0c968f201c6324ae198ca000c62043f3859a0a1a1f8c5610aca0fcc1f88b068be716b40f58c308afb20ec2f34417882e000c27d873d17ca1bec61785a70be6304c5748c351c162b8436986c70afa19345fd4ae195d230d427d85f318264f1c60f85630e7a1b4c36384c709022d822f9c6fb185e4f1c60f84fb0e82158c2b2926917de17cc5fd86570c9a4f422f9c5d10b4e4f1c60f83b108f612d461a86c71c1617cc41d88ff909e339a2f9c5d1032a169c3c882c50be62fd48fc8c188afb173c9e38c1f0762158c23d84c70bce23fc41d875f100615f43c846fb82924afc60642c5832e169c16244178e6e315c6328e2d082d06de2e8824f058206da20bcc6518ae000c20b8c23185e1bec5748c3488b3) (ReplayFast.packedGroup 6 0x8f47614e319d6a09048154e038b1a162c7014e2d92ae0db44944a67957a0db45334e17808a06aa45ac04f1169382e705823f047a3d1a705cf1f048244fa701c2590396005c10e4dff8e6a0cf419f8259010e08726f9c25904350a362c7858b059a32bc00c828c888f0184223424b84d2092a6f8c7350cb5071604c81c49bcf068497b4ddd8c0210120dbc1df036d230e01e88c294af16ac52b42118b4e08426ebc51522d1325601c8c949b9f4dcc9b64dbb8e964d9243bd39d10ed36b624b8cd2975b286c5d64bbf8b5a2efa6d3c5ab24f9366e1c691d49ab317446ac46ad87121ab263ac09325d1042608492bc80a7129c02940ef81de31d25b2c47b16c932a60f28ca89b030d649c14d7f831a4c2a69fc18325ad21861d588609a3b02f420b4d0f895e4eaa670c56123410fc61f88ce099fb08dc111908a99cf099c4424ce586fe336e0878342969f123c5a74cd79cc2079c0fa8e6499ab12641df4cd38b6a0efa668c4ff080933360228bb499931afc99b4cc58d560b22660c539251120ae2b6882b087132f6088850a99731cec39a867b13ed32de0b48161028932d6300840698eb070c1704c5d83e607e49bb4c458ba206e2620cc41053a0ad48844c419f860a7c7cd4c299852442c15a8f9c98530a7c14e8fce984b06040c2890a97df155c2ad8b74945b2fbc6128af9018228b2612c0c90186283a5f7c9eb14ee03145434be5830e276a5d6d18f14ba463c26f8b74857709ec15d4ba58c12022c29f8404974718e42d14b898e6a1e8a1c1c75b07052dfe39a871896cb120c24d84991b9637c46db4b53830604ba5a7c039056a30a25a3ce0323f2341a589c1fb25512bde15a82a1190116262c492c915ee2c4c6f68e1496272bdc1308589098e37b46cf8e0895ef09842c4855f0ac6059c0b785610a222bdc2638807028a2a64294851d16dd2a662af85630ac22a642898a9a95ef16249648c1f084a3812513c03d18b927b69f383be91f32b042708ac290e319bc34f481b865e0b7a3a2c74519020abc6a54745853a0a646444599801e46921f8c3f10b130984239c3c907c10fc65f7858919a20fc42398cda87e3000c05e858919a2098439e874519ca37b46c086d307e216623a2c589083633422ccc4a50b322d4a2c4c261075a02ac8fc8cb5032e2fbc00181af0e8a364467285a70bea206c86e84b1094a33a466b80a9098e19842c4845e903736446728bef085a33223a2ccdb17de10946694599898e335a239c40b19a50fc63638ce8835f06bc1f884990936372a1f8c483035e11ec6f884991b6d06be0d7847b0b1e49142de90dd09060fc20d7c47b035e010c93790dd0936120c1f88df11c064f6471f43f19be638142068e1c835f11ec13085630ac20fc42cc8745035e11ca3a2c7451792123c6f68bde8e8b02f472a8745090632723a2c051015616b40f880fb177248e43b7875f09ba0f3a37dc7ef0f31166623d85991be2125424d8e308b3312542418e148b0700b45d643f188f6493a130c2610b561d142d283f124e613d2130c3f109ea09841fac049235109862c185650ac649a43a283f504c216621facd911882105466842618aca158c2c192690e8a0eac1fa847b04c2340c43087e7107a02ac1088cb887eb0fc427a93db07ea160e13083e687eb0fc427a826107ea01241f543f587e213d41fa88b90b8609841e383ea87eb160c69f83f109ea105c24785831a7e15942b1926904c2340c1fa81f71971160e2b1856110350fd61d886c7076a160c33e85650ac649a439e86d3015617b42b28b4f0ac22d9447c82611a0602ac41d88410f221fac1fa886119a243743a244f58ac615949d243f187e222e427a82611a0600bc2d6823b0b3227b45df8871056a0aac57b86fb198127b61f888b904c2340c0f885ad01561e5441e91b08b33158c2b293cc89eb158c2b28d1d24d232e21f8cc4507e2098468181f10b323354660802f0b5a158c2b280fb192a4ebc57b82af0cde13d49348cb90472310227ac4f5199a34741668287065e088c67e47b386e61c723a2c5630aca49da2ccc0a9014e1ecc69f867915ed13d62b185651b7512ee0f885ad0552335400389ec87e311ec24d8483174509862cc8dd10b3209846c98d1d199a12ec2c08237192509866228599097633342c08c931a3a016c1f885970e8a05e401c84f5053a0aa457b8cc1059a07fc143832f04c113d605584f48f67158c2b080a1015211e469f45998ac615949348cd30b32194465c45998aca158c93487b318ee0f7c664859918ca12642d5803b077e1f9c41e83f10b1602ac2f581d125291ece2b2856324d20f7c664859918ca12642d5803b077e1f9c41e8cd3015617cc65c45998aca158c9348cd307be332425d80bd15c2107c67244bb87e216642b1873d0aca22e42d48583097649a41ef86d319921b1c24b92cf1b3622e424b85830ac6158463284bf007647fc93d82a115ed160e2b185610cc2198c69f91ff15ed12ee62284bb192622e415a80390b5234740f58cb7034d12ee66683f10b1607f494a43f18e7a4b3466683f115ee160c66084bb1926105c2c088b90daa178e1568a2689770fc457b858319824b3466685e309760aac1518c651172364c3378b1323922e246d68ddd085237922f1c3f115ee160c66092cd0e7a1ecc6d685e318ca2c4c5d288b896271cf42e084b70db2)))) (q (q (q (ReplayFast.packedGroup 6 0x4ce05b8330826304c40a78132857b1a0c3a587890f162174436922d0e0a1cac15e4e0381d649f40e9823b232e08e47018ed2a4fb254c93dc1a3047608e46e792418ca23d1a8ffcea50c9a3a9a8fbc23704763e6e11c8f2696f3219437f45918a5634fc9208dba859714ac69f91f702650af632686ce81df09cc49440eb81de0af41658f9b01d647bc0b085911fe22b6e101881b8b1a162c39d805b04b237cc40d81ce8b2347bc0b092250e76170c0fe86d505c23b0c2c84a61970629842718b788b231cec36a927d0bd24d42075c0ef057a0b2c7cd80eb1fe22b6c4d340eb8e76170c36a81fd0082269c83080eb16864af2075c5910b1e1cec42482e123fe03ac16e4b43a4f62d0c4bf52bd8e761b548c585e913bd49f67878241224d49ee13a9109130a0bac4b9527784ea267a901c9df221309d44d44f9b85960af44339225238a49f439d8dcf15a607d45018acd09da1b6456845e9a52a4da436382411e25076e0fa81db1fc10b2e15e80ef24ee47bc0b082cb04121cec10585c30daa17a48428f9b124625fc18189de9f3709ac76181bd12da2564181890e9d873b0c7cd891105d6244a7cdc2f7060625c2761c98d13020ba449245e98b1a162c3a1873b04b2480c6f942cba4ee25ac12685a51f3647047f88dcf24fa07cc701910927a617443ce883b0bd2255436491910b8217ac32682ca8bd347bc0c585a50e761b0c36a86990bd2036c7614ab195a20c0c5585203865e480c10e4b4396860b9c4c54b4396860bac5905085a4f63c541139084a52b3c5c1209130a4fb4dc480e527b848208a476d527790ce269c10482591f363fc2939c92b121e03044ac4b299652260457782f7142d2ca6594830305d6287a594cb2905d22982927c273129946c64a9894b089e25424d3c9a704ea09ac4af518ba316449c32691249fe3493c7f8513584260de26d0c4ed13b10af615e8ad915a61cec6e792471b4217048c886d30d8e277a884cfe304823aaa761c27324e6251448680c1125125ae4b5826b04e6250a433d1b110ce09d44a44da19b4240cc5b6c4211d852b6610091c49573119c0134aa5957209d41358273154929265248a6116da13a45c14ab995b22ae41348aa69ccb01940e54e5b9cb6077c73242cb8d8a40ca15ec0ef1f362b4c172834524ee08140d99109061e0c544bf89231316277c16587bd0f6e44d44e083c10b8e19f415e84ed018227648f1893ca2133e6c0779277040a2b4c4d381bd24f60c6c39d86d30d2a1a644bf892313c20dfc4e080c50c36442293dcf9b15a6269c3208e71248d49de569896b0c8226d48d8857513b2112c92352739ec219347b14ff19fe2089c761524f848208a47565247a076090475e4e71936a112c4ec4b678e6a39c2524cb6714b6139c5244b6789da13ac5b35245963613b450b506182d6418412e496b92a6099c4b5433186620a2a8ffd1ff02e24cfa8ffc7430e821cec0bd933d05c5269e4d3826912d547564ec89df237313b44914ad984e2099c56c51b190ce254a8d4c9d70c2e02441f78f3ea3431f544ea518f8faa25ea8b4c91112fa45562768980a277245c27689a49f83185c0488ea69f7f3efc328864f1f993efe7e0864d1f7d44d606286850579442e39d86d881d703ac145510385423f5a3f7c7a10fde476a569cad30c9e440a569cad3208144267b181412511440e3269038a11713948ed5061866a021c9625045866a087a817c7430e820a241438331016a05ea815c14101b53f3e1b8828a9f3b17442f54f9b8b8a0faa746d23500d939c62a0871895ab1cec369428d83ee39c2077c0ef051a08fc81485c5047e44d420f913c9547193c8b9428d81de451411e8f4c81df2b54077828d15452b6e12c820295471cec36a864d07462a8c56d8e8d05fa0bec5304e8d93020c2450b4adb96862bf41818a34954708fc1208f0881df2b5414683a30e761b54077902b203a411411281f5072a1b247f88abb1686080c12c8ada81df1cd438d83a301de2a8c13a897306d226aa077c73b0daa0e8c2c8858f0e6a452488986c903ea3a340d48981052a0ab48818fb101624d9c14480ef004e045c1a0821315cf2b6c5a1826915cd2b6e13a826b15b53a3656882751575382e12c8642851b38c414685c51c1538b678e84131e31382e11f82411e32107c7054da1883e109c75b4c31a05e10b475e4b1d84020faa146c28d15ab170c718428d851a1cd438d8e3103f6080456a4abd957a44da56ac5c503a22b54551865104d6455474686c520d12b562e29137227e10847934ad38ca240ea55ecf27082a44ea146c28d1c611b16018804f27a630c4036428d8b8a1b14146823f083e109c78c428d8d8a194439a85c30e362a8c3288e170b8617142d2913722923ec401d84a3051a0efc83187e70ba2077c56a46c58d8a08fc362864d0e6a170c38d8241157a077c8308e0304652af630d8ad28d8b1cd42e1871b227e1b141398aa28d8b2a8c13a8e2d24ea2af41b48aaa851b171489b8e171f6200ec2d285c32292128c1df87e9108a1f943d88da31b4218b40d98b1d051a440c33182a1014e1b126ffc03b0946198c8f34b0b907a1b1c2f846c5a3ce09fc13e868d0d8a1aac58586e126652c762c7858d0e6a380c6ff8341059a02dc1444aa395460da41b1836d14f649d457e4aa3963a0d9c1ad8aa324ea2d12718ce31047e) (ReplayFast.packedGroup 6 0x2f944ed813124ea4674906834513324aac4f1413193b624945f2893f01220d9c0608529059604c44f187850f0e187c57283710f96209c4cc856d041e0414391832c8ea715d43a9492f925e29c604880c126d91d4e4ad8389128603ac31a87350c5a3b6448c89210aba1d4c5a9890b233a48340c58915124e47bc9a486e1061e2194538883496a71d4c0c1809106ce14a42b68825104e1fe43c38853086e31d40988b5326920fb448f80c90206249c286853b12353b664a180eb0c6a3b6493a920d03160d148f7830f09da26cc4c489dd0aba1aac3a4861b16f13b66181895b128603ac31b858d0e763b6418783a323de058416f908522770cbc10d50859fd216fc8424ed98c6e163c2c684ed12762624048836701824e0c4ee861f15ca0dc410d8287132a083c13d8ed89d531aac9cc4a718d56244a4adc0eb0c6e18d44b0855d121e250c3168959275e4784912920f12b60c541a2838712da1aac538919d241a2574754896e94e303ac4a18637121e4ebc8f0913b244a0c544b6856714e2256289dc0eb0c6e25642c78091227624aa9d7c63712d213b44a4896ca74b15646bb4ea98dc21d24341861b1d5129c6075863715b629c2572c7351d3a1c7c38d84b501b529c6572857514e12b9606093830aea2b929c1c3670e921a0c9b6c61b0a6604c443787048597030416553498ea60da430d86830a4e1c12922c2e5041544ee8ce828724ea19749c085bb0b7e050462049498e76252256dc61f0cb9252618a86d8928703ac31b8adb04e3250c138826712bd250e4a18269129140be07982e295b703ac56d865c9fcb1a5436942cb86d60b2a56dc0eb0c6e2b6c782c94504ce256256dc58b01d618dc2de8adb0c3e16fc2dd873b1e0a3f9413386d312d93f9656a89549e0b3c140d2826712de1a0c82181df1fc93c16588857512a12c46276890c95b74ab473283e48a3f0dc431340eb8a3e248c13580eb0b7644ec588936d0a3e16fc492890f0c824e9456d89130d5624642ae89110c16163c490844f248a0d148178927241a0dc438b890b122a0a1c294809104f63c12817c7510c5a1a0c2c8890b233a40bc48a524592322484227927512160d9c0488f1e8b230d9c2c84ea9a4ae1bfa588c51f152b09cc48645918d06164253dcb11152a29ea588c0c101862c4265dc685018a32ea54ac0c5152932ee7b282391d512b6e99e920e8a3f03ac313913b0a3e483c99b80ea8a3f44ec07585bb0a3e25ac9b693b68a3f147c4ec80eb0b761cec36993c50a3f44ec07585bb248a4db48b480eb0b7644ec320924526da4e0c3058adb074e0d1465d89b313b626242ae87510d562de428f524184723d3a5bcc62d233a48344ca89dd0dc24e643418b788a3f32ec07585bb227649149b689db136615749c1898915b647bc17283a70b7a1d0c3a0862d0e7624ec0bf80c1024613ac4df82bd13a2118c9a484bf02e246f401f9240857b1aac3a88345020e35dc4ca837113ba147c15e812ca05f1b849cc8b78997744ec07585bb248a4db465d84ed26a932ee075913b26664e0c07585bb227649149b68adb074e061c2df858f0e861d049d78171205e490403b91bd18812b6e07585bb227649149b693cd1366276c2ae875101d616ec89d936d13b64e0c4c486ab031624ec1b3816102be16fc39a862d0e76048c27584d5137e053423189d11aee265419f8343073e2b6c65d4d77870e35da9e6d13b031605840be80eb0b7649149b68451275f1d5c39d84ed127e03041b3812109d213544e1846313aa145c0838831906215b2922c0eb0b761cec3699244a70744ec07585bb27064ebc9dbd3b727554f1627689dea76f4dac276933ea76309ac4ac53af81d616ec89d93830b7e4e9492293ab9b42277a9d2c30f273b06f410153838e764dee18886d49fe73fcc1138ec4a48b404c13984ed12a1404e13989549ec349144c04c29988219446148f612026410a620cc41207a3d7c15090109593138c5644fe99fd23acc1118eda9fd308e41138fe8a6ef0174222501385420ad4809536d8e760c5436a536b84d625b29b2c26b12b54cfe1358968a67b189c99bc71727014cce9068626a61713b4566513ba276248c07585bb0e761b4c89d80eb13be3684275927713814bde2a084c2a27709d489d5277a5ba189a89dc0eb0b761cec3698917221244ec075862709d64b7493b52e98636080a96ec5410add4b5e0768476a27703ac2dd873b22761b4c884513b84ea44ea745c4ed122d398e74581f703d6398a967c16905c54b260728cc4a5831434283811524753a2e81c81e91d153d866148f60a57b14dc286527d840a06f418d820aa48303ac916c5bd07d547de0608130a22f173c45e40eb8b2603aa79bce8d181d3c368dd80f49c071d0c3a0873b05c60ce40bd4d458a5a1c1240dd1171e2a3c2c2098f0c866306f418d41138236044c23b40eb9c0603ac0d1919723ee32ec1988203103609640b08643a3de269a198c23b0472074493d91f70346373c8cb8cbb00ee16342d2858b0e861d040ff8ed30ba217ac41d88410f3a1fac198824d0c86269c10d821d12460e7c8ce809712fe46f449e80c11d4d0cc68fb823904760cc40028f3707be3ccc1df847b092212647a5902b1d4d32ee2c6858b040a082c12c89a7043a0c3c65d486d81e60b8242ed2411e991e2639a874b86e61c7a198c5d51a89)) (q (ReplayFast.packedGroup 6 0x40ac49f93af1f81063e49f8981018219044db8637278a278c30a818f270214d48d0418f93c626044e180db0d4239ba00ac015031e18dc071812323c616420c7c18f0c6e00544bf418f802a038c31b82bd0246063c2b8859189d627021c3c23b04723a9a15ec01501c618dc091920f068a27843a4868314e224f2091c63713b104262a09380804b030c556401581c616449798025002a007c0cd88a311221fec15e40258b224bcc3a880e30c8218b4012919d0246478c2759381130e264c4d685110a720e1c3558108824749d41a2920d0ea226cc4c4897d13ba1574355861516f100962c892f31d86038c320802502460af61c386ab241e0d1431b87510c76190431684eb27024cf42888827057a24b449989351282157429a86170d0624e438286df24ad209e288818f0ae20dc429b89ad1326042608489bc857b0af44ba898312ee14d48c742bd81820af429a83ff004246a44dc40218ea2008215ec9c501b61a8430a86831fa1048e9078345031e048c2b884eb130d048e4b88751131e1a0c49740258ea218b439d89b3131225f449d855d02fe03041b384eb024626fc23284d502d205841d382bd13a245b429d89dd00431a0c53840158c6e03ac91180150042469401287fb8c6e18ec8ce9333043e2b92012c01501d6223c012888301ae03049d7809123fd164613980e30c6e03ac443888512a2488c912831d04e613ac272924f19ae253a2b5c4e114a110e68478232886b09644244153a6e24dba071c63701c6277c0a980e381c621fc39d8435221247bc0b089250ace13a44e193ed024110d613a80e310fe190439a862d086a13b448b8913123247bc1d1844f02be062c4858911068a1aac3ab85570b22249c1b889151aee139c48f891b08d214ec2854435a8164bcca0340e38c6e038c4ef80e302a718dc8dc40e3a81221fc2b386370c821cd4316873b0eae038c8849355124a26dc4c69169030e048427489c308ca465c26a83c902d205841d381530ada14448b689d526fe145c4f1920d127d054e1a28825104e1f2c3fc8853086a0fb428789d523ca4d644cc837113c5038e13a8e8b0eae5024172887f0c8218b439d84ed1222244c48c844f09ce138448d891d08ca465c26a83c901c605a40b083a7068a20a4a068153030615ac21c890b0ff6483442989270d0636eaa06c56d0a2245b448f937f0a2e249c906890a90531cd4316873b105220943df87f9198a10d413c827b07da19ec48a850f0cfa1a4c8ce891f124e4cd44855409a81218dc979920328124bcc31b91b9281709d474554098c6e501c491863709da4ffaa03c63727fe13b454a487f81d622b491188b109da21fa456c8ad115d50164548275112922b6276887c912f22b413a8896a807058c18e91eea687067c0ce81a1268550064a2827312fd03be077893ca7ff404c4ef495793c209cc4ab524fa49e2702648cc9107c14ff638986a4a7f71ffc3ef53f388da19ea40cc0eb0c624fca084c55d02121b8c40c4f6d849e3db29fcc16109a94fde29d916ca7eb04b40958425083210da9f9c6290cb94fc608b821ca7db119426a53e9a5720f248cb53d982be0e9a9e8c1cf04114f3634b86d2a78b17e431153b7833a068416e5323a2a2472a41bc3bb07cd206640c88369b0336041ac810526454ebe2fc8624974718f45d14fc79f8e11fc7dc4b67a7262d9a9c1c57106fd4db60de80f3239619e41715349837a0c4c104534187720ed4268532583420ee433c85a2a5e70c3c99292d7837a2122955c283067d47de13c867aa3d319b435151e18e2a1a828cbc46509a1335e23291ca83e7335c0f98e60a10b2554133896ca0cf0bec4c04ff186e61c6a7f2c4d725ae13427f0c08304393f7e08492f318e93cf6287816909b129a60628a689db31a043418a1090df21bc0964ea98d0e2602737c6871fa13516754886497cb1b841944adb86c60c2442f4a578b761b4a4d1c09123ed250e3df82c88ea707ac0e98e6e865b0cb481c81d320cd0cb60f581df1fbd04c60fb81dd03d23f82075c32d01d618dc09882690ea625b2098c32d01d604c43a989a8865b03ac31b832d128609a456d896e92870cb4075813115b626aa196c0eb0c6e04c43c38943065a1d2407581d10c6e197430589a3030a09a4184836307321f644298a5712c6478c495856f0a6614d49a0896694af1d243408d44934703ac32e85bd0b7e18d42c6899d17ca35c423d91e3126215bc048853513460ffc1f78ebb1e7a295c7954d7189d6267a5f2c74906d21a0c538921912612b968cb8ff08ea72b542dd865c865b03ac31b832d0ea609a44ac4753826225cc196c13101d618d431b8949065a256c134875292b7112c4ce432d8c6e25243c3873b12b609a4276832d12da3f944b7495b830e1cec4ad89ab09da3f944d4495b8e760da43a6861b0a4e15b44138853269235c44d4867d0da525264d2826912d11e1e4878269122d0cb63ad81850a4e47a49af42cb8a7e4a9a098c0eb128604c432e860b0c3e25242ba863526ba0b2c4ba844b12f90b2e31a82cb24ea062c1a291ef061e0cb43a48787136613b448c47878aba112c4c486ab16f11d4e4b0844b12d10b2e1658367065a1d243418a711232112c490432d9372112c4ee42cb9276112c49941319286252409889810aea04c448884ed12f904c607589431292256c3a98575124a) (ReplayFast.packedGroup 6 0x3b1a59bd26b19d92bc62de93ae95c701549004753849e1b12098c1310ea6396a56fc0a9091a288256ec5d903952b6e2e88ab983b222f2362c1e50d892aae331868c952b434c24d8f86951b2a5473f8a8d1cbd2a5654a92291fa92a560f881d720a52a3e73f81ef1cbd2a360f881d91cd12a2e330868c950b09643824a71887647c2530c03b0946479a4a5c6791295069e2d981a694a3491c11d8f470472491a522d001048e3bd23fdca450ff5291e206841f218d29168bd907b0456401a50dd073046a430a0c3c23122fa41ea0c2c185030d1fee83990c3045e3fe20c3c1870ff50e763ac839c94171d643294a0996c2138c52542679c6a286c1338a4693df496c9f8923c830b061c0c2818113dd266605c84be90df1b84082870390de1c0a41cc45116b91f4e2dd88708f8726646624385870a1aac175827b10721f0c3e989db998a055e0ab832a93ab14ec38c486395e24534431842f0856453a4e5c0550375268e29892a09333347c3de498f8a821c724c6c35106a62a3a4b8c781108525b618783a292d30abc7e14967830a05fc4984965a24a1b1c894495f87a233224acc4e51161252e05c8476929325244a589a90606245a4a5c2fb05fa24924a4c98112e60c24488482b8e9a20aa49fc6830d0a2712497c15f0ae509be4ac897f04de25ca458c965134209bc4e548a59246245c137890e912f02cc25c488fa3de058417048298a0e04723eac7350e763cf23e8c5bb0c411d0e10081fd05c115ae53087430ad6296a3a1c4ed09ca2dca051c0a302421d0c2b588288147028c3a1882909c228bc1378a088e8713b4272874281471f5405184e30fa1222e2eb83dc910f44fc326913c910719bc14441878312060c0c389ea8443180c11040678036005c00681c32346019a43fd1151f420a8487e4849941e27ac1b58a389053296c519826f1415209e9a0937490330d1c1ae835f15091fee519817f15151f4656f826f167d1d0e3e88adc8c2f1d0c39a87410c2d1fe630084028fab2e0c5a0826f15c51f465b9826f16791e1633792168eab252c2258950813f0034007809e8e0b180c10e4687810e05ea30bd243039d099e2708a44831f18c4314412b87722ae2084c3031555008667e9027044a3fb200ac01500421e1c095826b124a248c0c7920d1222242c1338921241e0dc448a812302120244107891b01b6032474b4267a41a242c31a89190e6a112c5a9418f825600841358819124504ae00a890f00430054010812b04ce063c40c89de84cf20644d3412b8c2e00541338591134e03ac4af812b09da2522095c309030a1d54444888b13ee25641ad83990fbe1e2c0959299125504ae0608091134604ac288851d0a5e040c4b3916d12c5185e00a82670b2209a427689a525ba35c22c8c96d04d226a2133c015031e26044b680eb031e22bc01089df116227dc133920d127e0d9c31a89b713b618b439d935d09d2270c29489a30f0a04843fc93e884cf00840c789df241e4cdc32e418f8aea1a1c31a86310b22063c00a84ed13661574049897d241a24ec0bf826712a20e2418180c106ce185c1b88123132a083c0828705061e2624072827b02ba1f44193470581d63dcc9708fe88c2f483449d836701820e2439a83a3074e0c3c0af89890c2e048c4ca820f04f63dd499c907e8c2f2624072830302fe0d0491e821d011609e40a6850f259227443e0810702b91646343818f09da099c4a886351366157407588a5114627dc4ee87490c5a25f418183690d0616444c486ab0c2e2de48ce823b132a09ec9cc87b50571185e4be868306d21d24538893a8b230c3c2c886168d0f13b401089d88c2f47bc1d1818b06f9164639d830f050647bc0b082de831f0054276896880430054010412f84523b8a091c603043500861358645134e4dac276933f004213ac9c0854112c500861358645134e13b499f93b1241e0d144b784eb2702258c2a180211255038e3019312802b18dc071892301c6005413a891681c718dc0c7801513be048c071812f13b10af600b8099258904be31b9405112e03ac30b86370b21048e09180eb0c6e4f140c789df057a27840c28adb0fbe1e2c1b184eb1382478c49e8533012204bc30d81071e9614d44e942bd8c6e00540c780eb02464f1415e8b4523c62a341b680910c360dfc79342bd8c6e063c00a89df09d62cda091c18f01c6048a0c7c18f04ea0054071863701d6225ca0289a5057a185e9d78b668ae303ac9d7418f831e09d400a80e3134a478c15ec01504ea35c4884418f81d618dc9e28275002a1cec8848867112e50144d58931244618541b6897306fe0c0c88984e506364db44d04015831e00540718571057a478c49045718c6e248a15ec18f24ea0d148ce920d002a19043168a95124a2464493891525e61d442ae86151db21b844898d450dfd063e00a863712460054071864101d618b454a8925124224649798751241e157448983450d5624440c78371122a35dc48f85372701063e3208919121618dc9e289270c2a063c9c085350faa247a0c7c9251222249c341890b1236036c35080c91fa1005631b8015031e277a07ac05901e9063e0718015031e26040758637241a4f148ce89db2026278c4cc92f30c2a263413d91e313861a840628687221a4ce47e8418f802a038c31b80eb13b624fc9078345130203040c793810a82))) (q (q (ReplayFast.packedGroup 6 0x155c363849309de20343af8cb31bc619c41ef8bd68ce32f742ad855710aa38a424986c709de038c406880308b6386c2be88170f361d7c6598de30ce212b4635877701f630cc65593ef00e119c61e393db07be00a40238cab17ae19c4635485581c615f45ee855b0aae4a0c63586c7093613bc40688170ebe200c3cd8cb3194e378c1e393db07be00a46558bd70ce307c415a882281c7345c2108d1701c630b232fc45b100a203c58540e397ba16a42be8421083a10242aa8c17171a30842fe86250c521bd438b870d180a36ac6c6865f0e8e18dc0718bf9044a2fca32fc65f0ce219cc60e8bff09160a6c22d868d1013202442a4dab971a15542ad85570c661d1c2ed86bb1b561124042840519a214dc29d8c1d09162d7a6d5c55d0ab6155c1ff853716a136361db8ab50b462fcc0cd822b17d1345e2be8dc31816345c20784251b6236e42fe86290e2e08f46c644538aba155c32884529a7b15742ac855b0aae2dbc1e88b56991b165431248c38aba156c2ab91c716a115f66468bdd0afa230a67fc813107d2c2e2ad855719fd15f62de857d0c96194469e457d8afa16f42e285a51616109c2118be9034e308415882b5180a05045f14b0b995630b411c8d3c8afb16f42e2857d1956109c5f4457d8b7a16946d58c2d0c960f042be804700862f8c5ca82b503e22c2c5df4e2f8ab6155c4068cfe8afb30b43258e2f034f15f45ca802f03e22c2c0d34e2f856a38bc5f1457d87be30442e78cb30d8e1d7c2be4e2f853e037c0588bfe9b5716f411c84271a79329e23d84a508b6386a646c8c30b8a329c2de8e33047634e2461c8c3191a370c2138c0a991b16fc6468c0b0472345a585cb0b0f292ec60f78bb091872f7461388c31b5610746f44e219006116a6f4c41f1c5136ae2d285bf083a328401e855b0aae125c3638dab077d30ce15a8bbe918710844618c329b5736ac2774c3397d216fc20f8c2c9187309c5ee81a30b8e10842048de90c4e19142d2803d1866163c2c68c1d182e334427f801d18e211dc5f1847b056a0efc461939e9bd3102438b8c170b4a00f46198c1d180a13fc66c822b17e5372602e83e098e312a49264c33891630ca613c421184d30ce1df926508b715642ad866108b52f765ee91a11b912f766f48bdd235231c46198e2109e3156c2ab80fb090613c48f88e0190062032619d2011866109c20784251c7a380471785fd094a334400783c69bd338e48d48c71008648041e38de91c4212947178425186548062de8e3d084e30ca6f4c3df1bd2120c65988c123e147fe40987f2996715742ad8cb2a3e315642ad80a908b947960598026a35330cc8d08dc9084e109471e92bf1c5d46862108c32a33b073c2cb8286838700640e18284a3333f3c00a92e4905f048c41787a2a32f1a3c34a8ba2a32b0e3c35a874699b3022c66c518f8d661b528c0c0eb0cb53fce7f9823904463b9a7ccd181039d3d767ae82b5053e3e628c6c0911259403e35d84d69ebb3d74150900ea2fb18dc8e1913da27a097a8bdd2e5050d026612f918901320732754c6811d51453e33a86710e8d45366768769227f02548c4513d812a087a893c66b0cd21d1a88cc5c30d492c1637583429607034c06a926684ab024c12a44578ac615842b28b05160e115c581510d8d621abc2d15109a4da1abc34786d4a12f1acc369508f8dd21b9439986d30d2e1a547f283d723e941ee1e893529d633a4c1508eb0a0f31a3c36940738d66135a038c073000201c282ec5b5103e198c70f48b7a1ea124486941d5916e07540f781e31fa9414e2ed8746a09708049085013a72e009c933805b04c53f4e0e981e720b93f460ce82649f9319b42384fc19f82267a57acfc906b60d2457a4fc9a31a2be27e0c275138135de4b9827512fd127624e90cd21ea128c7c74bc18b162f0245bd0b31aee3fda3e1c35f0e9e22dc9af415182a2053c3e141578fb61f5c3df87cb02ae0b2279fc5470e413cf60d28fe69e6f1cd432b4f2da646473a795c7330da53c3e8c190bc9db3381c21b87ff0f5d3a2e2c484fa9cdf014432685a703ee3cda734cefb045a41e266ac02d19a92d3e2db8b4e982b062460a475795ca1d5a5a2c6031689399637492bc85ef0bdc9644e5b8d6e465a71ac62f257137ce3018df29b5b00c46d64bbf805e2efa165c6e9059521b635f886c9c17177c7324dbb86e64d3a62cc0a918b1075682981d5200935de0ec904a9ae33cb468fcd1f083e109c2068f2a99fb33f46b8841f084e3c2a6b8cf0f085a446267ed127223e108478a4b698c820edc67e87f896831b2c36690f8941328245b4424b812602441254757a32a2d048cc822d1df908d611a87571e8e08b481d4a95952a125c24c8f949a8b18041ff4d1f9a3e103c210914e9a3f3ccc2048f3e99fb007c911484b865a212a563cacf158e1394500487590ea498424c847f1f912e0e02d8adc96f31cd439d84d902d2142a5b3cebd08123aea5b0ceab04623f4a5aecefb03b23b22546c5bf2365127e212842b2191127624f8f95093a3e1a24fc4a1093e434a425d00121ce07648284757846a425a0e4c5d90391194e3ab884b0ca504c60988a8c95932b2450284e113fd2b262768ac896a7137c5634b458bb2382a11ac235045e4ac211acebd046a3fb25a0d195045e4662505ce8103e2401a426d29b109a282a59fc2430456) (ReplayFast.packedGroup 6 0x135c4d084d98e66133440a44d782ee05c42aa874707a2136428184428883038c0b8873b0882135a278c43b0b8211ae2358de91b7113be2989321134511ae20e84231b850f6e31e83db0891038e03980e307a611ac336846d87a22682235c73b08f60f447f2443b876e16ec5c640e381c60f4e1e8844881c701cc07185c107c610ec1f040e380e60f4c336873b268218e431e80e30b450f8e03985bb0b82116a1e9c73b1342135421d8b0a81c711ec00983c725f901ce5ee857d00e60f4c07191bf02c611ac23683e3254511b623583d3237e05940b1816100e615bc29a80e30afa155444e889b07fa13bc39d8ba308da1352277c5390e8e1e8c35b83f90b4511ae1e980730ade14d42ae89ad07a601cc2b7853701c62f742ae909713721a044db43fd8b2e166c1ed8b4a81c715742ad89af07a601cc2b785350ab626ec1e991bf02c601cc2b7853701c615f45ee83fd172a1e8c31c86350c42116e338868b1b610ff69418b4c87c723cc5ca43d5969214d42b743d381c62f7422d881308b60ff4039857d17ba156c2ab83e308d60ed41e883d507a623ec5af8539097212fc40a85110a7614f405e8b77153613bc1fc83fb0b461bc433d910d09e22dd2378c5570ab623ec0588027007e0faa277c55b0aae23ec0aa87030f462cbc39d8ba323ee3602235c45b07c10f8e22d83fd00e615f42aa855b0aae0ee437883e309de23ec5af846b08d22e8c221844907f6141427f816302ee4c4426146f18772116c1fe807301c615f42ad855707a20f4c47d8b5f08d2168c1fc86f088b70ff4039857d0ab6155c1d98b5108b620041e883d511f62d7c23584690786009c5d183fb012e1e8a400c3b30ab6155c27788fb16be11ac23483c3094a2e8c3ea844907f62002277c46d08c623dc5a5445b87fa15f4071807316a22f7422d84ee89e31a0c58a44ef8766156c2ab83e917a6386427883d107aa0f4c63488fb16be14e425980470ec6142c1fd811488b715742ad855707be4d4c6f08e1908b620143f8880f0796476c27785c919be1b2c95681ff1b052d465ee857d01c62fa25a6c49b18d123ce23d83c7008e124c5f984ff0936120462f48f1808e0f1a1fec55d0aae15f407180730ab62d4447888f316b22f1c1fe8bcd169a2f745f4c4930936389c9418c68979b118c1e18b5707ae14e45e98e190a0e13c42598c6887fb2f1c5ac855d0aae23cc478855b16a201cc071857d07fa2d3423183c316ae0f641eb853917a638642788c692506142c0448115822a009a1fecbc716b215742ab88f311e2156c5a8807301c615f45ee83e909020f641eb8e1908de11b427f85a307fa009c023849317e52f1e5ac83ea972b125c24984811b7213fc6da4b89801e4d2a5acc07301c615f45ac8c271b7d2d662ae855711e623c42ad8b5107be010c1e38b5788c6396c9b184d30e661aec0b480f10b460ff42874b4b9746110c22483f902e2403c2d14b0b82d205c45c4850e947b03ec5ca481582d610f428740738aba15642ad855700e620545b78b571a7a268626984d102e21cec2244815902a204249bd1bf0d664fe240bc4d502c246fa40ac073237e058426983d10aba2052039c0731023156c2ac89c680e71574408807307a220562ac89b080e701cc40a8573094a0f8240ac55d0ab205840b184d70e7611244d840738aba15648df816102c6135c039873b08922d2c5ac84eb1479204e24b8dbe9023155c2ac89d0901b110c222873b02e213623eac443088a1cd498f47638a0e142439a93268e07046c95b46f19bf210246df46ed8a6e24bc732468b881a370a338c4210812305a32fc7d5088514e637686f10b45114e39d843b09b1069e21184271841038e5ee80e3083e069c32f85390846114a32fc55b0aae36d436384810e0613ba29cc1a70afa2f7429c849b09024a0c62f453997ba1b1c071864b0b5215f4585880d1026203c401883f10a2116c2f385f10afe0744941868b18be0ad49088c9a88a7384c240865e834f038c20f84271816038c21384230c9610345ee85a91842305c25284ff27b6252c5f48bff053e069a071cbdd0b5215f4071867108a614e41e393db278200a40218be917c62e5415a81f10d8e126c07d876300de001c9da453997ba11ec29c84a516162034401845b1839200604d80268a7311ec5ee8b0b101a200c22d8539183919e60b484d48a732f7423d8b0b101a1d7c659880f10a20ecc2be84ad18422f8c608881517fe102c0d08679182e17f42d183d707a615742ad85570ade2d42229c0e317ba205c29c93db08f62c2c49b88111002114c2128d32926f4f6c23d8bdd094a2c2c40688111006200422d84531a59205e2be8bdd00860f1c1ef847b084a205c2528e2f0ebe200c659845b1ba9205e6ed8cb323fe2c2a29cc0e30ce215f45ee853925064f0423d84ad084a197e32f8e128e07380422d453981c62f74212853908f61c0c585847b101a205c401879b08b624dc2528c631866328249bcc5f1866326a381c47b179a2c2c252880d1c422f1a29cc0e30ce20fa4212857d17ba0f1c29c855b0e060f444dd47038aba26b229cc40f001e14e4676849b18a914e65f9855b0aae0f444e485590ab615d44d089c70ab614e429b8937139e1cbc0ac81550e52156c1b2891d01861c0a5f9c49b18c52e362fe85a290ab1094616467190aa38a40718bdd0ab6)) (q (ReplayFast.packedGroup 6 0x34d43a0865b02ee328c0ad8bcf008205e40b38a8d03fa08041318642842338ac70484271845056e0bb8ca3082e00b4163815b09f602ac70487410ac2159469a865b0ca207dc4da88a7115601b44e9876f0eee1d7442183f704220ca46fa436b9b8e01ba1b2c19515c50ca66c88e2a858f158c2b2804f00a24ea215dc4c7277d05de9d98c2282b702a40538d5f1c7638520acc7110e263c8a0abc913122a09ec48841518b7a2fb2073c2eb04f61b843a4868302b21ed443282b90dfe039c3e7822f0651039e34186e10e9209ec175815910ca1bfc30587010a221aac42d86cf0b4e1ed415d82b90072055c0a8885f057e1b0c3df82c705ee33140ec85d102b6039c1c2862d0c8e0d940bb836b0cae296a1b5c1b303464e04974417782ee4e044fd4365892a14ac06589710bd505de32b8acc82a30bac13d815082b31eec3e589da82ab0dc491e414782c247ba08cc6990d22168a071c3910c7e1d1a039c3d30ade0f4c0a38cc107f201cc2ba80e30e5e15740ac81550e52156c29a811916620ee4548411987a646fc08c80730b820f4c0a38535078e010c009800f100e0ecc071855d0aaa057c0b0816524a624641b5853919da143c33681930b461acc2fc8746828f15642ae80e313610466071855d0ab226c40a380730b7604620a3c3d31982038c2ae855b028e46fc0b0817724a62a420bbd25307a60fe42ba80e300e619f4397855d02b20554394855b16622d5451d844107a9051e1e98cc107f215d407180730e5e15740ac81550e52156c0bb866b0cda0d945988a91077214d40a343b996aa2d2433e83e286cb01cc334866d102e0f4a0bbc3d307f215d407180730cfa1cbc2ae815902aa1ca42ad91bf031a05dc1b288ef11ea234445f88e908c6110447643658ab61ca40aa81590aba1cbc03980e307a605dc1dc91bf02be0fe429c85a307b614d41b2846a87f314dc2b743db8ab61ca40aa81590aba1cbc03980e307a605dc8df81650aea19f42aa869d0ade13fc1ed845b0bf21d1c3598b4916622d541f1c44114750f6e1e9818d01c615744994177a37e06340af85750cfa05dc2b785350d3a24dc5a48b3116aa28ec2208a9082ef14dc070411982ee140c6e14115823204521e9c5570aba038c4d943cb8d661b621dbc59d0d4905de213817686d70dac1db842714790ede07d8bd6872727dc32d43658a7210ec286435f8ebe0f2a0bbc41f1815051e497850a81c701cc1c980e30cda051c1e8880c81c70e4c03980e30b824bf20a3c35f07a6051c1c940e387260d7c1db836501c615542ab817711ee118c23643b787720edc1da865e82ef2e8c1fe8b4b0a72168c1fc87a302ee13643a3435f87a60e4c1b280e300e615642ab835f16c50f4e1c983d1072601cc1e9866d13410f4e2ac83650aae0f4c48189010726038c5b183e3174611240b883db00e6268480784ab087611aa1f1c57d00e50f6e1b285570ab20f4c4808903072601cc1f183db101a110c3368ba287b70f441c943d387260f4c1e887d487a70e4c1b280e300e615542ab83d302d605dc21f843d224e135c39986bb0a16118c47b853087a70e4c1ed873507a50f6e1c983db076e0d9407180730aaa155c22983d108922de4231850511ee13c424244538cda142c0b4816d08a6449a242c5390b460fe4286439386ca156c2ab89c886cb15bc1b283930a6a20421c9c36501c6156c4dd4365a37e05840b1929e86bf129c236414789fe11b2071c35f01c6051c1b285590ab613ac2b785371499051e0a3836586be1b0c23d86a100e5069e08d870308ea0d920a3c55b0aae038c2ac8b6f00e60d7c361847b034e051c29f8a9b0e222c5406480db06d731ac2138be2828f15642ab855b16de1ba447d88fd08f6155438f836b0b760fe40a38a9b0a5e36741c99387165e0d4458a439388f647a20a3c6e90e3e16ec0888ce10cda2f6c2d18ba3028e058c0b290530891069e03987150e26069c42a8e2886d74b04336876286cb1bcc19f435f8ce2038c2ad8557149e038c3388bef0ab2155c2ad8b6f00e60d9454d8b15018a0d7c5bb8ce117b62e3c1c9435f8ab619c42ab80e300e62fbc58a836515360dac1a2835f24ea2cf21b5c6f50ab619c42ab80e300e62fbc58a80c506ca2a6c2ac8b6f08f61214352866b0cda0dac65e8635278a2dcc3098c6b0282368a242c0730ab6155c2e085bb11862dcc2778dc318d6368c5ed81411c36121471444ef8c9e192c69c436b8aaa19ac3369127197a2e3c0a08b9086cb156c2ab8b150ab6155c1b28b3d0716030c08f847b0cfa1cbc0ac81550e52036c1c98b7706d613ba1c9c55b0aae23ec47e855916de15543749197232a1d1c59386d105d2312a1b2c0c3023e156c2ab88fb11fa15645b7847b0e5e15540ac81550e520e4c1b28b770dd2465c58a80db05f62e3c62586d10e8d19c607185590ab615d42b79219138e1444071855b0a6e19c448e80e300e619f4397815902aa1ca42ad836515121f0c53c46718ab6273a1b2c67d09de0dac1b28afa88830d9427740e381c6058c0b884410ce246fc2ac855716f61a0635991de8ce3038c0b8847b00e61b0c1e8857d25b2477a29ec3e127760fa2281c42118591106071844109ae140c26c844309fe1aec35981770aaa01cc893853c8afb17041f0453d88f601cc29885930d4514c61db807309e22d2a281c44101c6) (ReplayFast.packedGroup 6 0xbbc1748afc91db0aa424c808e90e721b488586db03663a2c90f9195233d21b6090820310bb0014008887290ab03b4395445b8cda11da1f1c46f07c5111e34786950b4502ee09083df00ba0ed442e80771ac2080c2ef920710da1b6c9be81630746121436c8d310e761acc35784472312022c3048ab5004e046434a80bb0cba33f422d865110a902ee0c580db02c2057c1be832f017611c427f88689157058c8c4486d824221b4453d27b15a521b62ba865d23a9217602e88a7233e121432e81210aea21cc42e892310da2ac40a9486d82a60bfc7b0485d807e0484569918b1f7e079c15480fd13e9048656c80410336017447681fd000a048447a918b10ba22ac506485da316007432e83b510da217495d80b10bb63efc1ee80fd265e229247ac12111da07f4002801d15b201040cd865d00ba0ed447a88f710da4aec2ed83dd265e23ee5738959114923de32e88f516522b641ef8cfc91eb2b64479c041115523a650b82e7146904861ef804115b223b40fe812119fa197442a41219156462c2ba91a50b8623a409048efa5e63b0a090cec310da0482476c04110e523a68c586cd26d21b2c55148d191a23eb424b8fb291a3126424d913891871da46b84887a306221a45fcac9158d229e002801100f121ce02e807890bb008c00e801125691b3e88d848122410ca65778a1f05f62c820dbcfbb09263eda002c8bf036e107c0db8005117e2db443981b70ca222fc2d5832d007a1b3c21083bf08f6126411b83871e4e0ca401f8bb48d9f1f9c41e82390bd6174476941b7800a21cc45f85ab065a06dc81d90690ba21b3c2f5823910b906de1ef823b186100160db88bf083e001237fc5db0d660f72002c8730dfe001436686c720b6222c83540058dfe21cc0db864d076a01740cd8041004e22fc2d5832d0ba217ac00282290d9a1b1c24c88a71ef242646bd9082914f0f7c45346ff90e606dc326832d117e16ac2f8800507be11fc37f8d71085a21a43068f408dff22fc43981b70c9a0cb42d585f1000a125c248849908f645bc7e18ccd047e4502002c8410fd620ec3ce81b7076a01740cd8041004e21cc45f85ab065a10b41df84131d9e3ce4002808b049e3b820dbc873117e16ac19681b720d2174437f88c30d9e17b2461c6cd0d8e462c44591748dff21cc0db90690ba222fc2d5832d0bd61b3e42087eb0b563d1c01b8415077e459c194847b08fe125c8b586cf22e906de45f81b708423b4a0dbc8730ca20ed402e819b0082009c45f865d065a0f7c21085ab0ba217ac42087eb10761e746b8832901160214772825d049e2a9c0028201077e3c5423d847f036e3d2437f8f06917f0f7c02e83b511862344849819f1e6608e445f903291a30f7c46182271e65230e1ef823b048208a476f83df00ba0ed40cf8eb7117f01044538026915706c436d48a7811635c2445c201274121ce1ef845a906703ac8d2445b88b63d3422d88331e892156491897f05d20c0c4c5846d13bd20ce22d841f1e610cb61ef883310e60cb442a841f111522761ee8595080d222e44581df03d63f8a445d04103a641b2346d2790d1921ce0e891c4906707446ec883290cb2b5432d485f89fe12fa42dc0eb27891fc62ff87f090670f7c419885590aa3f740ef903090ab07ac0e9906490670cb4210883303d6074c7684833865a108475581df1d8120be0b882629033058c1314817a372276240acb1112a1204e4088fd903be406a408c1eb1fa5203680d86c7203d201639d865a9003120c62c47f1a796086c0418262811f16e404747d58e221f423e1c14d21451d8e31a888a8e933cac38d472fa1d6125c864472b8d6613520bbc663052a05da0c3c345046621cc0c34305868a0c1411b8e30860b0c1480382431df91ca635f902e8e07429c14e8f9487b70f6c81a46ff89fe252a344c5d11aa1183625386ce879f48d42f6402b805639ba1d6ccd9250a1002004c4c70b9e0eb436384810cc21bfc0048007079e1fcc3af87f1108a20ec419860d0d111bfe33085cf0b5e131c363845f100a200c41e88fe8de3170435246cf8cda1aae27f84768d330a7c15882b51f2d1a2e345829d055e4412345cfb3052e3e7a343c219012e20ba1dbc58d076d19c625891e08cd712c49ed465fa79220644c68a808c9f13fc68746479d16449a321c56325d5184e30986528c43130c66884be8afb03cc35f91cf05c606f419043258cc202a4192455b8962155e2e083c6899f133c1ee4555807e4792298c49509263e52282c50514b6113451f450588962902281c6b906420b8227ec56d25f613f2195c72b0655133626683e689e31bac38f44ef8542402226cd2a90cb10d4e00a865a81cf0d4c07344d78432020c3434485862211b635a86d888d710942118f3288b7116c210842d22e1116e8b0842722a5114e2fe840488833c340bd443d8b3e164c31443fd883e0ca2124c2491d650f8e2008d7087b7068c7ae9107053a3eea1eac59f0b2618821e9c19f1fa10ee618986d8870b1ad416f41b9993e06e21a5c34b1b820e14604838d245e106c6d743858696370468a822919ed0d2e68a834b1602089467b434b9a2a362c5808cf70446322c1c6816502da0e2c6cb834b06f10ca61dd8869084210747a542c7a37600fc06e42119f8e1264241915882ef174416081e30bda20ec3ce87b10376001c13e415b8422))))) (q (q (q (q (ReplayFast.packedGroup 6 0x574473820f20fe3fac13d829f11c64244444869e82bb02741b488eb04d2067c83982c305ca0da4475809d04d206840cf833b021e234c0c083970fbe046c4828559109a238c081836911d6234c0c088e1013a0e24011819d0026231406b80e5018205741288f68858702741b488eb04d206840cf88c9041e239c08d833b109a043c482810311c6234c2ac818111c20b9c16187df072d23261b488eb034206740cf904720fe420416088e31112242418488c4858702741c481a1033a067c17390fd20b24204161825102b922260d0819d062626ba264c1a1033a1322426c1a1033a067c19e833b0e664b3a1b4c3a306d2213418a85930b421a7c44448c781823d6a444c88924ea23241b686f291130684011819b002649d406b88310de521361b488c5109a242490784ed120d213618a83a289930c444d743698de60da404e81a1033606740cf89b9067a0cec399816913960b8c26488db036a238a264c09d09920db40da88ca899306840cf836d06ae23544dc88c687ab0f541a7836711990f5646e835511910da61b488dd06ae23821b4c369069e239a12ec4c9113d0276444825d013a2ac4454425d87aa2a6c44481a1033a067c9cb91ad04ba22143168735115205ac0b18343109a4df4456484d9126066c0cf8895031209d41a49075200208bc4264ab1833a067c8d64a9b911206740cf91ad15610cb61968d6715352ac6558809d11512ac60d08889272e1cd40cf819d04ba05ac1a1873b268607440cd801324fe47cc4498891111a09ec0e9901087ab0f54451409d87aa222404e88a3089e2262553c1a1033e336a551c8eb06ae239254dc8a10236224a1e9c44d1131027604e864107a50f560cf819d111209740b191ad033615cc54d854107a92a6e0098593078e22240ce819f235a4e5c2d08b691ae2164c2cf862487ab0f543ab4a918b3e164c312819b033e1d5a546c0fb19291bce0cd819f0de629ec544ceb5044e3faa53dc22304723b72379c19b033e4bc2195c19d2099051e0a382da85930cac164443d887a1d5a08dc11b0de529e653c847f09063e8a53ccfa70932446a2a1c18d0a86051252dc6410ff1293e34b8f2a949b0ecc931472b87661cac84b865b0cda19742dd89f691f32acc47c4a498ba216b40ec85ec948316e42d59004946b00ec51a4a3f8a623e3a51ec1d91929178635885e0946b37341df4a1f892e12048ab4a178926124423e915a8de706840cf86f30685280e0c0889493e3143c28486e90aa5276e39a871c93a71ad417049cf8e661c724e5cb3f16c10ed622583b49393151c26049c79ea63dc414f8f7e93730dbc4c649439fd2250a4dbc2ff061626024a1d0711fee08b477547cf92861f3a4dacfc51f6e120c8ab49b388fa3ed2367c6cf092e11fc8954859862a080a0f4c3ef10b1074e0f481d31cd526c625a80dc935f1ad416e49a38f3a17524d0c6db13012636087833a87731ad41dc471ba3a60efa2eac5d513951a66399871a83ab076c0ea43b58a263f7a1d9c3b3076a0f82345c6990d15256616a81cc928b062c9be492f83160dd41d0491986e24f6491e4915a336454405b80e092270c441d1490386221ad416f8161075124062c5859724c523fe33a847091b3467c99748d7a25240f41519140906320c4158868a906320c47b2829b1ead20c614c82b32029204e3868746902316ec47b43e3a052077c7ed43db8e1e2f2a1a6c1830a2e20c2196c34d272909de29581832495076e40881db102500867ae83da800b00141f188ff0cb61cec36985bb0bf20ed413b832d2216222c31486350c6617e422387110e26067c46b856f0042112c46c48ff92d60f8c47f8277000a01741da932f0dfe1b4c83c85bb0e0e1c4c43383a700f2058c0b3801301c623da461d19b05c520562fc85fb0e8d0f8e1f18277065a0d4c5018ad110ce15d498543e384ee0cb44aa827707c615d41968814903320641d343e38c8a219a13bce0b2502219c13b8e0b12024a0402e8079002249640028dd90bbe481c8cf93a7033a0f7c2ba84851186240c61483e292071c4c38383a305aa00543a348c3859a46641d143e39492230c2b583b50d7e1d1c2fc83e284ef382c940919f04ee15d424291689203382c94088ff8c4e001213bc27712fd23f633686a484ef25cc13b894491f70d844a048f7a446168c2ff9188902f139c40b48f594f627c40648a168b0f00542c348c38e0e1c3426148a78d6a4e12452c56b04e622fa439d3cd0c4d21b6940862690bb280456784eb1585205e4fe84ed15890f8e31b801501d64f1422386d282e7114422689b282434cbc3fc8872817716340b940058242294432e800510ce15d405d81211b9e19441f185df18ae0c4440b93fe87c719741968952800b0f7c09080bb000a07fc99788c30ead001609088a7017621b4002801100ba01e432e892301760f8c18a85750cba4eaa1f1c0bb0cba2294458885d063602ec436800507a200741ef83e310a9229605d865d114a0c544d348a5898a197447b88f5114923de26284e515ce23d62ba856a90bb02ec43680050cba23d442e830f062623ea42ec0bb10da217247ac7290172472a436c1ff1c1502ee32e80bb134e23d40908203037a21b405d83df141a33f247ac0bb11d3197443348738ed2097a436c3df19fa21cc09088a710da02ec32e8329037a269a194c32911d2) (ReplayFast.packedGroup 6 0xa7c623435995ee35a414e8cb0869b16742c7862483d307a41a684190816306a0f4c5610aca36440f483fe869b37bc2128c18865b157c2b280fb0a0909762de862484a7013c028826084a316a42d68cb0846b36dc71d8d4e83d316542b08565244210040f4801721ba481c11a8251085e304c61a8c1f0b5e002427d42518a2230bc00180bd097908d60f4851102ce05bc25b8145046a31b470e8c2f1bca131c0938a98846b108c2178c1a83d307a46e2842f181907a6214842b185d074e00791ea836b159c41c419b90ba205c56284e9140906261c5914e82fb382c664411b8236290c2708a3a8237138c6fd41118b8a4b82083c0a9091a117a07bc5b9007a122c34640d9895a4f0205fc4d101da134a049c42f21a101ce85190eb053e400200fceaf1dd20a7c77f401b952247744468093110201cc06c88b3013a16840d080230336164c0ce819f0026006c42c88af0d3e21f406b8683018204447b689c6803701cc04e8899017e068400d819b003e167c0ce859b110a03dc449811b080e15640d28fff1faa10cc0da8ffd11221ca41ee40f781ee05f444840f7910a02740d0801b0336067400981b504f641247eb807903a5024e039815d013a066c0cf836f1126223410780930ab23cf4442409380e60574446836f1126062c06c88b30336067442c91ef115e0c3c073889080e701cc44a80d91166226411a88a90126062490c88a2812722543a782531126046c55388a10e6a024c28885152512228a049c8950e9e09440ae834507361f64429938f065901ce4408a03112a097444080d911661d3c04e8899012602fc039815d068a0e2400f859f0806112c451887d069a226c29a88a103d2041c40e88210ffa1e343f0876b27ea03dc1cc434d8a2222044598593002611ec06183c70aa2347c08d860b06b2224a12ec899017e112c2b788a281b3226405f80d911364b7422588a281b3226405f815d0046164c00f859f002611ec20183c70896228c94c86ed11020364450887d018614bc68f83ef0e2e3ef2129c15d068a0274128820f04a60e6a11ac3d3017d05f60d0819d0e52132444f887d09ca22ba088c1a103360304063cf951f020a7c7aa40bf846a04440be815d068a02741c48881113221ec451889303061574049862f02362284083851704ba0dc4459888d1a7e1d346eb86df10564cd441284fd069a186430788350cfe23241fb80c7017e174c1b2425d82ba0d141289293112908d60be819b033a08d42ac88a304a221644564235822205f40ae8345013a220444c88a3030604141078ed91c0e0fb43d787ab105a1ffc35687cd1c6a4b2c39186dd0dc615b445085110a4a132c283889b08c6227a088c15d02220dd4459815d02220dbc11a817d02ba0d1404e83890342067444c88a3112622342ae862f0e9a1b841078e070f5e1eac3d687ff0f9a1cc471a8be504f62244394825c822308d40be815d068a027444c88a3112a1574317875b0f4a4a4c3ef87d70a221ffc21b8e3507da0da445985230a2a226c450811102361424449846304ba4e621b4c15d013a0dcc1658893182a2282125c527252508d6128817d033606742ac8859115a228a0bec43d06d2067c0cd823502ba06840cf860b0e1e1c5c2b9938102fa057c1a1809d11022264449824b11290da621e888d0b42006c2c9859b06d21a7c352856f094e12c449b83dd07c10da60d0819b06d2310221ec19b033e4a6421e4acd8b764ff2504c267175a2822564c9d502892b1e045860904392ad681682a120192ace04d802695631c543368113247913f6083818309f91fbe0f585ad005e01447468c3e89a3134466486b7051100060008007019917c639d86d48bab1fbc2ea45ef8ca201c43bb88430aef17c42bb85ee954700b467148f78bae414a1d9c3b311ed20461d98810888f0ecc22349018766240254dc3b3266115561d9855482330ecc08c4539876614e250fc3b316ad04561d9811487270ecc1c949f78766404a4efc3b3160527561d992f493970ecc84749b9876644224d8c3b3221926be1d9919680cf0ecc033498d87662e8a484c3b31971241e1d99392920b0ecc91148eb8766379a473c3b3262123961d9926c91c70ecc4fb4879876621e2470c3b324111f6e1d98f428f970ecc8fa47bf8766468a078c3b301e1009e1d980268b470ecc2d142c98fb61f5c3df87cb0591237e9b589de91bb237411192d091bb3fb41138ebc9197232c8c843ad8ed20eb46a2913e91b7069446acb811301234e74b82b51dcd233e7588ec4919b096457248cb847208ec7a844ef89de3fd2464c1a10336067415a9102918b124c50f41e98a3607a2444c03f136120c61a288308c8f0204323486f8dd22752426c5ad1761133e2ed84ce8de71abc83c455999ce02721eac0731a4d0e5e1d9824d013a499a005c55900150d661ac886e82bb0574379432b9dae08ac757415d8656057490683970342067c0ae925b07aa0d6c46e43d586920e5e0d0819f02ba496c472834f11bd0da6011801301ad0cae0d0819f02ba496c1ea86f28587024476e4251813a09a444a415d8de605741b481a1033e0d8c1b68aa3131a233a0aec3690342067c475815d06920d84473898d11a5057604e836911d609a40cf815d11b609440da88e3109a4bb44734251813a0da447582690655057604e85a10342066c2c9819f11c2)) (q (ReplayFast.packedGroup 6 0x1d042b1816709f63a2c055825303ca06540dc8767049a1e849a282bf01d20a2400e87dd0cae344c1d388b0833305d46d485c30cde037c0f4815b0e821cdc0bc855f0ac605bc1a0919b07e60a1c008826523660c3c1898d13242e1c44051c657014505d620b82b3180e15842b180df1a3a05d46ef8417056636640548661076213ec2d480ab0066066467a819700f60b143c7876704a62edc10092111bb2363c2168da4858b15842b285f50bee0f4c6d24199882e0acc0cc83f51b1d066620b82b323f210546ca41758196352c1598c4681bf02940ba8d8901be35b415882b30331037e05285610196351c2b284fb01be0e846428c03078a33cc1628d851b0e35d41fa84151add0b1605281751b1216a405585610ac6032c6a38ddf1afa19841d882c5107610b46b7921103a234142f643c582ce0cbc8f783788743037c05281751b1215840f4815b0abe0ad49f58c4c81bf029406f8d6f03d2056c38b84071b09037e05280df02ea36241d082b507ea32121d0c1e902b64a0c62640df82ea02946c480cb1a8e07a40ad83a10e2e104c64285c7056a0f1462680b10282037a209c1e902b61c5c6c2858d0b8a104c6b744c9803a087a209c5610aca0ffc2094407885a300a1d0c58d074216fc2e280a50ac215941ff881a874302940ba8d8903d2056c2af8561190a0ad462681410a9a0e8425985c682eb02940658d4703d2056c0ba873d0ac215943378e8b03660b843fa8289003a1324317871509c216342e085bb080e35bc6c28413882635d2270c73d1739132605280cb1a8e19bc39e81751d1606cc1708279851207b600881b08197032c14c829717e9066620b8c84819709e405281e902b61cdc0b781ed0542032c6b68745067e36a49ee888b1b322edc01684fb1d1602ac0f2804f0a12120c037876f0eee1e743f6934510c209ec6c784b11449032e0f680cb09f602940f4815b054236249ee8d7d053a32142c481991ae6120c2d74359841248420ccc0a5180600cc2e18589014a07a40ad93dd1afa1c542b1873d0aca1b64241869f0ce2165c6b792cd07ba16ac1df8bb3099201343f681e517a9032e0f6829d014e02f413c81e902b6157c2b084fb03320d649ee87151d16327424185af09c22e7c21e802d009e03ec55187730eee1df43f680cb10c2047c64784b10a99138664981e902b64f7464e84830e2a02ac9eb92cd191e162c2cb803b0b560efc34f87e70d8620f42f681d1000a31f20cccad903da174c2e181ad03da02f474581e902b64f7427d80ab014e06642af81d10d1a19fc27e8bbb17922d942d58667077e1f943f38803107a041c2f684e509c2248227ec5610aca013c371857b0b56169c6068dc51546361c3b784fd1b651b8e02780ab0abe158c07d8aa3124224743bb84e1108617b2370c4fb1756346436ec04f0b563354356d1fd15451a360f48ded02b5174e27d82a117be174c0fd8ce91a8630d430783f51b95183e3a98415168d174e150827924224aa46e58c35085a0da22dcc921123a138449241ed835e07b46324389801a4ca20f6c1ed053e07a40ad8141074247241c443a183d2056c2af856127c50e266a1873d0da613ec3a0855f0ac638fc32b864d0ad507b60f4815b23921cf43698d1d09f61d042af856318fa325c32d86510ad506be0018c06814b029427d8d1d082e0ab43708e8b07e206bc0ba873d07ea372c6d387ed0eee07b492f8743238907b6172868d07122f7a052c1e902b602949ee85b905ca05d42b1873d0aca0e842e981ed0c1e0a8c35691c91b320b8426392691b25183e0f4815b014a4f741d085b90ba607b415485630aca1b8c9348c61098e314a2e9c1e309f50e862dc82f905fe0b942b1816723de28ba0f0c2150681029636e85d3014a00fc17285b905fe0be4180873d0dae07849f241ed993a131c27a41e183d2056c0b38141074228da052c5b903da2e7c0f084f503d2056c36e93c7193a0c0417f82e50ac61cf436b80a483db0aac0f68bde8b731bb436e81e902b616e465882a71912050437084f5278e32742e982e50ac61cf436b84c70d961cc45cf80ff14a516e637686dd0ba607a40ad86e105ca1cf415582a3117236a40a086d70c1e11ec2598dcb0b7200f41df87ed0eee2f9c5ef8731807e4f92307c55f0ac628222e9c5d30c1e35a2376c6e11d151b8e61e82a918ed1b86172873d02ea06cc17081670db2384236ec6dd19620ab461c46dd85520aac63940df8966037a356c2e503d2056c3fa91c9170e32041478c888b070a845de438983f200b4037858307111a366c48c7301f22f7a33fc67f007600c45cd467f98a200b45dd462f8c5e19fc62682a3189d19fe15482af1ad918be6428c39054a322230cc0fd1441183e1558c808ba70a541488cb08b5f131c2ae88c12745167e01f80d68b3701bc6e380ca8b27314c14e8d5289a313442f6456d9c3a15746f245679b8a193468c455d898e476a2acc5ff0e26188a2a8c5610ac60d646ef836518c114962db829f1555148e3308663193a38ec640451585424172284c0fb176d13f603e875c89a3077c0ec8c7c8997077c0f28baa899303ec07e8bb2895b157c2b188f9158910f60d988bb03ca2e7a205c003183d100601c8ab887ef356c2638d5287a7361c6ca4389809e09821bacbcb03990da66b282a11c7d0d9671182b519390d661ac8c731872) (ReplayFast.packedGroup 6 0x1cf42b08cef174e377c10084bf09f61b4c0ef84ac814300cc68e807d0196158c2b080a11ad2377c92840a18066347463280cb091e128c11a407b83be06e2035c5630ac22ebc6ef8bc8805700cc68e8c6500fa032c5d78369180200ac685403380fa0284035803300f601340528cb1173e13d461c802d01f613ec055825103ca1b1c91b407b806601ac050807d00f60296050803304ca00bc03e84fb18ca02ac12881f104a603ec0378777108602943f1832c80f732c46498b9f09ea30e490385c909f609440f286c7079e065a019c0bd17d60284035803303d2056c81584b308f601f403d8bdf177605242db803d27c101ee050806b00fa157c2b1873d09f61b4c0f88261258e22fa035c07b00fa01ac1b2840a80d702840ba806b03ae0842132c07d17be0ad45cd421180fa07a40ad855f0ac61cf427d86d3057628245ef8bbb056a12cc5cd40a5814a316a0ebc3c9106d01ae0ba803303d2056c3af87e500d640ac0eb847b18fd01ae3fb877702ea028403e821118e62f7c07d802d00a201aa108c2b518c9075e01981e902b602f481584b3000630320bac07b00fa00cc0f4815b1962148c64e84c70902075c64781750fe61d9422f80a9187212cc815417581422e7c03d81751939075e0508b9f00f6327403e8cb11b5a1f943af8175857613ea0a4cd0309f61b1c52440a182ea0524632807b00fa00cc06581e902b6050401f902b01ae4f9423d84b3014235a46408d5b1a9e19842db8a2682eb01ec01980cb03d2056c2b185610aca05d40a0803f2056035c9f28389096600746a783f7113a35542048d5682eb052463240a580fa02920a4c07d0e7a1b4c3a0865b014a157c2b2850526a213946cf40a59c1e0ad464b407d806607a40ad93dd0e2a01f40a4868d014a13ec74580ab02ea3274647848d007616ac1df87e50fda1f9c3af8777107a15746498197259a162c0eb4197887a2e7c1298aa282eb037c01981e902b61c5405284fb01563a2c337868d00fa47249ee888b0f0a446433f86c308f605d45dd8bab0b56077c4f64175832a13ec0f284fd0dc602a42d58db6814b19f406580a500660d140a482b90f7221ac03e81e902b61c5406f855f0ac232044458baf01f6249c48f89210dbe1d343804149829205d474584fb03b216b401981e902b61c548e480cb09621704352866f02de2eba0a4c1e902b64f7401991c900fa13ec7458175032e05240ec82390dc1065e2d6819704222e5c07d8cd523fa03a2108c1d90b5a10b45ec8211279e1ce20cbc197181906be8ec80e8832f091c6e2417582ea065c9ef8c0c832f00cc0f4815b09f63a2c0ec85ad01561c548e493dd019619c425885c107be1b0c35285ed0cde20ec6ad85930ebe15720bac3bb1d1613ec0ec85ad015601f401c803303d2056c38a93dd16ca0efc3f287e70ebe20f452485eb0d8619140ba87d310e2162c966856d048e307c2ae8c1282eb00cc0658c01048e08b46b28cef014716ec2ac407d806607a40ad91c918c900ce06581e902b601f4051817500660abc6328003111202c46004033806605d46d2823b1a2500ce0ba807d006607a40ad871115c21d14157866f032e319c2588d8e832f05d401e807d03d2056c38885bb1d1613ec0ec85ad015600cc03d80cb1a9636640d78871091a1b0c4f6417580fa028c27d80ab1d1600cc03d80cb03d2056c6408c9d17ea120c0ba84b1191e00ec2d583bf0fca1f9c3af883d0aba324c966858b032e32b438881d790e21b0c2684197806601f40f4815b02ea12c4647841f192d05d6019807d0146032c640866f17ea01ec74584fb03d2056c637868d195a169c64e84830156323c0ba803b077e4b343f3858b107a4d3464b86c30c96179a0bacc9d192632b4647855d0b6200ec38d40a38066028c5db8b9f055e000c5cb40a389f601f474581e50066032c0f4815b014605d46408bf50cde02f4637816f0b4e32b20bac0a309f601f474581e50156032c2d6816f017a06bc57081750bda20ec3ce8ca9057e091498e41758abe158c133416f89f6094c055855f0ac631945518267079d028e27d807d1d160794129803303d2056c23d84b50962319455187770fda218464782af1b1d01f6019807d196236a41578003186901f603e80a281d300bc02781d700dd028e0198c89056a06ba03ec03305620acc5f5407b83d2056c22a93dd278e1542019c0cb03d2056c0ba803327ba38ec6b4403382ea037c06581e902b600cc6b48d5b11162ebc27d8e8b00f637b46a7407b83ca34740658c47005a09e2019c73702de01f41a0817501d20fd420b803302ce13ec68e80a31c46341c5ef8dcb24a20ec4054819700f6094c945886082cf2b6406f40e982ea037c074888b186903a639b816f00fa0d040ba83f5186a028e20b80df03d2056c3a081790abe158c33785c31d16466c1f98287002209948d981d1061e0c4c90b871101461b8203ec0e902ea037c27d841702ce222c2e18e8b035a074403e8b97183e00b43468c0d04f312340dcc8b510c101f606f888b03a247e403e8bc303d2056c20a81999bda2eea03ece8b09f602ac20b91f904a608f4690807d075e00cc0ca866f1a5e02a43b0879f268a0afc13c4167986a08f46a140e99a3a366462783b10152066460391f91b2a01f406f8d1d189e05d46d4888b176e00b406580a503460ae43da87bb0cde))) (q (q (ReplayFast.packedGroup 6 0x107e8008ef5048642f220bc5390a0d104e15a87028817054c1fb44078b6e00e46de43f7a6e242d21f9cafb14260bbc57643f181e2134a1f7c5ff22750f4e00e8a9a879f4acc46e9001045a41d21e4c2b51f5d06660cc8288878b2c6458b844f160d0ec615782b11f290ebe77790c9081e431a1d0d14b148e438420490d086d7339419e43698d162ad47ad43658b7a0eca196c32f22a1018e031805f0149014602881f906590d062d4862a865b03e4016806e858f128c40f921319a50b1601f80f685731bac1b8871c84f303c406a8cb684cf1c3c3144265810e02920c4c6b526f5043e0c5810f06de050a001c0030311098600188f684a7000c8bd42518006205211ac00310250846001844083e7000c26b40e38006038a0f4c003058d075e00191268373000c7cc41b5800646520d7c0031b35066600192e4832f000c94b417b8006239a0bcc003261d05d600192e682df000c90241678006490a0adc00310ed052600188e081ef000c8de40cb800646ea055c0030e8d0296001817a81430b9462e81f3151d01f651984db145d01ee03d807d1586138c560407d89d22d4a03dc9fd13fe136c500402f93621b5a005cecd03fa3932001c003001610842048c190006002c210841f1b2230ba015c3bb07c1002e03e8dd109f6098400185ab001601ec0158c97082e00bc69480fd000a08046bc402b800600ac0ec808e80fb000c1dd847280f7000c1dd81e902b6052423f93dd1c0901ae2748b148007002c0f4815b0ac61cf42b085650006032c1ef804300f6361c93784a509f61b4c0358e0f1ba237bc70286c7098e2732035c0030e7a1b4c27d855f0aca367c03586c726b901ae0f4815b0196002c021807b24de12941ef800300d637aa004c5a9001101ee001873d0da600ac27d807b2786383a03dc0030e7a1b4c3a0865509f6157c2b2807b0c9638fc36381b526ad01ee001873d0da61d0432a855f0ac615aa035c4c71c45000e3468c0d03d2056c3468003096a3144035807c8007000c2af8563141201ae34684fb01563a2c005802b0e7a1b0c36c84011116323a019c66101ed00be01581e902b62b7c70293dd1c76383c0508d56801700bc0058bdf00fa01ec5cf802b0d8613ec7458167015622f4200803d173600cc5dd400b8016157c2b1873d0cfa0292019c07b173e07a40ad92bf172e091c5ec400b80f62e7c01581e902b611ec0b7867d02ea2eec01e808f00164f1c5e4866100661b0c03d8b9f0abe158c46d400b80f62e7c23d867d02ea2eec01e8e850fd221143f287b10fda2e2c5cd84bf08aa01ac33180a10066002c5f0417580f62e7c2db847b005607a40ad84b3094a2e6c5e480390cc202a40ba845f098e340c27d80ab0d8e10f445e417588f600ac0f4815b0abe158440588030f02213c8e68665151505be23d81e902b62f7c2588bbb00f62e7c5ef802b011e059e03d84fb087a3a2a017c02f00f905260f4815b16ca05246e58c7308fe4f1c711414996ca07a40ad8497090231449e38db6805f1b0c03d802b03d2056c39e84fb0da602ac2c493dd087a00bc64e8bf501f6120c0a4402f805e22f20a4c1e902b64f7427d802b142205242588c8f193a2fd42d58ade829300ac27d8e8b035e2efa050c5b50b0501ee03d85630abe00ac5c0407b8e7a01ec05086d700562602083ca1509b6284a050c4fb03d2056c9ee807b0056162420b8d1d0142041c2588d6f0cfe2eec6db80fd0b0a078c129836a820f01ec20b8d1d014207a40ad81071bda35ba083c07b1a3a105c050810703d2056c9ee814927b636da0a4c58903ca105c07c8253005a01bc3b9877d00561612083c07b082e347405081e90332056a050c58903d2056c9ee8107014216ac0f2816e820f16240f4815b27ba11ec050825310c2079435640df8eee2a8a050c03b00562ecc5e48d5912e2161203dc02b0abe158c05081d109f6105c05580df007616ac03d847b170227b203dc1e902b601ec9ee80a103a2105c0fd83f101be052427d81790e82098c01585610dba2f242468457161a2b5c1278ba723f20fbc5e1407b8142074420b81fb07e2037c0a484fb0076059c083807b0946183c6fb410797be128c0838bdf0b5600ac03586630b0645fc53041678142074420b81fb07e2037c0a484fb00760eec68e802b08f601ec5ef84bf08aa1b1c6ff806a820f198405485ab007600ac1df8a2114c21f9440184e5020d05261dd86e081bf0fd4065c02b0ac215940658d8712f625d41f78db2819713ec01587410cae159c4bf40a189f6105c68e9211019616ac33f8b6501420efa065c4fb0056157c2b1873d17762e0407d898113ea1b4c0f28e8a81434c5490885630aca02845b883f0814300ac5c284fb0156132c913407d8056157c2b188d4806700ac5dd91e717bd00ae0158167006500ae06f8033014201f439e84fb0da60fc413081fb16260c74166802a814315842b180cb0142342c6ef80331a3a01f42af873d029212fc052c6d31411028601980a507ea00cc68e81dd009e319403e80cb0abe158c39e80a109f61b4c5048aa3097e1ddc22a87ed10c208d2052c149014202920a4c3f50065029601983f501be00cc68e807d0196158c39e8561014a2e5c61a8c010402377c27d86d3097e1b1c0ef8ac4814b037c0198227014a47e456c8bc3082a2eea052c0df0066347403e80cb0ac6) (ReplayFast.packedGroup 6 0x50a0abc02b02ae13644b584d7255210e432b8563002e1c1226cc1570056164c285863709b1142e077850b074516c62df938c8a1700ac95484390a16255c0d581ad001a003c2c5858d195e246410f450b8a1600ac0d581ad280200342c585c3039a244c9ff86831e5209048a4459382ae219c32e802b02ae4aa21cac5dd12b1055e01581fb0746055c21c8395158e00ac0fd83f502ba269c29dc4db0a06159a26dc65701d60054471868f0be10e5601581fb0746055c21c8259037a00ac0fd8585035f195c1944157805607ec1d181570a76002e0158d970b7e469400787dd03f6160c0d781b300163a7407c8786835f089411e839509b63a5a0abc02b0b7e46940088d9703fa06cc040815d038206f42c986370b6206bc2e282270ba616742ff85fb051215ec19e815720fd171631b81bd038200ac6cb85bf036602040ae800b1d3a03e42e285d38ba618a22e2c02b0b7e4694008859d0bfe17ec144833d02ae3c0a0d7c637038200ac2df91a5001e365c0fd81b3010205742c18f0904ae17fc9e58091076618a40d7892d03ae19cc43f45b18b2618dc0de81c1005616fc6cb81fd03f606cc040815d044a08f42d883950b8a18742e9c1591419171631485ff1d2e391c07c88488b6300ac2df8583099717fc2654593805616fc0fd8593037a0ca22c9ccf10b0514ee048893104d224aa281c53b0a0516162c2823f047a3c522c4c1590c45160e2c18225047a3b6a194c3290b0e09d44c282e912e5161e48b82751245161678482412225160e7848227210115ee73a80f91ee915b669883e68acf2af42b2c2411c59158e0fd81cb19ba162c2cc456183fa47122afc3f507d5156600c89f68aa34ebc12f454d8e661b52284c50906c60d8454b453b86c623ea285c3672801142659d836d150d037e24c80fb19aa28d43f6800701bd140e498836d135508ee39d80eb002a17e49e284470da905d635a86d280ab299c1b0836314dd00ce1c88508805700cc0ba8055005638c42ff850307d500ae019823b047a38c40ba85ff00aa140c75b802b006608ec11e81751c62015475e83df1d6e142c99784090ed23aea285c0051d823af4328815d04ae09642ef81bd03fe4a041c885091d661b6c594450983ae204211dc0331c6205d42ff805504764084281c5bd09974a04312423b80663ad42109026846f0aa49da4033847608dc0198f9a891701841f34433a22a0ad47d043e38b7a18a2019c055250200ca1e4c3c9228105664d88148806708dc11c83e30bfe015478f803304ba3c62019c033265e10243b48f1c806717fc1c882590866102420e8627069a3c7479181590dea08d41d1808b245e334479482d512323c8401982b50d4e3a72219c5ff081210743138f1d1e46056466c808b19a23ca429d8f2109163f021f1c23714f50f36281831e874f075c2d14055874e015471841759512089411e8eac8063013c2e881f7006216ac2654055886601541f1823d074e3b0472181f702ea081493a892906ce3c120bac3e3047a08941d38ead0fba005c02a8175079a25ac2a6830f09f7162c0e7443380aa0f8c1d38175047a089475687dd0bfe007410d81d30a120c542c3405584e2269c1f1823d044a0e9c02a8205079b3ab43ee85ff002e021c285821a80ab09c40ba81ff03a20f8c11e8225074e3b047568ebd1d562b1c3ee8ebb01062d9c75b83df1d72111402a8433079a1fdc3b68c4504d226721f1c3a71d6a089c7f587dd0bfe003c00b8087043615442ac9275074e05d432d8735002a13ec19f831507c64f947828929118e24322acc551074e3ad41138feb0bfe086c3ee8087010609c41d382271fd62b1c0ba90270ab2157c1028d311be234022afc3df084240822acc3a7204e409481184450866267413489608aa30e9c75a82271fd640a40ba89a712d6153418a85bb11be1b1c816454d8bfe086c3ee801d12d64e34284c315061e00541c581991231132e74685ea874f14240ba83a7061e08e411b8a7b1e3e3c945638f1d099608147268d310fde3c6a265c1ff1d9a174426585f2874f142411c823b046e057453d8f271e3e3c943ee801703a625ac72683a70cb61fbc0b080150c6a18cc78d872b07b9148e1668d308a1308e411d823702ea29ec7938f1f1e4a1f742ff8017010e086c2848271134e0814285c4fb0cb5142611b823914f62b1c78e85ad03d6194413881ff1d9a17442f584cb90761d7c1e68f1b07be102478c43b9855a40b20bac3a30772142c71885ff02ea40a428484ca8a170e8c1dc8239047605d42658f251e4e17fc284c5090a150ee6291817509ae40a4105820300ea0e8c0ba8523190e0ee426b452382ea29ea1dcc4cb0772142e366859089eb442c32d43b9a43e0ee4270c167039d05d611e8225046e3ab418285ff04361f740438b0102ba135c2708509002a13d4375861f040605d40b385a28a13057427ec6d90db616ec4d844fb82ba1cd407588e32556185a27ac3a3060a17fc11e84cb072a08dc4d48ec10d923b14277c5bb0c5113861d189a689b70a944b944d7874609c2265c4cb046e08f475944d18162009a265d01704723c22209c41309dd12d602b9376895b170425588fc818712b406189110192242a061c0c3018a24b2256c91b12ee030449a447385520ab480444578552400222aca51148a43a2220cebf207e400a21ec1150a15)) (q (ReplayFast.packedGroup 6 0x42c010824d013a002c57281c5128a056436d86970a1604620e2c0ed0042054c477810a81ef35342dc40ed8042042c005831501da07fc9978dcf073e29448df850526a219446d040ed82160c5400a81c500160e7c010824d013a373c8e080ed241a08448f183eb0786275407b8387028a0f1425888ca81ef12dc46586c726a22942076c20500422b9412b91c11b9e07040858315002a0714005839f25e6093404e839102b20fac1e083c301ee0e1c1e280fb1196075c25586710d3e168c9c087cb042e02ac01386c101da134c1e8850514a10846350823f1195045629c81150a19056606180db070d042e0858203037a00841948152821708446bb858702b207fc9978021001601dc2b1810b02820e1c0628fc123c609d452884511ce1042e126809d251209d42748fc10ace098c54d81630215159e126809d0c7e18ec2b2c11915a9158e572824d013a002c1bf8377042a0cdc29d8ad50da6098c4d881630b8e0f048df8fc109d209d229dc24d013a1b44071844684f3181405542118042480c6e782110d9a054a108c01502b207fc131800b20c2480c126809d0b0e084427584ed1f8209d44ef8542842305642c3801503fe098c0b19203001613ac2768fc1270609d20acc021040a082c0e081bd037e470457288cd04ae49f42c38ae5049a02741c8800b02b203ec1c38135028204ec94480a5042209d435984e91f8209e49e6913482b32b94126809d0722002c1bf83770dd60854055826902b249542e383c101f640ac1c3427593b209d44d2451f8ab61b6a285c21506f910e64c08a1109da2c3a1e2c6c701f624921c3c3871d2609047b142698da202aa019c01d27950086126809d0066008418a937d0406055c36d8163036607043238810804300cc134802107be16f400583c50c4e10e43898ad4878b07040de8c57078a0ca44a14439849a02741c8825f0c4e17842ff8158806709a401085bd00160054313843925e60dc476184cf0382315c01944cf8fe2097a21cc015001600842de86270e1e0e44055871304d2480c21c824d013a07fc18d825f0d7a1ae404ac5ff0b4500ce6788942804309a401980210016189c38986da8043002c3138713001607fc18a86270e2e01dc126809d012a00842618ad5097202cc54d40958ae2097a010c5870016189c38b8ad500421fc41b980da806709a403b824d013a002c00a8095040607040de84cf1d86250c12b80330a16147c313871706e248349e5801d01ae130a28fc23f241a030c06d8f5904723a6a285cf170472407a26bcfef044e3b0221cc4390d9a1b2c9209042899f0054126809d24062d0c4a18257006610e640682391e261b1c78b4095802a09a400581ff04be1fc428f801504d207fc12f800b0fe20cbc131809502e2093404e8077153601d49018587063635dc17186b9242a10e465d8fc123a2130a21cc00b0aaa10e425c80d30e2e0dfa21cc00b01b60dcc313426987d616f410281bf0382002c13486270e260f1456a84388997088c11c88d288734a14126809d0722052437f83e8878b093404e83910bfe09642c44269840a06f4105839100160054313870f0e2e02ac3548269250a46240b5816306360dc48a6850d079e15cc9aa83c51ce2002c1a287510c9211444c48995274a27421e2c3c505862c6c8b28b08858711444be42698b7a33c211fc23d138624fc4bb423d9d52278c3428ea9130500866bb800b09863f040628875065a008424b84911f9506be38780aa821f03ac13140cf847a1b34365914680db387c067402b8c521b942d14029824235c2005c02b001648440d691c50b7e01b2005c1af0052043c915800b0056082402089a7234a16fc32e41af8052043c915800b00560574104823f008210e42c291a50b1a03ac12781ae847f057426b82632386055a11ed1150d8e444211dc99106ae26aa0bbc6c90b5205da087c029001600ac10083f500da16fc8d2800f04761f74087423b8b7e135c13191c3275d089626783e6805300a41d1802b07ea002c18a8201002a01b411f810f844a08ec087823d044e42340189088847f16fc8d2800f10321f72036c00b047e01b4285823d0482451401891368053002c015815d07ea00a40208201234a16342df80eb087216140d7824f134e2b1c29d424f84c62a6c0b88083255e087a014c02b07ea074400580290aca00a401583f500164cbc21c87690ac501b674382411c9900a601583f5001616fc8d2800f0052132c3ee8225021e01b411d423d9e4a00c478c406d809e01b43b7879d047a09a412782c3126108f649593d301223c92112c225047a3b1c7718e4700623b7a265c02b0b7e002c0ae84cb235a0d3443c44cb805616fc265456588722b1c2b1c567047f08fc11e8e511e9a3b4c79980318d8a09ac018450b9d9a090483144d9811233b211dd047044e3b320abc63f0475043e73a82271c99002e00581570056136421c81ab035a003c022858d043e043c47444d980564aa4005c157005607ec0fe922b001610e42c28563134e2b1c1fa857b0f0e13642b2850a8af74b8407586568ac700ac0fd800b0b0a10e40ab922b037a09640d7450b9f6203e474344d9847e08f475380f91ca1002e26c802b0b7e055c0fd922b03fa002c6cb91a5044e08f400787dd0b0615ec3c344d982ae0704940815d005616fc26b834d0765135e0b581631b2e) (ReplayFast.packedGroup 6 0x71412b82088387086410d800f0b1a46920abc00b021e02641b8802112d6081410981c3233904be1118326818b4d944c54031804225ac08780990452002c1b8838b062a005446f825304260fd40fd8157018a4b84574858d0062086c097415780161c5c2df8d9702ae189410b823f0bfa10442158ea0842700844b5810f013208a4005837104e60e2c1028259178a1c4c3878167039e0e2426588cf044e271a04cc02112d6084c10583f50131084e010831f00160df4313827312d6043c1c5839f062a090400a88df07ea07ec109868300610c7e4f0826b12dd04be363812e857b248c135890e84e74ec44bf42679e5a49a212bd2e1071213ea114c22904ad09660108205178a2b9210ac20902ce0852075c315005d02b602292e11bfa035c2c6801d015a02bc10e80eb0685095e4bf8923018224f2120c10f07160084005820515ca0cd419b80ec845309ac9394215841608242df8bd08427075c90b412f842604bc7a64213844e090484d41cd861e082a02fc00b0e1e017a087c021134d03b60b381b8813315b4104405f8366020416a8313002a02aa010d2810756084c0108015021e0c440e6402180be00848e280ed15ca085404c421381da017c0108627238a2b9202fd28100bd06960d284d703ee390c1138e5c80bf017c1e2821309160856076839100161c3c3898189002a097c8c480ab02c60b548f74213804246bc076862715c906ae30e861f0e1e03be08580aa81d71ccc19982de8133002c04c870f0355017e0768021001603bc0758ae5039a18dc8d692870356017c3878374839b03b401080eb15ca002c04c870f0e262b540d5c39104be462402f825881d706b40d5858b01d600340e6825e81332f0442d809882b7467c1f440ef804203b4077801528064622077c0ed0042002c43391ad250e017c0e6858b0b2a03bc1bf826723ad03be01082f5063e03b443391ad250e017c0e6858b035a250a076c0210a160e5412b800b01da10d400a815b002a195c00593ff00f2003c01f8041070e03bc1b7920d2802087c4ab80bb0d06232a077c21307a603ba109c90d04e6248a076c00b0042142c076839506de084c31d81d3043d084e010850b000a084c0adc017045103b6010850b238a0084285800504ae002c28681590ace03b41be8a4f02b60af4109c07900860f82076c24d013a0e4410a8213066e08a40ad80ab00f217844d8804301d9143612b80210a1910d64818189075210d4197818b0e160df2286cec3063a054a285c257091700848d7865d1b9e470452881f7091510d61d48311086a06d2245c65112a50f4e0609400872b0eac12b865c821f18fc087425780420e4400585ff10da1c3c1e283712796005c00e8257069a33c47e780eb01561fc412c839512061afc91288a4878b4a041d5c02110cd0e9e4fa9155155d0dfe31b824d013a0e444d880aa84af093404e83910c6e187c12b917c865300141f0425982ce073212bc0ab02ce042c0e640bf829a02fa11ec5fb0dde168a114c00d0ab106a632186bb0b4501f603e8b33166a065e271891a80fb01f427484df167900869408020832b16f467d4119a65649a2014d087045244c2010c02107ea00a408c83ea818b031412081a8823301040fe883304bd043e126809d002a18ec22385f080630f14018824104b245e2018cf351e9e00c4729402980524bcc08c802100160fd412b83290412010408791a5032e058c2d285c306e20cbc9be81d11d864a5411e81950482417c88f912f0ba200dc1df87e7107a462c2f541959d963c047858f131e2a06542e88663075619342f5883b0c221e42194c02103fa157a13ac39104c201820d4c50d035239640188fb884b341bc8b180311d21095e0108ad90abd0316062850c849f26b422789be837f14e49f941a99d4a09047e6402980420464127802900160dcc91783f51ae1065e126809d234a163407583d3043d03167208e9f00623a92014c0c500160de4109802102320fd401440c580160de419a8215049e161c6bb81190042093404e81fb038206f40df82570652065c02281a90a0a168c0628fc10a8609d4348850a832f084c005832f1aee093404e8391234a009c2e181970aa24a52127c02107ea002c1bb837f065e085419b824f001a01040d4825904124cbc1d3831b0a7615c21d3c24d013a4d240858015105e0b8a12cc021049e06a40058377042a093404e8391038209641d38562849f00840058377042a0cbc08c824d013a46942e180eb0ac6122c100824f0a15122e01091a501d6170c2b18263049a027454d8019265e162c1fa82090ae20c6c2be848a8ae31b4c37f83e68ac7046401081fb037a142a2a8c505054243fc1208f008a1b3a541208f6a821f01040fe810f2349142e36d9203168617a213ac58704ea480a282ce9b04823ea21e2d06f04823b5213ac4ed04e9055e2df85990789046608c80210b7e093404e800b234a003c1e2850502ae22ac8f7450583f60c5400a825e878b16c41b893ca8783071450c80fb044e392a11fce9f044e3dda10bcea3044e3dea108c499093612548af41c59d36089c7b941198042002c6cb85bf049a02741c891a5002204641088157263246240b58163038a47440a24211823200842df81fb0aa107161bb837f03322c1208cc0210b7e33c2085c6bd0d72168a076c1190b8d008607682030382)))) (q (q (q (ReplayFast.packedGroup 6 0x13fc252858d080a00742c78476872b01dc03a801b004d0e2630f861d0036168a0b3c1b302cd0e1e2fe8620864b123c192437f86e648c217ac47b11e908e67aa8f6f045a3a62095c8050cba074c00d812b06fe0f7c02185bd078e01e4413805900b608e407b8575079a0e4a11cc80500361b4c348823884e30054073412b900a19746ec81d300360dfc02184f500f2016402b92ff00b60b8467691c303aa09c4912812a84e30bd4138833686ff074c32d86350ff20df600180e686f7174420043758b3e02bc0bc4337866e42ba073c0e7075e436c20a8ef486df0abc1588faa8423000c7aa8f93048e3a62014c491005106de10881b68053125c014436ba1a63fec15a8f8685b70b7c9db87be813302640ce82da86ab0d5477e928d1de90d561aa90c9085a43a21aac427084243421a1c1eb22490cde856840f1dd50cd65188a231466281c1da8a2a86070c0c59c430b85fa0bec525419b86162a842968a92825722fc0cd882709aa0f640954333816e0292195cd3b085a2fda193c01d022e116218fd0ab08423baa185c52f0a662daa183c31506f503c607884d4828f240432b8631028d0c1630f88e50f96190a180c65b0cba18cc2f889b90e26057217cc30920cd0bde5fd8392835306a405542c5817a104a15ed20d06350ade4d893cc821f26c40878707015509ce199828684d71ba40554267801a0f720b3c08102cd05f60be8728822b0f5c1ec811484b305a404687be84af0d5453b42458b761a72120c34906c229d211fc38f0f7e009c05280b705c5053e2dd8c79029e09a211cc80514ae0e4a050c0a11cc108ce00b87dc845326dc11482f9060228da114c229130108ae55f9165159508a61858307141d089e31b8b82844b3bfc804822d20f9088e5ae8eae842f3fec869829f214108561ec80268427181c10d41ed84863c520e6c245048e3c220e2c00317ee34ec1238c7a835b27d44fd82fd1409061e0c38003143608ca0d2c65f06c20db41aa8b2c832b3e1415a90c4831f000c675822b18f50626001841e82b3000c0ac8189048608c47f3418980060caa08ecb010239056600192f082af000c8548eeb04863fda0a9c003060a3fe477682472185053e38785fb0c51051e2238ad4825f187c1c9411d800633ac9968bf6820306cc04081cf07b61382073c3af0842102477940c58b56169c868409f80763d5204cc10b05bd021e043904480bf042c171402984223f2a010c2510c49002e93886d50d6a073a001c0210052000c32e896a800700a432e800300be00844d3831511e6002c01089a701320dc402f8315128a00a41018ae502b2229c5e2409980be000c01089a7062a251415e8029001609cc1be88f300162b940a9832f05d2240c062405f8052008400a805f0cae25aa02fc0150052196402f80030052008400589a7057a237c906837104e608a41818101061e1414205873103fa051a02fc0150cb6000c0148021063e0af446f805f04e61a0c181840b25be4a5202fc0030042269c1c588df063e00a40058ad9061e0e7c062827301ce1a0c04c836f04521d5c465838701763f8416240298036008400580290e26027c4b5861f0c3a043c010800b0052027c138837125a6000c6ec871300bd027e00580290e26000c0108075013e047418a818926061b5410186b1039d047604f800b00521c4c00d8021134e187c30e810f93621b4a04fc00300ea002c014870f0e26006c0108015023a043c1c5837101564c0c969820302ce073c35c88e5013e237a08ec015001600a4172810f241a0dc4187865b0203000c034802100160d1415e88df04e608a406280e5013209ec17b87c10f7a1e0c3db87cd02020adc0a7812e821f0054010865b134d00c62dd86fc805300c431340038052000c32e40ad8c621592001c029015a1874010800b000609c41b8821b0c3e06b478281a50e1e1c4c38b838b0036043c4d89381015618d43aa83ce821f0084138800b035a0dc410d805f80be4212075c94705d2243204fcff3021e1b244a1405f821e1b1c7f940038052017c1c5801b0042002c05687130e1e187c30e80eb002a02ac08582150052017c00d80ad0c3a187c005871301d600541c583710e1e02ac010920d0e2e47741cf8157040a0fd48d2800d001e004404f822519da029408e8507000623942ed83e682af187430f838b0156042c0b380ed11ca073c0018017003233b441440ad806200a202fc55f040a06cc040820b003600a4010800b015a1c4c387861f0c3a017c0b385a3039e005c3ee8ff30de61644363810f89ae088c11c8ee2815b082c102801b0042002c1bc8bcb07d616f40ca8629047a16741b58c99059a2e4a018c65b2302063a014c0210016043c018818b06de483431380ad075225ac139831f11be0c3c0e6868303860af4181802915d20f0206bc26707cd02b60878031241a002c1b7802112d609cc062831f128a237c0738099932e09ac4ae4031821e0084005803112d609cc18781cd01320dc40e18229057a02b418188df1206062433781ed1f9d02b61fa81c51b2e01149708ae901ae036c40d858d003a21bc2024099821e00c4010896b039a0c3c005862706fa0c7c30d809911be240c11480ad065e3a9c1138f7c813325ac1878273001608a415e80ad06061412018c10f0042002c4b5827301320dc411482bd018a0ba40ab81c30062) (ReplayFast.packedGroup 6 0x90c3668abb140a29b407f83611cf112d6954815680ab0154271800325b6061e0a981872422145202ac4e3074a12d402a92a9014101560018055218239e485486cd01fe281225ac4b51c2e054a25ac4e3074a000c28380a109ae48442988a95096914c6050921109c6000c2618535030e145666c83a08a0f000c02a90c11f0a141c85444b58006142485490c50d96270a234d18708d212d4862441b82160b820f6ca0501fe07b2124c363069228a20f6ce811cbe091c72441cd839a106c0f6901c822b045492641cd883607341244505800610d2276c2b1221d138e8d780a109c6254448684ed12a9138e282890d0a0a0f2c28a84e3129d14564a8850589ae1b6a280c7150959135e98280a0886710cc80b44b585563fe2235c0b5051511a68c390a888373c2480b824722251006144814d10a906de7e289b5092a26ca014c029036d0ff6158896887930f2481343dd90d20ff41ee43f99376246c27289c287ef256c4d243dd88d645742138f2e879b1b1c1bd43b79376065c4df436990620da21c3c70701dd0d7e0b483cc83ab130c0ea84be8667076c194c435130107d60fa8f54816b02d419942c79f0a42e486282c7213d0c7e864808f20010bb64be891109c625e213cc27907fd0976668859d0d55088e907832083b70edc7fb8f83056a42da0eac50108f1074e13c840482a30abc0a8409383a63bbc04990cc83a7074c214842b1df9074e879842d1df105e63ab832f02a5054614e909e8257173c1af87e482371c443134079864204241ee4057892212647c74005800601e400290e900ae0f7c87390d51dea010c08d842f21ca156c875800921c612941cf83c680f3015c08d812b03b101664d78ad480af0ca41aa80051bb2400402b90af2192439c1f081ef00ba23b403c803f1f15015e1aa80051bb2400408d81d30036015c095817921923e2c24c8c7f0fce20f42fe84030aea439c1f083d100b21b0c1888a49233e414202cc5fd08060c742a88a0880af0ca4002805702120b9477a811b02560d5424f85fd21ca1f5436d4057800a42bc1aa8321062e1ad4095841a800b046c0958057000a4844021805903a601e402d81db0242115c9128aa480b30014021921100ae046c09581d300f2016c0ea8457244a01641fb815107f2114a0ecc5fd04b90166002921100ae010c03c805b03aa016408489d301d703ac176400582560764111800526a625aa111c1d30036015c08d812b063e0d542828dd90bfa114c11181ef08ae489429d81090ade142c23485310b2e31ba111ceaf08423fea0ecc11b03a633b4001835480af15940ec804307be484408d801b03a601e42b18057080107662b28387062215d408d812b03a6471422b856309ae4e6c1f08005044610840ec4401889210042ab8ad488d317f42b3885f09850e1e8e281d3062e159408d812b0ac60e1c28a846907be010c1e380790b82015c25a4515800a4d4c552446986aa1ad41c78514870f006c08d838707be010c2008558870f046c095838710ce0d521c3c1d30bfa159c1c3803f08d1159e34b87d08acb0c842ba831d0236074c8e2856302f2159c2b2895f1411159e1ef8cc901ed1596095811b0aea074c8e28563003615441aa80f7000a33222a8c551070d158e3b48ced0ead09e630082788ab34a4422444018c0218f42b2417988020e2c2cf818b02f249d22a8c5fd0fa216ec3498707131a03ba297c0430ab512d656a844888e73e2486c82b32175115e4a8845112a50ede2398f5505563e520fac2b32011079e0fa81e720710be622b8f8a845314bc80241ad876e1f42084c229035a0be40848aba88331a5c36d4195832a3fe21edc0b30b3d0d0e1a19018866f02c44cc411ba38a000c08d406b89be01aa115c6b507b5046e0738043023615d411585750642252419b422b8ade156c298411b881a04ac07383df008601e402d84b500b216f408d86c302e60f1c8738ef521aa400486d905108322924872883b094a1d7c2ae90e2823716f400d811b078e33242698a1f063a12ac25281d5086a08ac56745438c0e180c134453b88024f548f1859e8a632b5436d8f2b036a0c5a17fc2ff123514be7c882b521f114b63888030858b0e3c35a8250818f0b14063451580421b4a20dc6d90da60c5c1c78020881b106c20685151df91036213840d1de5106e77a90db083643a228ac40f21c105ce0b98e70823722fc2b5811b1095143677a90db0832439208dc50d023611342f28b5a8a1b3bec20790de8a171f6c36d45078d9a03f450240ef871e03ba282d0cf1df6108487344fb8df6476a26bc8d926a5132e29f814a894f1a1c3ab44699b9201e220bc469082d128e45b849709264332245c531147e126c87a4459a0a2435485185af21c5113e08e81af02b107660ec90ce824b049485e411b889e046a21acb4121661b1c85b4415931a1122208c90504c5090e77d900504864302092cef51f16049420840218b760082209d3cb02b1104686490a321d60b1c7c541d9a09e07647fd44098b163232200c01124910f9e678815886eb000c6b1417986ea04d40bc43dda15a3bac20a90aa87b70c4444743d3a1623bac21590aa879b05840a1436580360d921e2c1f70bdd0ece00d83b284830d6c12040ad8c6602b2163c03b058d0f062538ab0876b4e5c54d43af894614521d5c0030ff509ce33b8272873f)) (q (ReplayFast.packedGroup 6 0x197209bc24f138104ae1598108824b08f49ad412186ce09041a78a8081ab0234013c0d501a6009a03cc5ff13de4b4a025c0fd01fe395a019c0331b2e01e4313804b0e62167c00e80af247a104a025c0331b2e012c1f5408392ee21d4468814d247a019a019c03301060484907800313020c8421a412180664aa415982230105045e2b89056810745a401992a906d20acc18e82d1059e0b341b191df000a14ea019c033241e020c8b440b785120a1c05b92328107020c0198117071601e4204834d0c4e0da4159830f05120a1c0a68011003a02dc15c923324de33c42ff821d0b4a483c2a589f114b61da4090826b086207fc3608e55098a0f44001836b04522c8c239812b077d045e1c58409069a045c2df83f526061894128896d0d82133425f41178c4e0d341b482b3061e0a24143814d016e48cc67885bd097d00ce0198083a606157a019c033009716f41f340338066012c0018a9512ed019e120825715e5012e31392f708f600cc0e880790986012c506831b231a3c2c0478eb2809700cc03c804b00060b0c092404b871e000c0c8834d0c4e012c0ac85ff04060b3c16880670469012e288838f0586061430582d7046a252431684b4806701e41b482b322020c6c025803305660c6c1b4862705a20d3404189db0e3a1bac145801d2796113a041c3690a6e252c43a91cb07f100ce02582b306d20b44167834d0c4e064408b8137010600cc1454083871e0ce414080a501060e5410241378c4e276c227411785a20b3c1c7854b046a15f403384291ad60a2c235801d016e27c421f84028097189c97b82b306d20b44167838f069a189c0c8804b0bfe019c11a84c280cf0e3c0338e0308d5019e12d8fe080970da41a6862700960cdc145404b85660da4168801b24660a040b58117072a012c013806707b20752045c42b09ae2c3a03cc627011636ec03c81571b2e000c0ac8cf1245e16f46b1408b80f2189c90681571b2e0d349b387a71906022c4338005064211a405083a6811733c42de834d0d4e4d9c6cb808b001e00fc137408b86ea2b1c04588eb024101e6313920d02ae365c00d92bf026e04f429f854705e6114c03c817b1b76104a0bdcd97069a189c9b380b10d4e2aa43d3817b04df127c3ee407990ce01e20abc11f069a189c0a581430996151c0ab85bf234a0fd43128cf1002216543d38477051649d41d989a716462bd416341578c4e09bc15e81568213042421c415784de189c4978a0d02ad09be313826f083e4834190441f8c4e052c2a285470996056421981bd265e000c0b9841e88670d343ee801d08ee125a137c6270296151449782b30b220acc4c08203037a09ba1dcc6c906810e5e1cb8905231109be137843486df144c52c42b38566161c1b783b91eb50dbe15382a51ec90ace219836f203e0acc7ac42ab89da235c15382ab204d16262c489648b230e9c00280a089db235c27690188b131b2c36691728b0b473c46a451d8b0a14722c3c2a905460aac7d9429ba15242dc14d909c8b0b16147ca82a52189161615382ad1f09160e53b830913cd147685490b705663e0a086c5330a390236086808c8afb0e3c16882508af72d3c87144df89be283a1b1c17306c512d64be8653096911168da8e0b0889141e283898d0f4515c67b382b51fa90f367c590eb2002439c82882b5079915b60b98d24891f43b47c7848f21e915ae8d58efa86330e3c18c416f827604d40b745678a0e11222b2c38d0509027e63f809f077d158e073841d0a6e114a2a8c1ff0009085e1b586a7042d08fe25c855108f1019e033823e8a3b14745be4559894640ac54a4551912e130a158d0bd21d60ac4800453b826222fa260d1510981018603082628a7346d40b94299853205447fa453595f22cac1a88a868a630b5418d4445888a110c04d8adc8a430114984449f837a081220ec41d251e439220ec49f1dde107477a405f8fa602ec02f831a8a330ecc0a1c16b02c6050a23ec47d21951456731900121ce07c473e450f85e603743df80b105c5141e04b8ab289d72cdc6c341a98352135225ac38315f90bce00782f2867712d419d44e78dd223fa271c019195d0cf650b833c89af144c58644b58922124c89c4497a3962822089cd6b1296044a19ec8c522be11fc8bb433ba286125c8994113867a0cec33a81128857148428c8b168853252c6b5915083531ccc39d873f03510f2613085a286c70d8c1e443fd95aa06641b442c3858625fa1b1c3fd207a0acc7af42fd8a72143a178c14124a90bae17582f105fa0b9c5924207840e0152175c2f1163e0bac59c42f193022be41788aea84cb020c13243498ec6196a12cc17104b1090e1218349085610b489643499e2a10a4788423b84760d8c1a444658b1e46921a4c9ab0692266a1abc20900a909261248a3906ae288a1d2c6930d36168a121d11f223a10bc78541ed8c6e0ed20c3c465097d04264c084e709d62852075ce8301f63e9202ac0550db2442c36d80eb07d616f4908801b136217fc32d91b702b103ae2718055235e0284912846d01d6102a048c0911269015602a818709c60fac90880a1003607b431392dd021107b62de856f07261c5c5fd418780060fac90880a10816373c36681ec821325544a684eb1219015627183a500aa042425a405589c601546bf8003030d015627183a500aa12d48d780030142) (ReplayFast.packedGroup 6 0x9962dd8386844b099410e401f8c62007a042c405010a0ffa0bfc17f0302245a071c015058d00be071802e80ff16f403f40ff83f21b3407f92388327000c7ca40af83a20012033c2250062187c30e801b07d6019c38383a502ce4b541994067844a00c415387170746151c38683eb0c3a006c30f8193074e12fc6cb859f0e6202bc805833f00ce26021d3c2a7044a0fac01884a90c3e4b5415bc003058d0a9e1128031054d08961d38d97257e15bc30e801b0c3e0adc06c84b706a6196c31b86351212276c275913b0a1a4d7410bc2170d8e0892153d2dd0c3a187c00d82b706a647741c98435054e361c9ae850c874f0ec41d383c30c3e469430e801b07264a041d98cd71a610ec61d383c30c3e469430e83b10767006c15b835307d20e4c0ff8693058d0ec60328348874f187c1e191a5040a187400d861f056e0f7c96e83931cb603da0dfc6b7037d0dbe621848d1a550a9e2cb916d09b2105a14ad09f218a0a54854429b8a4e0dba147c49108f907d614d828f054e07d21c0c38f0e7e0e2c1c040e9949248d407442478006110477c824721e50e462bf857903f230da1c1c07508e90c9625886f0818303ec1924025804a29a4532402581820092168c7150dad0666168819886d719842b4402b8bf600aa1a7c6db0bc50c2e0f788ec80d301a41f543098d6a1b5a0fac003214d06560ca83b103e9007e1f1801e8607246c184830b06050c264c0830915f108864828220842b03c410a43398036004400c8ac8866f1bac3a54087810e0512199c2030009086610f82190b2a180c1c88148863f153438c406780ce033a18cc38f275a0c6a16ac503019d0b1e36d8332857b163c2c584e319310a36105805480db198c053806c850b001473e40dd800a0152009c01300460372130c75702f21324142425ba396135412d8d30845302ac168825283ab3abc72481f11df5027e16a809e81070a3404141bb82823cac38c41ad804e28220d4c0ab05aa13820c7d2a50bae29c20c3c3f5163904862e881ba817f221c78740b58716222c18c40ad850a0a1c008846481130224201409f968a02aa041d0f71d1e0774836407382da05ac05a888280c30484033405fa1a2023c803403180360b1c1f581ff00c2007c001805f0b7601cc01886b307c20f440d686f30e22272c2b7856d067100c62dd8031269a1a8c38981a880e7007c03080730d6621ca039c05f0006007c030801b0a5a00c434983e107ae10ec6b1405f80c2425c001801f00c20b1c1f5820100ee07fc0e8801b006601cc2ac818701060f441a7813700bd01ce16383eb003e00cc0018061040207fc0e8847b030e0f841a783d102e6017e1e6807307061cc200fc2c703a20fac0ff82010006007c030801b100a01dc0ea805f0b76027c2dd86a1269a4a0438983e4813f0e4c3478bfa80bf02b440286450da62a5402f836b045221043f5809e815b29047fd85ad219d017e0c780bf0d8e270a00fc061058e0fac0ff801b003e098405685bb063603cc66b812f00bd0986030800307c20f4400f886506364c5c6c380e6830f26040c786c7017d007e00d82c707d601dc030880501e207440ff82010c8a000c23d826107c20f5c1c5830f062a15d41288187003d085e7349004803f007c8b44187825e0e94906859f030d007e5fd9347042e108400f40f1803a119c078401f8512007a130d0e720a2432480085d11482357463f418fa00a023c86740bfa1a6023c804408380ea031c1798cbf07e101d666480be80c30b1c1f5820100ee07fc0e8807507920c4c18a83a707c2000c03091bf0ade48641a7815f02ca036c04186270e220ff400e856281070d3c31387110105018600186c300360c7c31386f300c216ec36887130e0e0ce4580818e80c34eb456a8f2b04c2018415e8559076d0c7e161831f21ce41448649001077a2b6a15ec34d057a031c1448159003a1f7215ed30907c909d62b7823f8e220af203ac2c707d6080403a81ff03a2006c1d992dd07920c4c18a86f3279a293c34b83e1025e1cec37f8275066e269c23d801b063e031c1f28717097208fc2aa83db07f60b2a1f2c07902b10f261d982c707d6080403a83e106920f2438985bb07cd0f2616383eb00ea0ecc1f0834900661c5c1dcc00308390c7e161831e8767189c1d3c2c707d601d41a483e08707050420e4229822e3e7411441a98b3a19b439481a902c238920c7c18f1a210d8e14b8f80869f4b0c313408b81162be41c18b0e86874a949264337866e06620a8cf8502a23fe20ccc56503310ce612883c8815b02b432d431d869a4d9a13ac27504c50b3e2dd8bfb0d3d0b1e00283ea857b1c5c01942b99c92079476442ab984a27aa137d0c909323e2a135c10b0635079e13581e7068509ae873900103de42ba12dc73b2311095e49d85271281038e22389b101c5073e0b381ce849f400485e82af1f1503568c280d4821b043454f8aa10a362a72111c22313a2146c4ee4241937e112c4d6423d8a3a260211cc5890556260211ac5831301088e293851313ad078e237839483ab0bcc65f80f0838b29ac27489e4832726c436c4085810a10520a1c3e51c160d5a037c4b10325001e3ba800700dd02360a1808c8323000c11c418583c60ee2086c529021905ee00d84108137026c986411d823a07120abc1a109a102560cf8094829b126430c412f825e))) (q (q (ReplayFast.packedGroup 6 0x21c18e82dc8213036400980030c8218dc90692990be228340b990ae81b3009c08480d902c63cdc38c4163804e004c08480d902860374180801b2532019c26781c1057a28220a1c6eb0f650426013801301ba4c6c0de9255139e0dcc26740d9804e004c06c831f01b2004c013920d141a090c1fa840a81b303641b980dd241a06bc26781c1021228341a686c100264a6483d8173000642ba084c0130db5036600980270e4200ce4e786d70065009e94080c7236a009c2a3929902e606249ed8d7108120d346cb85bf0a31031e29f8ba5250a0eb2013c71706e6151c29f91d726560eb401393db1ae1009e94c81730e2e1152009d29901b20dcc0848027265605cc009408b82c60cc413140138026022c22a402782120364009837301164a6422a84a702e5004e06c83730116009c009920d25321c3c0a1873b0452000c063831b0d7e23520a1c10901b204be0d780030e2e2bc420e410981b20dcc0458027241a042438b861f0c3a04bc0d780030c6e050c969850d042e1c9a097c01b04d504269c5865900062dfc31a853f04f2103206cc0d9004e00cc04580270036483432d812f25020c6c0ac83e50506048a06cc7211e7e022c0138013241a4a6418d810906d20ef424b408b87ea2c7406e4027804e022c1fa80308117000c013801325321b4c37986b10712022c38b819505860622045c0270062009c36980dd0d621bcc1c4929900262b5418989cf06e6094c06382c309161acc90682e503b20b2c06c8479097a022a06cc2c300320ce40b1836502020f32069c6eb1fe1009e06e831300264a6456a86d30d321acc1b98253030e000c06382ec8027036406e81bb0402054c06e80d903760b4c10081ff007e097c00d920d2532050418d8b7f00261964069802707be159c0b98454804f05045bf803f04be004c06983b5003602040138373241a0fc40ba832d245e086c39482cb0b3a374a169c6d304bf0bc434c41bb81b2097c3a480d90376097e1f580d905a604440a9417584be05d2169c0d902820b4c1fa83dc85a7036409d837301ba4834102831b24fa0b4c0f9875682eb269c04940d9806204442de92bf008e037400d92990dea4f0406c847b00ce034c1a681d919e2141c3d3800302e64d9c875900121b6428c87290e30a4a202423040dd81ba483418b817506410d2606382cd03b50aae8008f8b0af643aa036c03900d9050e0448142837f196c0a1c5fd0c6a18dc1ff81bf09fe01fc31480310b7e0d241558142869300c431b863507c2092419941bf80fe0ee2044c5fd0036187c38b87130cb618d431988e307fe1fe404484eb264a06fc9fb8017069214f21c6c1fd2001094630e84fc821f13d4432838d0da209442dd801b0d1e238c087438d90ca1b4412884ee83df1b340f79226871712bc3368acc870316ac1df436f80060f521a5c3f504150cae1958a1d05ce2842195c2fb05de2baa183c0030c25064e24783071f1a121c0c9417b838205ea18cc2cd04e50c1e2478489094243c20b7c093174a0e82040c08102dd08a60408228813f020404f41a9810206a20d5c0810355074e04081d2860b02042a14279810209e2010c08100410af60408304835f02040d7410f8102043a076c08101d909a6040826880c7020403142538102094a128c08104a107ce04081f283d302040f441d78102075a0dcc08103710ae60408e72829302040a440cb8102032a055c0810155029604080a4816f02dc92d417ba27a05ea155c5bf0b7a00c410541df9712087a0eec167041104c632e817281070744002813105560ae40ee81d1255210b404141dd855604c40e881df03ee0774908906483bf0aac09881d1057a077c9088e6c857b04c40e892111d110ae615c82ab057a077c72242bd9c9e0ae690e82ab85723bec15c82ab03a204c4908921b255210b487b42b98556079476482ab03a204c4908921b03ca10b49549054855707440988e7f242239ec15c82ab085a3a02155c13103a24aa214ac1fb057a46ca124cd31239649a2112c0031f0907d61ef803082ff0204112417783ea0a520b6d0e7215e43ac2f18f8a82cb439c2e790d4828b16cc2d690f68193279406489f4800f0ad4003411d89ba3252040c003010102d60bf896705550206040817706323432040c1771a1a047405a8ba901020e341c7873f07160514688832b096e310c5d080fb279a09220a2c11d010219ac08e808102ee3434908838d02ca05b41c7873f065612dc5d08145279a0c1a195c11d27b602020bbc2e5070102060018bf7023a000c0408d4115d2000c1958d0d010235044f98d0907f20d2c2d58c430526029c0a64081869600dc001832b1a1a0fe42d5808102ee06146848841187631243f5836f077d0cae001834b00620caa05ac20101690c661c5831887f3000c69b43f18b3e0bcc0a084b8864b19bc19243e3805a03ec2cd43db896e1a821e4c04f15461b1c91a81e506810e7e33793888347068c1fa8ec084bb0e7c25283c7001e004412e41a383464dca003c039080e4ed40038798877b151c29f894a876f2154661436b8f2e21143cc8039056a1984400836a876712cc06d43b1808e2fc2110c19f044103c600880f0837f16840df41998e7606621d3c31300090e5e1b884f080e7057c039438787760e82009c0130a1d0cfe2278756854f006c1cb4299868a0a620dfc597037d) (ReplayFast.packedGroup 6 0x52a00cc00b001a16ec38987110036052c89181590bfe006433787f501620254132810b0762176401882e0803300342ff800b0e261c1c00d8dbb00f2087c00c80ab120e0bca00cc5ff0b761cec334817b01290036006800b003200bc0318152805f0034005802f0d2e483494c8081010e1afc506840a810f4a64005802f0d2e03da040c31b0d7e03da03ed0a5200e0a747c9400d80060034052406d86de211a031c70b015500be0068003014a000c017800d0032002c00d920d2532018c03e800f002e00743ab922f02962b24165870b08b6075c05580810da206d41e5806c81034c1c351821b0b82022c9ce81b705d6482a03ec75700c600bc00680190016006c9069299043e16542c686e7260e0c140a481b50d6601b6123840b04221254195807c80c705e46dd402f801a0064005920d15d20bcc0178063260e1d5c10f821d01160dfa031c00b00361a543688269066e086438583aa805f002c574815305e6002c5748019241a0dcc385813b01561d5c01782032326032c1ca403380064be2006c01900161c2405581d70a8e00cc2e183f525aa4694351800d0da206d410481cf018e35c2019c00b0e2a054a017c20b040a09a429840198016006c00c863d0c720e940178033100e0f72019c2f300061cec005853f03a6201c1d0402f8016006c00c802f0cde26342e185c1000605bc3ab402f8016018c00d80190c7a26bc320873b241a36ec09180330eae4b548d2800d005e0ae471b406386be1c5465b402f8032190431e873b001600bc104871506be0ae2019c5c30ead009e19982068033006401982030416009c3c48df30ead009e005852f004d00ce00c8033005e4f6c013402f8016170c57480030e6a1cec00d920d0f1232dc96f81b107ea0774104800d0022466c16f82b90c7600bc03140338016170c57487350e76006c2a389070f1232dc96a91a503ba0824006801123360ae200cc73b0016483400c878900661a5c18d806d15d207ec0d88cb70022230a036c0190f12002c00d8033120e016e0918756806700640018093253204c400c80030016155c00787f90a19006639d853f04f20062013c53f0e7609e46b8401980061032009c15105320d8c7aa400b8006002c00c814100260fd495f81528027009c00580190282151c00984690a4205da013c0190026009c6cb825f00b5009e00580190282009c019806d01021674043821b02b1021e2ce80190162002c09e8027002603743d3828302fe03d410540818a8e4d9c3d38ba507421e9c17987dc80db0f940a940338066002c00c813d0282151c013801301ba01b40408dbb041607a40b881f302b102068e586a680db00cc00580190a8e009c2ce86e50d6e19ec03687a705e60872036d1cb267100ce0058019028214fc0138c71077a16742c78dbb04364b840ac40198016151c29f80270026037490692990dea047c01989a700da1c5c386834d0a3a0b0c4bb8081077a11c423b91cf0022006498081cf0405020659183f5055501b600986db00da009c9068033134e004c0ed800b0a8e4f6c009920d152a0c0c905406d801601b409f8139004e483401989a70a8e14fc00980dd12ee0ca41688309231e1ac435781b908e2080c9ed8b2280db00cc0098027241a269c28e869900b71b5c194403380260374180800b0a8e14fc013801b241a00cc9ed805b01a6195c9c584db038618d46a2806300da0d5c170804104b101b60fe80d680b7002c2a380dd00664f6c00983010a7e009c00d870d0b7e18749809303001a003c10481cf08a609c4077403380260ada005c0270026037400d8033001601b404083010406082c02d814b0202038c0d54081801600cc0098027241a269c163406d801600cc0138013241a4a643908b7f063e0dcc32c89a703b601b404091510b090206009800b0066009c9068b7f0cb2269c0ed8193097a25da036c02701ba1c841b98013001601b45cc820280db002c0198013004e48345bf8659134e076c18f86f5023e283485890b71fee3e0c84e85b7094201b2005c033004e004c90686f5023e002c040872116fe0c7c1fa83730cb202b44d3849d010e130c1754087a15642dc7c183af21390206013800b00260374040870f26024c0c00681dd27a10206019814a801700cc1fa80810006002a040c3730295002e019849d010216fc0138013003648349809303196e0034008808713920264145859d0836002c1818096813312741c2830307a5021e8a891cf05be026435c85fd010d025e06e801303a2047c85590b71f0639dc2da80de810300cc0138013241a1c8492a8b7f063e0fd41b98659134e0202043c2cb08f1020624e8cb724160c0c26082de80c72834905403380c600cc013920d010e269c94c817321d243942178ef480c700cc390801316fe4954013920d010e269c06c803f010203b4031809701260f7c22440ed81da00cc390837301ba004c5bf9255004e080c5e2833e81db00cc013920d010e269c05240d9806603740098027241a021c4d3820b014b0fd4049406382ae0b6a019c027010e004c06e80d9006604d409d870f1b2e080c0768309025e018c00d92990d7e0b640528097035900ce0438013006503660a1802725a6021c94c81731b2e0f3a043c65b01ba2dfc30f806711e20ee2013c0270026037406c873b16fe18dc31d89db0286042498c92d7037a)) (q (ReplayFast.packedGroup 6 0x432401d826f000e43ac87385ab006a170c97190af01c61604828403587d6008413790c91f16400401a90a3053a02bc04740358042014480090c904de3e2c01d90e707021f9c41e87ed0f360fac00390eb0cde154482880831492208c361824f242a1152003c007007a439c363800500423e2c01a9001056a26042db849b03a20c4c203879706d6211487193b90f85001e73e80211f1600d480090e701f6126c00340358cfa00847c58035242200dc73e803d03f6439c04a9050807b00847c5867d215e1b2c15689a0806f008482580ec806b00847c5849b219200ec1f5804121ce1b1c1c080a50fce428c41e80bd052a414404183408043008408883eb00422ba40108ad921ce43ac1fa80368043439c01080350d861b1c87584b701320f6a01ac02108aa00f4851880721d64afc872860b01ea014c80090e70b5a348c01f90011dea00d40108455100e43ac05885bd008e03d4873884d104642bc15883cf0bfe0fbc04b832f076a07b40ef800b278900fe3cb8795108a20f479d85770bda1be437b80ca807b008407a80532002439c08085ad053e4ee442b88510f3620f45df8ca51cfa0f7c86a402188aa041c87290c900a6400463f87e7107a1fa4422803d01ea439c691860b004243ac05386c70b96173479d85770df21bdc036402180a6432480080f5011e00fc01090a3052e42f438980de804300fc0299001219203d48738c7f0fce20f42d680b125de06648288f9d0c8a008201fc5bb00a6400486480f5011e31fc3f3883d007a439c2d690af051a038c36681ef05220a8c077803f20a215dc2e48165214642f40ce8645016219bc051843b01c1041e02990c9200203d40478c7f0fda1e6c01e90e708aa041c857884d052243ac70690a2820f400487380f52192014c63f87e7107a115408390510aa20faa083d0c9007a16b42e88a491f3a029c36186450a5a43aa07ac1d1019b001428a405381ea4324397849108fe439487180cd01ea1cbc864847f21c6124402990e48203201c87540f581ea43ac249848121ca438c12e92bf081903d623d80470aad03be136808f21d60a8c1c590bc819b193c1c340cb8b961734036405183ce01447c54037a15e19f486485ab0e5e3bd401b83bf0fce20f40c2856120a102f6857867d069d029e33e90c90e5e0e0436393e680a342bc80088ed219100069228e7d01f2428c14980a703a2439c00086cd061a1f143e387b1107e0e4413e40018002414405e90e71cfa03e401690a30526029c15f93db08f603343bd877100a24354698800120a200b485180a701f20a4c23d80cd0ef61dc402890d5101e20f43bc87b10d9a0e44279827f098a0c8c08c40bda1ce428c14980a701964322000d0e705ca06cc101820921460b0414981d1017a03f4366830d0f8a1f243ce877f0002048205ec1fd20a2080485790a321ce07441608293017a09bc07e86cd07be0c3486a89a30f8903b636d816c81d702f40b68785001600541d190bd054a04a411a404b809603aa071c689262a0e02070c507054e092206fc01b006216f417b862681b3036c51680c681af21c453e87cb002a0782040c0811de901e621381a2802f1f7496980170dd601e4041409d83b22bc422140998016036a03fc56f00fe00c404c81d90b7a006c06c91d107d2189c08d80d508122bc4015898f212e4e4413383c6813301fc01885bd0ade4a0404e87170a820f1c9ed800f0fba056203fc0df0cb615bc8df91dd0e7618cc0b080d7013201fc6c38c9109fe135204cc0d701be000c04c809c81af15bc8df818d01ae000c21a86db0e2e150406d823c81bf035c36d82750c4d035e2dd80d7013a035c31340dd85660b544c040d9a4ee332a06bc7110add035611f862681a7113449940cb8b560532063c0031f0502e636880630d1e1a544824013832a29f400940ad83a200140ad8082814b198c1508a60813b006c17b865c813316f407340978162346a003c5a903e2001a034c2b501f61b1c0348eaf078a3af2034c3f500d102560f283c881271b1c01c82b5080e22f43cb857f108a3522045c057092a3e1a043c06717f5009e1118cbd04ae14a429989dc802b1c54389801507b90076389870b0cde00740da8a7d051200440d88178803b00541f5866f02661c54389869503421c2c00a8a4d120a009c070910b003a0e9c53e83271bba218a00ac7130029009e05c91510706063c23b401d8cde0cbc663801d044100563378087050e0054031870b04520b5c1fa8026802b19bc043828b0022155c38a85c10cde021c14581a1131a245400e8cb50d2e0054206408787ea0cbc3ab4081824e3e2a03cc167039501ae0a5815d01aa4c1a02dc01b11c500be2ab801117f900660358106801b093404e890480174834006800500aa0c84017805b23da002c3478697062e4a6400c8dbb0502252c64c91cb0067020c03d401980b60034906800500aa0c84017801b028e219c00c8079006642f203cd20d001a001402a8321005e016c00586d100324a6403c80ab01024cac10983aa8103006c0a391b107d2272c934808280f34834006800500aa0c84005802f00364a644d7813080b70034906800500aa0c84005802f00361a3c34a86d100320dcc031890500b500be006800500aa003400585bb241a0c5c19082c5021e189200cc00d260a002a006c00b001a1c44389801915d2) (q (ReplayFast.packedGroup 6 0xe8c284402b80460f5c03f8043003600d42df93db19f600ac31485fd0096052c04683eb199e15240f18dd88097365c01ac043001e2fec1e58023048a01fc0958043001e48ac5fd83cb004609141e883d900fe4f04179801b012e0fac12089490aaa1b3a011c3d1001e0f2c03f80430046365c167809701264d72011c3d100aa361c03f802307be00d42a78374806b003c1e58043006a16fc2dd82b30126260201ac023000a33ec01180770036010c1e880551b0e02344028214804701545fd922d006a019c1f5804b00460f0c153404b8086003c03f83d107460f5c916808917f60fac11d86291b0e0f641e58003009601bc035404b8096033c9ae4067808648b401a805500fe153c086808a80ab0f5c00783cb0036118c02a922d006a18a42fe82fd02d205ac047835680ab0f7c16784be8087015400d800f00e60f7c04d82510e261c5c03383530946010a011c8050045026e0df807307be0df2025c04b0b12297419a824b14c501ce1f5800f06950156002800f00a9010e28289c28083189c03f800f0086010420c80f6808701fc2de800f02e60f1c9ed809d0086082c0394093801e1412043c5bd001e0a341ef88050db2024c29e808700ce4d1a049c00f000a0a32042d00721f643dc0498f92810302949bc4037806e3a02028c0b3022a48ea01ec75f211500d60078cfb00ce0152018c03114ee279c1778a72806300c44f582e713d100c617d82e914fd00764e08575007a26fc49a801d138a065c4dd8031010a03cc3408136803b00741b8803d126a036c06180b112ed007601e801d12c625dc01892f30622253417f80c0803b00f41268993126a036c061897706a20894001820f006208ac4818f6f036600740e18034806325dc48d898705d2030418a8030807b062c4a283a9006302b44a64017820a0bec0c0835d01ca09ec16483990e461c943e7803c801f0144007800b002d007e00d8392801f01440078017803e196a007c03107ea01442de801700ce0f1c478800f00ee081432d8a8501860642028c051000d01c695292a706ed014601883f503b216f400d807f002e05cc2048af10056027404d91b503ea06a4102404182e60f4404e401780fe001c01885bd0082014400b817300e2115a00bc0c7008200c42de8051017a000c90886450cb618d400f87550e2e020c00b8e0b044e032404040418062031c2de921107ce032c31a8633008208cc0ac40cb806248442de865b07cd031e94080c68193103c2129095045a40da063c03103b214e2060c0db0186031a02cc05900c5022e00190771df208c485f405780ae022c86640bd8e2618a42fc8713029e0b3a058c3670449009601280c8815f26fc49a85171379029e9b0819a814b282c0fb81eb1ccd00f61a8803c807f067c01f402f895600ba00ec6970039028e00a88708047008c07840978db608e204ac02d0181023e12d84d281130574092408586da060c2958615060e1cb413b404183960102040cef31c923bec7788eff03aa16a460791a7185501ce1ef805480e31114041406d86f2002c1bb40658b56038a029c28f21da11fc86640518bfa18a404486248083020c3aa403f860a111a01ec105267500de07d8f92806b0d2408b4021a1521b3486040078006000601a800124220004066800721d600d42e0803d00420104127801510e21b0c01b84ab21c611ec87390010b5a00fc0288e7d07be435457f8cff1949014600390eb006a170401e80210082093c00a88710d860be485790e7200216b47c58039007e000491c90d523f603a4828404180423e2c00390eb006a00dc25590e3015211ec87390010b5a00fc07a93b4807f00040108f8b01f60a1201bc001000a00f4000800721d600d42e080211f16145401f90e5092a2ab401b824e807f00f400390eb006a17041cf8188807b400487380211f16428c14e803d1cfa145407d8041177d00f6851803d000e43ac9de8034807b000423d80052002439c0108f8b1cfa14545464001a1ce00d40108f8b03a200f4828803f2002081401c83df21aa0004851829d10460dec3c9875f23b6139408e4001800200d400390eb0b8200f401f80211f16400401c905121ce4d3401b86c3049e2b6a01fc00127b600d201ec00721d600d401e8049036100f60e890e700423e2c8008039007e39f401e80fb049e011e41180418f321dd4038403f80423e2c01c81d121ce00d41ef81ff02ca42bc36682a9117900f6800800103a2439c00390eb006a17040108f8b1cfa03ec01b90a3192a125424190e50a02438a01bc66f002a1a92000c001006e39f40108f8b000e43ac01a84ab21c602a425890e508f60744828804f01020f8a000c03707d200847c58e7d01f6001c87580350956438c054847b03a2439c2e0819d0bbe000467c90010b5a32549da90a3049e19bc29182cd026609cc2d1800d04d2035a000c03707d201940ce8035078600847c58e7d01f6001c87584b121ca12ac857820b000203ac90f86970ade10f414d8a5f14a900de0108f8b000e43ac01a84ab21c602a423d81d121ce0f7c00d803d071a07fc2d68037215d00f600390eb006a12ac87190d5098e00847c580a90962439423d90e70b82414422c855d0baa19bc3f9875f057e1d9441d845f08ba15e427b84f9194a436c3618cd9010a01cc05d8a7d002a48ca01bc0fd046d00d61f580211f16) (ReplayFast.packedGroup 6 0xe000c1aa80050042182c006800f0b4e00440058eff0ad60004206803504ba3bdc240800913823bc425983df1d32392403480948023201c008800b1d310046009800d0ab60044305800b1dee18342064013804200342588483138200d4000400f80f20002006c00b1df2108c000400b884e0002002c0071dfa00148798425000100161aa8021000a201c87d84b30002103412e90ef0902270422889bf24320eca002c35507ea002c7c980051d0200b480390f7028a0204006800f056a0abc03e90fb218619bc00a80230b821a9425686c308f643bc1db92390152435c00983e3009a013c82a82cd063249a402e82688027401c7c9800f056a43ec15790c300fa005419290f3024e3bf2007c00d000a401c04090f71f263a040168046801b001401b400b800a002c103800500160d641aa400b86aa003486b80051d0242d487b81f90d9a002c9ed820b233e11b44aa400ba16a43dc36680051f263a0407c847b0976401c49286db0016487c00784ab21e615bc013400da1ee3e4c0028e81216a03e401680ff03f22ee406880c50ede43ec3af93bf0576131401790ee800b3e4c87b800d07be435c2e78005216a004c1fa9006800b3e4c00290f7001a0f7c86b81d115b2154480390550072006403e80171046445c26e84fa803300341ef800503a22b64042807500320e9c0bc8a7c803317049a6887125ba03da00bcf9315b2401c01c855120aa001487b800d07be435c0e8807d214a208c88b8a3d007a1e4a006cf93000a07448688499002e42d456c800d0109005e24c803b21ee005c03290070ac2415200bc30b21ed004e01c86cd038d00367c9803b000a074400690b511da401c0fe905500ca43da006c00503a23e4c01d83bb15b207fc87b900700be41541c082af00fa1f9c861883d002a292436180bb02f20984187806c80171b6c006801f051a006c00e8007072e12149c08029003e005c001800b0e3e012c00980188017006c18a80030da200740038397090a00a400f80170d2e002c0288063024602b40128f551f2608bc7b7401b803e001c00d870b02a5006e0068007003e006c105820502ce00fc3ab401b80620074003871f002a00ac00f80550d2e00cc368801b000e0c5c0be807b0106027c3ab4033801a007c34b83cb014201ea018c01d001a001c38f801f00a20a32015c01d0add007e34a91a5008a012400e801f002d0036015910b003a00ac347869500b6003400b86970016036c0188033134e015a019c697277900c618a800480571a5c9de802b04d2002c34b80db003a005c34b804b09ce06da015c01d002e1a3c34b83cb00064ef4029923f00ad007e0018056803b1a3c34a801f003a1c4438a80170d2e002c06d8225017e0bd200ec017003a00ac01884e912f900c600e891080571c54907801d001624b41b08973003b0d9c015800b002e0074018835b13d500c6274893a803b002c34a868f003a016c015893d001614dc3478695003a003400180b500821cec0698031125624e4499893118ea4fec1ce403185ca1b62015c01d0e76005c00586d9062a00ac01881c50d1e1a5400e8485001a1cec36c83150392020a018c715241d00ae38a920f06a20074242868f0d2a003439d86d9062a072400b802b080200cc041803080670f0433c8154806327e42748ab680570074242868f0d2a003439d86970db20c540e48032803b1c54384826907461a5c38480ab0d661c540158695008606d434780b70c12069c7e48029003a09a438880170016016401883f306c2137a02cca7927b60732015c00b00c100a634b8098803b0d6c3848269036a1a5c00583670062036200bc0670d2e00a400b8269036a002c19580c0802f1a5c00e899f0d2e007400580590a2201ac05a86950d1e010400380290e3e00541a2800d00b6000c4e089630e7600ac3ac839b0fae1ea449a89ad1236095470381b3041a15cc0af8161160a0b8c4c98017130d01ae34a868f0082001c01480590a221c7c34b801d001a016c00189c112c6002c09b8067126a0d14288929d0fbe1ffc05789ad086e0fb403840678d2e00744cf40598d2e00744cf806700b21a5c3478695001a016c00189c112c601040058181253a1f7c3eb878b0f5226b4703820d01b6030c112812d24ba00540818b051325019e34b800b1269016634b800b126a0d9c01540558d1e1a5400f402b8d2e25da014c69712ee1a5c014801d80420072014c00b0d2e1bac385805500561c1c39a865b0051015606d805880570d1c1ae8a82804f1444013400f8092147a003c003000200ac003800f0812039c20e85fd00aa035202ec6410c2d016651685350449006e00d805880ab006c2854051803602e2025c01b1395010e00d89b08083006c4c640358c9601e2015c007008100a605f89c08047170405140218cba001e8ee80070042003c1f0807f021e0fd49ae8003010e10d2010c65b0042003c31a876324d201741ab402180fe010c00783cb07a2008c1a980010746002c9ae83f700420d6c1b0892c80470f4400783cb00fe010c5fd8023048a00ac2a980a7005200d41d180dc806b2fec00793c10746012c28481a5006a0cf43b4811280970cec0488f22806b14240d28343067900a603f80a70aa62fec021801b0b7e4f6c31485fd006a00a419e804500a100d600780911e46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31603 : (runProg 6 (evenMask 217) (s31603,get4 s31603 0) p31603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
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
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h22 h38 h44 h70 h72 h76 h86 h88 h90 h100 h102 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31603 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,(R (R Z7208 u88 88) u104 104),(R u1 Z3 1)⟩,⟨Z1010,(R Z4933 u76 76),Z1010,Z1010⟩,⟨(R Z1919 u102 102),(R Z6052 u70 70),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2738 113),Z6627,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z3978 u8 8) u72 72),Z7423,(R u1 Z213 1)⟩,⟨Z1273,Z5127,Z1273,Z1273⟩,⟨(R u44 Z2139 44),Z6184,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2977,(R Z6804 u88 88),Z2977,Z2977⟩⟩,⟨⟨Z586,Z4694,Z7577,Z586⟩,⟨Z1409,(R Z5541 u90 90),Z1409,Z1409⟩,⟨Z2328,Z6342,Z2328,Z2328⟩,⟨Z3200,(R Z6959 u70 70),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4824 u8 8) u72 72) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1553,Z5868,Z1553,Z1553⟩,⟨(R u49 Z2516 49),(R Z6482 u116 116),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3420,(R Z7082 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,Z7238,(R u65 Z30 65)⟩,⟨Z1075,(R Z4989 u76 76),Z1075,Z1075⟩,⟨(R u38 Z1937 38),(R Z6087 u70 70),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2800 u102 102),Z6671,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z406,(R (R Z4030 u8 8) u72 72),(R Z7491 u88 88),Z406⟩,⟨Z1298,Z5189,Z1298,Z1298⟩,⟨Z2155,Z6219,Z2155,Z2155⟩,⟨(R Z3014 u90 90),(R Z6893 u70 70),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z676,(R (R (R Z4747 u8 8) u72 72) u76 76),Z7651,Z676⟩,⟨(R (R Z1446 u76 76) u90 90),Z5605,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u38 Z2359 38),(R Z6372 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3229 u128 128),(R Z6986 u70 70),(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4853 u8 8) u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1653 u88 88),Z5966,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2538 113),Z6525,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3505,Z7107,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,(R Z7290 u116 116),(R u65 Z64 65)⟩,⟨(R u22 Z1092 22),(R Z5033 u76 76),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2022,Z6112,Z2022,Z2022⟩,⟨(R u127 Z2852 127),(R Z6713 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z471,(R Z4097 u76 76),(R (R Z7519 u88 88) u116 116),Z471⟩,⟨Z1343,Z5292,Z1343,Z1343⟩,⟨Z2187,Z6248,Z2187,Z2187⟩,⟨Z3068,(R (R Z6914 u70 70) u116 116),Z3068,Z3068⟩⟩,⟨⟨Z716,(R (R Z4767 u8 8) u72 72),(R Z7717 u104 104),Z716⟩,⟨Z1497,Z5748,Z1497,Z1497⟩,⟨Z2386,(R Z6398 u88 88),Z2386,Z2386⟩,⟨(R u127 Z3260 127),(R (R Z7016 u70 70) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z950,(R (R Z4886 u8 8) u72 72),Z950,Z950⟩,⟨(R u100 Z1752 100),Z5998,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2575 113),Z6562,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3578,(R Z7156 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R Z7346 u104 104),(R u65 Z127 65)⟩,⟨(R Z1179 u88 88),(R Z5054 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2108,Z6148,Z2108,Z2108⟩,⟨(R u49 Z2920 49),Z6752,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4418 u90 90),(R Z7544 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1392,Z5502,Z1392,Z1392⟩,⟨(R u44 Z2248 44),(R Z6284 u116 116),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3128 63),(R (R Z6939 u70 70) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4805 u8 8) u72 72),(R Z7766 u116 116),(R u79 Z743 79)⟩,⟨(R u22 Z1514 22),Z5841,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6438 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3319,(R Z7050 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z978,(R (R Z4902 u8 8) u72 72),Z978,Z978⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R Z6030 u70 70),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R Z2645 u116 116),(R Z6591 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3619,(R Z7185 u116 116),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3704,(R Z7214 u88 88),(R u1 Z15 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4960 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u38 Z1925 38),(R Z6062 u70 70),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2745 113),(R Z6640 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z3990 u8 8) u72 72),Z7434,(R u65 Z238 65)⟩,⟨(R Z1285 u90 90),Z5142,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2143,Z6192,Z2143,Z2143⟩,⟨Z2986,(R Z6845 u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z634 15),Z4730,(R Z7617 u104 104),(R u15 Z634 15)⟩,⟨Z1413,(R Z5563 u90 90),Z1413,Z1413⟩,⟨Z2343,(R Z6350 u88 88),Z2343,Z2343⟩,⟨Z3209,(R Z6971 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4834 u8 8) u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5872,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),Z6492,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,(R Z7086 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3760,(R Z7245 u116 116),Z35⟩,⟨(R u22 Z1080 22),(R Z5001 u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u38 Z1941 38),(R (R Z6092 u70 70) u116 116),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6695,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4038 u8 8) u72 72),(R Z7501 u88 88),(R u1 Z415 1)⟩,⟨Z1302,(R Z5222 u90 90),Z1302,Z1302⟩,⟨Z2169,Z6226,Z2169,Z2169⟩,⟨Z3018,(R Z6900 u70 70),Z3018,Z3018⟩⟩,⟨⟨Z690,(R (R Z4751 u8 8) u72 72),(R Z7672 u104 104),Z690⟩,⟨Z1469,Z5650,Z1469,Z1469⟩,⟨(R u38 Z2363 38),(R (R Z6376 u88 88) u104 104),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3235 63),(R Z6991 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z906,(R (R Z4857 u8 8) u72 72),Z906,Z906⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5974 u88 88),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u49 Z2543 49),Z6532,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3536,Z7116,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R Z7307 u88 88),(R u65 Z71 65)⟩,⟨(R u22 Z1096 22),(R Z5039 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2028 u104 104),Z6122,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2869,(R (R Z6717 u70 70) u88 88),Z2869,Z2869⟩⟩,⟨⟨Z478,(R Z4134 u90 90),(R (R Z7524 u88 88) u104 104),Z478⟩,⟨Z1364,Z5301,Z1364,Z1364⟩,⟨(R u44 Z2197 44),Z6256,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3086,(R (R Z6918 u70 70) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z4773 u8 8) u72 72),Z7732,(R Z721 u70 70)⟩,⟨(R u22 Z1502 22),Z5817,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2395 u102 102),Z6406,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3265 63),(R Z7025 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z965,(R (R Z4890 u8 8) u72 72),Z965,Z965⟩,⟨Z1765,Z6008,Z1765,Z1765⟩,⟨Z2594,Z6567,Z2594,Z2594⟩,⟨Z3586,Z7162,Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R Z7381 u104 104),Z141⟩,⟨(R u22 Z1184 22),Z5066,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2115,(R Z6159 u116 116),Z2115,Z2115⟩,⟨(R u113 Z2940 113),(R Z6765 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4522,(R (R Z7550 u88 88) u104 104),(R u15 Z531 15)⟩,⟨Z1397,(R Z5510 u90 90),Z1397,Z1397⟩,⟨(R u44 Z2255 44),Z6292,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3153 127),(R (R Z6946 u70 70) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4809 u8 8) u72 72),Z7813,(R u79 Z747 79)⟩,⟨(R u22 Z1518 22),Z5848,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u44 Z2465 44),Z6448,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3326,Z7057,Z3326,Z3326⟩⟩,⟨⟨Z982,(R Z4908 u76 76),Z982,Z982⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R Z6035 u70 70),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨Z2669,Z6599,Z2669,Z2669⟩,⟨Z3637,Z7190,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3727,(R Z7220 u104 104),(R u65 Z21 65)⟩,⟨Z1037,(R (R Z4972 u76 76) u90 90),Z1037,Z1037⟩,⟨(R u38 Z1929 38),(R Z6067 u70 70),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 (R u22 Z2763 22) 38),Z6658,(R u38 (R u22 Z2763 22) 38),(R u38 (R u22 Z2763 22) 38)⟩⟩,⟨⟨(R u38 (R u22 Z267 22) 38),(R (R Z3998 u8 8) u72 72),Z7443,(R u38 (R u22 Z267 22) 38)⟩,⟨Z1290,Z5166,Z1290,Z1290⟩,⟨(R u44 Z2147 44),Z6198,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2994,Z6883,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R (R Z4737 u8 8) u72 72) u76 76) u90 90),(R Z7640 u116 116),(R u79 Z648 79)⟩,⟨Z1427,(R Z5569 u90 90),Z1427,Z1427⟩,⟨Z2348,(R Z6358 u88 88),Z2348,Z2348⟩,⟨Z3220,(R Z6978 u70 70),Z3220,Z3220⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z4838 u8 8) u72 72),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5911,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),Z6498,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3467,(R (R Z7092 u88 88) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R Z7254 u116 116),(R u1 Z39 1)⟩,⟨(R u22 Z1084 22),(R Z5007 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1977,(R Z6098 u70 70),Z1977,Z1977⟩,⟨(R u127 Z2834 127),Z6700,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4044 u8 8) u72 72),(R Z7508 u88 88),(R u65 Z440 65)⟩,⟨Z1306,(R Z5232 u90 90),Z1306,Z1306⟩,⟨Z2179,Z6232,Z2179,Z2179⟩,⟨(R u127 Z3049 127),(R Z6904 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z696,(R (R Z4757 u8 8) u72 72),Z7687,Z696⟩,⟨Z1479,Z5726,Z1479,Z1479⟩,⟨Z2367,(R Z6386 u88 88),Z2367,Z2367⟩,⟨(R u63 Z3247 63),(R (R Z6998 u70 70) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z4878 u8 8) u72 72),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5982,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),Z6539,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3553,Z7126,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3843,(R (R Z7313 u88 88) u104 104),(R u1 Z92 1)⟩,⟨Z1141,(R Z5044 u76 76),Z1141,Z1141⟩,⟨(R u38 Z2044 38),Z6132,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2878,(R Z6729 u70 70),Z2878,Z2878⟩⟩,⟨⟨Z485,Z4158,(R Z7529 u88 88),Z485⟩,⟨Z1371,Z5310,Z1371,Z1371⟩,⟨(R Z2236 u108 108),Z6264,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3101,(R (R Z6929 u70 70) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4780 u8 8) u72 72),(R Z7750 u104 104),(R u15 Z727 15)⟩,⟨Z1506,Z5824,Z1506,Z1506⟩,⟨(R Z2399 u102 102),Z6414,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3269 63),(R Z7036 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z970,(R (R Z4894 u8 8) u72 72),Z970,Z970⟩,⟨(R u100 Z1796 100),(R Z6018 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2598 49),(R Z6576 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3595,Z7172,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3880,(R Z7399 u88 88),(R (R Z166 u8 8) u36 36)⟩,⟨(R u22 Z1193 22),Z5098,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2130,Z6167,Z2130,Z2130⟩,⟨(R u113 Z2952 113),Z6777,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4634,(R Z7556 u88 88),(R u79 Z556 79)⟩,⟨Z1401,(R Z5519 u90 90),Z1401,Z1401⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6302,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3164 127),(R (R Z6950 u70 70) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4813 u8 8) u72 72) u90 90),(R (R Z7830 u104 104) u116 116),(R u79 Z751 79)⟩,⟨Z1530,Z5855,Z1530,Z1530⟩,⟨(R (R Z2503 u108 108) u128 128),Z6458,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3352,Z7069,Z3352,Z3352⟩⟩,⟨⟨Z986,(R Z4918 u76 76),Z986,Z986⟩,⟨(R u38 Z1874 38),(R Z6042 u70 70),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2673 u36 36),Z6606,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3644,Z7200,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R Z7231 u104 104),(R u65 Z25 65)⟩,⟨(R Z1070 u86 86),(R (R Z4977 u76 76) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u38 Z1933 38),(R Z6072 u70 70),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u22 Z2771 22),(R Z6663 u116 116),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4018 u8 8) u72 72),(R Z7473 u104 104),(R u79 Z343 79)⟩,⟨Z1294,Z5178,Z1294,Z1294⟩,⟨(R u44 Z2151 44),Z6210,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3005,(R (R Z6887 u70 70) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4743 u8 8) u72 72) u76 76),(R Z7645 u104 104),(R u79 Z659 79)⟩,⟨(R Z1442 u90 90),(R Z5578 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u38 Z2353 38),(R Z6364 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3224 u128 128),(R Z6982 u70 70),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4847 u8 8) u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1629,Z5958,Z1629,Z1629⟩,⟨(R u113 Z2532 113),Z6512,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3495,Z7097,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R (R Z7275 u104 104) u116 116),(R u1 Z43 1)⟩,⟨(R u22 Z1088 22),(R Z5011 u76 76),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2002,Z6104,Z2002,Z2002⟩,⟨(R u127 Z2846 127),(R Z6707 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4071 u76 76),(R Z7512 u88 88),(R u65 Z452 65)⟩,⟨Z1310,Z5265,Z1310,Z1310⟩,⟨(R Z2183 u108 108),(R Z6240 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3057 127),(R Z6908 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z707,(R (R Z4763 u8 8) u72 72),Z7696,Z707⟩,⟨Z1490,Z5736,Z1490,Z1490⟩,⟨Z2378,(R (R Z6391 u88 88) u116 116),Z2378,Z2378⟩,⟨(R u127 Z3256 127),(R (R Z7009 u70 70) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z940,(R (R Z4882 u8 8) u72 72),Z940,Z940⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5990,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2551 49),Z6555,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3566,Z7135,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,Z7332,(R u65 Z116 65)⟩,⟨Z1168,(R Z5050 u76 76),Z1168,Z1168⟩,⟨Z2096,(R Z6142 u104 104),Z2096,Z2096⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),Z6746,(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z507 u76 76),Z4238,(R Z7538 u88 88),(R Z507 u76 76)⟩,⟨Z1387,Z5461,Z1387,Z1387⟩,⟨Z2241,Z6278,Z2241,Z2241⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),(R Z6933 u70 70),(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4799 u8 8) u72 72) u90 90),Z7757,(R u15 Z734 15)⟩,⟨Z1510,Z5830,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6426,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),Z7041,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z974,(R (R Z4898 u8 8) u72 72),Z974,Z974⟩,⟨(R u100 Z1800 100),Z6024,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2633 113),Z6586,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3615,Z7176,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3886,(R (R Z7408 u88 88) u116 116),(R (R Z188 u72 72) u76 76)⟩,⟨Z1235,(R Z5109 u90 90),Z1235,Z1235⟩,⟨Z2135,Z6174,Z2135,Z2135⟩,⟨(R u113 Z2958 113),(R Z6795 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z579,Z4665,(R (R Z7565 u88 88) u116 116),Z579⟩,⟨Z1405,(R Z5535 u90 90),Z1405,Z1405⟩,⟨Z2300,Z6312,Z2300,Z2300⟩,⟨Z3189,(R (R Z6955 u70 70) u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4820 u8 8) u72 72) u90 90),(R Z7852 u116 116),(R u79 Z755 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5860,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2511 49),(R Z6468 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3412,(R Z7075 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z990,(R Z4925 u76 76),Z990,Z990⟩,⟨Z1911,(R (R Z6047 u70 70) u88 88),Z1911,Z1911⟩,⟨(R u113 Z2727 113),(R Z6619 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3680,(R Z7204 u88 88),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3697,(R Z7211 u88 88),(R u1 Z5 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4934 u76 76),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R Z1920 u102 102),(R Z6056 u70 70),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2739 113),Z6628,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3980 u8 8) u72 72),(R Z7427 u104 104),(R u65 Z232 65)⟩,⟨Z1274,Z5131,Z1274,Z1274⟩,⟨(R u44 Z2140 44),Z6186,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2978,(R Z6822 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z618,Z4696,Z7586,Z618⟩,⟨Z1410,(R Z5559 u90 90),Z1410,Z1410⟩,⟨Z2338,Z6344,Z2338,Z2338⟩,⟨Z3201,(R Z6960 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4825 u8 8) u72 72) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5869,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2517 49),(R Z6483 u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3437,(R Z7083 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,Z7239,(R u65 Z31 65)⟩,⟨(R u22 Z1077 22),(R Z4991 u76 76),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u38 Z1938 38),(R Z6088 u70 70),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z2801 u86 86),Z6672,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4034 u8 8) u72 72),(R (R Z7494 u88 88) u104 104),(R u1 Z408 1)⟩,⟨Z1299,Z5191,Z1299,Z1299⟩,⟨Z2156,Z6220,Z2156,Z2156⟩,⟨(R Z3015 u90 90),(R Z6897 u70 70),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z682,(R (R (R Z4748 u8 8) u72 72) u76 76),Z7665,Z682⟩,⟨Z1447,Z5606,Z1447,Z1447⟩,⟨Z2360,(R (R Z6373 u88 88) u104 104),Z2360,Z2360⟩,⟨(R u63 Z3232 63),(R Z6988 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z864,(R (R Z4854 u8 8) u72 72),Z864,Z864⟩,⟨(R (R Z1654 u88 88) u128 128),Z5968,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2540 113),Z6527,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3506,Z7108,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R Z7291 u116 116),(R u65 Z65 65)⟩,⟨(R u22 Z1093 22),(R Z5034 u76 76),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2024 u104 104),(R Z6114 u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2855,(R Z6714 u70 70),Z2855,Z2855⟩⟩,⟨⟨Z472,(R Z4116 u76 76),(R Z7520 u88 88),Z472⟩,⟨Z1355,Z5294,Z1355,Z1355⟩,⟨(R Z2188 u108 108),Z6250,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3071,(R Z6915 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4769 u8 8) u72 72),Z7729,(R Z718 u70 70)⟩,⟨Z1499,Z5750,Z1499,Z1499⟩,⟨Z2387,(R Z6400 u88 88),Z2387,Z2387⟩,⟨(R u127 Z3261 127),(R (R Z7018 u70 70) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z951,(R (R Z4887 u8 8) u72 72),Z951,Z951⟩,⟨(R u100 Z1753 100),Z6000,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2576 113),Z6563,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3579,(R Z7157 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,Z7351,(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),(R Z5056 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2110,Z6155,Z2110,Z2110⟩,⟨(R u49 Z2921 49),(R Z6757 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z512,Z4466,(R (R Z7546 u88 88) u104 104),Z512⟩,⟨Z1393,Z5504,Z1393,Z1393⟩,⟨(R u44 Z2249 44),Z6286,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3140 63),(R (R Z6943 u70 70) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4806 u8 8) u72 72),Z7768,(R u79 Z744 79)⟩,⟨(R u22 Z1515 22),Z5843,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6442,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,Z7051,Z3320,Z3320⟩⟩,⟨⟨Z979,(R (R Z4903 u8 8) u72 72),Z979,Z979⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z6031 u70 70),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2656,Z6595,Z2656,Z2656⟩,⟨Z3620,Z7186,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3706,Z7215,(R u1 Z18 1)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z4962 u76 76),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R u38 Z1926 38),(R Z6063 u70 70),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2753,(R (R Z6642 u104 104) u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3992 u8 8) u72 72),(R Z7437 u104 104),(R u65 Z239 65)⟩,⟨(R Z1286 u90 90),Z5144,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2144,Z6194,Z2144,Z2144⟩,⟨Z2989,(R (R Z6866 u104 104) u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4733 u8 8) u72 72) u76 76),(R Z7631 u116 116),(R u79 Z645 79)⟩,⟨Z1414,(R Z5566 u90 90),Z1414,Z1414⟩,⟨Z2344,(R Z6352 u88 88),Z2344,Z2344⟩,⟨Z3210,(R Z6972 u70 70),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4835 u8 8) u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5874,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2525 113),Z6494,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,(R (R Z7088 u88 88) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,Z7246,(R u1 Z36 1)⟩,⟨(R u22 Z1081 22),(R Z5004 u76 76),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u38 Z1942 38),(R Z6094 u70 70),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6696,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4039 u8 8) u72 72),(R Z7502 u88 88),(R u1 Z426 1)⟩,⟨Z1303,(R Z5224 u90 90),Z1303,Z1303⟩,⟨Z2170,Z6227,Z2170,Z2170⟩,⟨(R u63 Z3025 63),(R Z6901 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z692,(R (R Z4753 u8 8) u72 72),Z7677,Z692⟩,⟨Z1470,Z5656,Z1470,Z1470⟩,⟨Z2364,(R Z6378 u88 88),Z2364,Z2364⟩,⟨(R u63 Z3237 63),(R Z6993 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z4858 u8 8) u72 72),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5976 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2544 49),Z6534,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3538,Z7117,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3831,(R Z7308 u88 88),(R Z87 u70 70)⟩,⟨(R u22 Z1100 22),(R Z5040 u76 76),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u38 Z2032 38),Z6123,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2871,(R Z6719 u70 70),Z2871,Z2871⟩⟩,⟨⟨Z481,Z4138,(R Z7525 u88 88),Z481⟩,⟨Z1366,Z5305,Z1366,Z1366⟩,⟨(R u44 Z2198 44),Z6258,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u44 Z3087 44),(R Z6920 u70 70),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z4776 u8 8) u72 72),(R Z7741 u104 104),(R Z722 u70 70)⟩,⟨Z1503,Z5818,Z1503,Z1503⟩,⟨(R Z2396 u102 102),Z6408,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3266 63),(R Z7032 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z966,(R (R Z4891 u8 8) u72 72),Z966,Z966⟩,⟨(R Z1786 u36 36),Z6014,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2595 49),Z6568,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3589,Z7169,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3876,(R Z7382 u104 104),(R (R Z163 u8 8) u36 36)⟩,⟨(R u22 Z1186 22),Z5069,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2116,Z6163,Z2116,Z2116⟩,⟨(R u113 Z2943 113),Z6766,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4550,(R (R Z7551 u88 88) u104 104),(R u79 Z550 79)⟩,⟨Z1398,(R Z5514 u90 90),Z1398,Z1398⟩,⟨(R u44 Z2258 44),(R Z6294 u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3154 127),(R (R Z6947 u70 70) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4810 u8 8) u72 72),(R Z7821 u104 104),(R u79 Z748 79)⟩,⟨Z1519,Z5849,Z1519,Z1519⟩,⟨(R u44 Z2467 44),Z6450,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3327,Z7066,Z3327,Z3327⟩⟩,⟨⟨Z983,(R Z4910 u76 76),Z983,Z983⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R Z6036 u70 70),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R Z2670 u36 36),Z6600,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3639,Z7191,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R Z7224 u116 116),(R u65 Z22 65)⟩,⟨Z1063,(R (R Z4973 u76 76) u90 90),Z1063,Z1063⟩,⟨(R u38 Z1930 38),(R Z6068 u70 70),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2767 38),Z6659,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4002 u8 8) u72 72),Z7451,(R u15 Z320 15)⟩,⟨Z1291,Z5174,Z1291,Z1291⟩,⟨(R u44 Z2148 44),Z6200,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2997,(R Z6884 u70 70),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4738 u8 8) u72 72) u76 76),Z7641,(R u79 Z656 79)⟩,⟨Z1429,(R Z5572 u90 90),Z1429,Z1429⟩,⟨(R u38 Z2350 38),(R Z6360 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3221,(R (R Z6979 u70 70) u116 116),Z3221,Z3221⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4842 u8 8) u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1606,(R Z5954 u70 70),Z1606,Z1606⟩,⟨(R u113 Z2529 113),Z6500,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3488,(R Z7093 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,Z7255,(R u1 Z40 1)⟩,⟨(R u22 Z1085 22),(R Z5008 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1978,(R Z6099 u70 70),Z1978,Z1978⟩,⟨(R u127 Z2837 127),(R Z6703 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4046 u8 8) u72 72),(R (R Z7509 u88 88) u116 116),(R u65 Z441 65)⟩,⟨Z1307,Z5236,Z1307,Z1307⟩,⟨Z2180,Z6234,Z2180,Z2180⟩,⟨(R u127 Z3050 127),(R Z6905 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z697,(R (R Z4760 u8 8) u72 72),Z7693,Z697⟩,⟨Z1480,Z5732,Z1480,Z1480⟩,⟨(R u38 Z2368 38),(R Z6387 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3253 127),(R Z6999 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z917,(R (R Z4879 u8 8) u72 72),Z917,Z917⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5984,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2548 49),Z6540,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3560,Z7127,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3847,(R (R Z7317 u88 88) u116 116),(R u1 Z100 1)⟩,⟨Z1153,(R Z5045 u76 76),Z1153,Z1153⟩,⟨(R (R Z2055 u8 8) u36 36),Z6136,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2883,(R Z6730 u70 70),Z2883,Z2883⟩⟩,⟨⟨Z492,Z4186,(R Z7530 u88 88),Z492⟩,⟨Z1375,Z5311,Z1375,Z1375⟩,⟨(R Z2237 u108 108),(R Z6268 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z6930 u70 70),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4781 u8 8) u72 72),(R (R Z7751 u104 104) u116 116),(R u15 Z728 15)⟩,⟨Z1507,Z5826,Z1507,Z1507⟩,⟨(R Z2400 u102 102),Z6416,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3270 63),Z7038,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z971,(R (R Z4895 u8 8) u72 72),Z971,Z971⟩,⟨(R u100 Z1797 100),(R Z6019 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2608 49),Z6578,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3596,Z7173,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3881,(R Z7400 u88 88),(R (R Z167 u8 8) u36 36)⟩,⟨(R u22 Z1195 22),(R Z5102 u90 90),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2131,Z6168,Z2131,Z2131⟩,⟨(R u113 Z2953 113),Z6781,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4636,(R Z7562 u88 88),(R u79 Z557 79)⟩,⟨Z1402,(R Z5521 u90 90),Z1402,Z1402⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6304,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3166 127),(R (R Z6951 u70 70) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4815 u8 8) u72 72) u90 90),(R (R Z7831 u104 104) u116 116),(R u79 Z752 79)⟩,⟨Z1536,Z5857,Z1536,Z1536⟩,⟨(R (R Z2504 u104 104) u128 128),Z6460,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3355,Z7070,Z3355,Z3355⟩⟩,⟨⟨Z987,(R Z4919 u76 76),Z987,Z987⟩,⟨(R u38 Z1879 38),(R Z6043 u70 70),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2706 49),Z6608,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3647,Z7201,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R Z7235 u116 116),(R u65 Z26 65)⟩,⟨(R Z1071 u86 86),(R Z4980 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u38 Z1934 38),(R (R Z6076 u70 70) u104 104),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 (R u22 Z2773 22) 38),Z6667,(R u38 (R u22 Z2773 22) 38),(R u38 (R u22 Z2773 22) 38)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4022 u8 8) u72 72),(R Z7486 u116 116),(R u79 Z344 79)⟩,⟨Z1295,Z5179,Z1295,Z1295⟩,⟨(R u44 Z2152 44),Z6211,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3008,(R Z6889 u70 70),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4744 u8 8) u72 72) u76 76),Z7646,(R u79 Z660 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5581 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u38 Z2356 38),(R Z6366 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3225 u128 128),(R Z6983 u70 70),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4848 u8 8) u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1630,Z5960,Z1630,Z1630⟩,⟨(R u113 Z2533 113),Z6518,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3496,(R Z7100 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R Z7276 u104 104),(R u1 Z44 1)⟩,⟨(R u22 Z1089 22),(R Z5030 u76 76),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2015,Z6106,Z2015,Z2015⟩,⟨(R u127 Z2847 127),Z6710,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z455,(R Z4075 u76 76),(R Z7513 u88 88),Z455⟩,⟨Z1311,Z5266,Z1311,Z1311⟩,⟨(R Z2184 u108 108),Z6242,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3061 127),(R Z6909 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z709,(R (R Z4764 u8 8) u72 72),Z7710,Z709⟩,⟨Z1494,Z5737,Z1494,Z1494⟩,⟨Z2380,(R Z6394 u88 88),Z2380,Z2380⟩,⟨(R u127 Z3257 127),(R Z7012 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z941,(R (R Z4883 u8 8) u72 72),Z941,Z941⟩,⟨Z1712,Z5992,Z1712,Z1712⟩,⟨(R u113 Z2572 113),Z6556,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3572,Z7136,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R Z7336 u104 104),(R u65 Z117 65)⟩,⟨Z1171,(R Z5051 u76 76),Z1171,Z1171⟩,⟨Z2104,(R Z6144 u104 104),Z2104,Z2104⟩,⟨(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128),Z6748,(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4250,(R (R Z7539 u88 88) u104 104),(R (R Z508 u76 76) u90 90)⟩,⟨Z1388,Z5462,Z1388,Z1388⟩,⟨(R u44 Z2243 44),Z6280,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z6934 u70 70),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4800 u8 8) u72 72),Z7758,(R u15 Z737 15)⟩,⟨(R u22 Z1511 22),Z5833,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6428,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3274 63),Z7042,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z975,(R (R Z4899 u8 8) u72 72),Z975,Z975⟩,⟨Z1808,Z6026,Z1808,Z1808⟩,⟨(R u113 Z2634 113),Z6587,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3616,Z7177,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z3895 u8 8) u72 72),(R Z7409 u88 88),(R u1 Z200 1)⟩,⟨Z1236,(R Z5112 u90 90),Z1236,Z1236⟩,⟨Z2136,(R Z6178 u88 88),Z2136,Z2136⟩,⟨Z2961,(R Z6796 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u44 Z580 44),Z4678,(R Z7566 u88 88),(R u44 Z580 44)⟩,⟨Z1406,(R Z5536 u90 90),Z1406,Z1406⟩,⟨Z2318,Z6314,Z2318,Z2318⟩,⟨Z3194,(R (R (R Z6956 u70 70) u88 88) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4821 u8 8) u72 72) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1549 u90 90),Z5864,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2512 49),Z6470,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3413,Z7078,Z3413,Z3413⟩⟩,⟨⟨Z998,(R Z4926 u76 76),Z998,Z998⟩,⟨Z1912,(R (R Z6048 u70 70) u88 88),Z1912,Z1912⟩,⟨(R u113 Z2731 113),(R Z6620 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3682,(R Z7205 u88 88),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3699,(R (R Z7212 u88 88) u116 116),(R u1 Z6 1)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z4935 u76 76),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R Z1922 u102 102),(R Z6059 u70 70),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2743 113),(R Z6632 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3982 u8 8) u72 72),Z7432,(R u65 Z233 65)⟩,⟨(R Z1282 u90 90),Z5137,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2141,Z6188,Z2141,Z2141⟩,⟨Z2981,(R Z6826 u116 116),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z621 15),Z4706,Z7587,(R u15 Z621 15)⟩,⟨Z1411,(R Z5560 u90 90),Z1411,Z1411⟩,⟨Z2339,Z6346,Z2339,Z2339⟩,⟨Z3203,(R Z6967 u70 70),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4827 u8 8) u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5870,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),Z6488,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3451,(R Z7084 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,Z7240,(R u65 Z32 65)⟩,⟨(R u22 Z1078 22),(R Z4995 u76 76),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R u38 Z1939 38),(R (R Z6090 u70 70) u116 116),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6690 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4036 u8 8) u72 72),(R Z7499 u88 88),(R u1 Z411 1)⟩,⟨Z1300,Z5211,Z1300,Z1300⟩,⟨Z2167,(R Z6222 u116 116),Z2167,Z2167⟩,⟨(R Z3016 u90 90),(R (R Z6898 u70 70) u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z688,(R (R (R Z4749 u8 8) u72 72) u76 76),(R (R Z7670 u104 104) u116 116),Z688⟩,⟨Z1452,Z5636,Z1452,Z1452⟩,⟨Z2361,(R (R Z6374 u88 88) u104 104),Z2361,Z2361⟩,⟨(R u63 Z3233 63),(R (R Z6989 u70 70) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u22 Z875 22),(R (R Z4855 u8 8) u72 72),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R Z1655 u128 128),Z5970,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2541,Z6528,Z2541,Z2541⟩,⟨Z3527,(R Z7111 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,Z7292,(R u65 Z69 65)⟩,⟨(R u22 Z1094 22),(R Z5036 u76 76),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z2025 u104 104),Z6118,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2859,(R Z6715 u70 70),Z2859,Z2859⟩⟩,⟨⟨Z475,(R Z4118 u76 76),(R Z7521 u88 88),Z475⟩,⟨Z1362,Z5296,Z1362,Z1362⟩,⟨Z2189,Z6252,Z2189,Z2189⟩,⟨Z3082,(R Z6916 u70 70),Z3082,Z3082⟩⟩,⟨⟨(R Z719 u70 70),(R (R (R Z4770 u8 8) u72 72) u90 90),(R Z7730 u116 116),(R Z719 u70 70)⟩,⟨Z1500,Z5751,Z1500,Z1500⟩,⟨Z2390,Z6402,Z2390,Z2390⟩,⟨(R u127 Z3262 127),(R (R (R Z7019 u70 70) u104 104) u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z960,(R (R Z4888 u8 8) u72 72),Z960,Z960⟩,⟨(R u100 Z1754 100),Z6006,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2577 113),Z6564,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3581,Z7159,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R Z7359 u116 116),(R u65 Z130 65)⟩,⟨Z1181,(R Z5059 u90 90),Z1181,Z1181⟩,⟨Z2112,Z6156,Z2112,Z2112⟩,⟨(R u49 Z2930 49),(R Z6761 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z518 15),Z4470,(R (R Z7548 u88 88) u104 104),(R u15 Z518 15)⟩,⟨Z1394,Z5505,Z1394,Z1394⟩,⟨(R u44 Z2252 44),Z6288,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3151 127),(R Z6944 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4807 u8 8) u72 72),(R Z7799 u104 104),(R u79 Z745 79)⟩,⟨Z1516,Z5845,Z1516,Z1516⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6444,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,Z7052,Z3324,Z3324⟩⟩,⟨⟨Z980,(R Z4904 u76 76),Z980,Z980⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z6032 u70 70),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2665,Z6596,Z2665,Z2665⟩,⟨Z3632,Z7187,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3725,Z7216,(R u65 Z19 65)⟩,⟨Z1023,(R (R Z4966 u76 76) u90 90),Z1023,Z1023⟩,⟨(R u38 Z1927 38),(R Z6064 u70 70),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2755,(R (R Z6644 u104 104) u116 116),Z2755,Z2755⟩⟩,⟨⟨(R Z244 u70 70),(R (R (R Z3994 u8 8) u72 72) u90 90),(R Z7441 u116 116),(R Z244 u70 70)⟩,⟨Z1287,Z5145,Z1287,Z1287⟩,⟨Z2145,Z6195,Z2145,Z2145⟩,⟨Z2990,(R Z6867 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4734 u8 8) u72 72) u76 76),Z7632,(R u79 Z646 79)⟩,⟨Z1418,(R Z5567 u90 90),Z1418,Z1418⟩,⟨Z2345,(R Z6354 u88 88),Z2345,Z2345⟩,⟨Z3211,(R Z6974 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4836 u8 8) u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5879 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),Z6495,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,(R Z7089 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,Z7247,(R u1 Z37 1)⟩,⟨(R u22 Z1082 22),(R Z5005 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u38 Z1943 38),(R Z6095 u70 70),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2806,Z6698,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4040 u8 8) u72 72),(R Z7504 u88 88),(R u65 Z434 65)⟩,⟨Z1304,(R Z5228 u90 90),Z1304,Z1304⟩,⟨Z2171,Z6228,Z2171,Z2171⟩,⟨(R u63 Z3037 63),(R Z6902 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z694,(R (R (R Z4754 u8 8) u72 72) u90 90),Z7683,Z694⟩,⟨Z1471,Z5662,Z1471,Z1471⟩,⟨(R u38 Z2365 38),(R Z6379 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3238 63),(R (R Z6994 u70 70) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R (R Z4876 u8 8) u72 72),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5978,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2545 49),Z6536,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3540,Z7118,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3832,(R Z7309 u88 88),Z88⟩,⟨Z1129,(R Z5042 u76 76),Z1129,Z1129⟩,⟨(R u38 Z2033 38),Z6124,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2872,(R Z6720 u70 70),Z2872,Z2872⟩⟩,⟨⟨Z483,Z4142,(R Z7527 u88 88),Z483⟩,⟨Z1369,Z5307,Z1369,Z1369⟩,⟨Z2229,Z6260,Z2229,Z2229⟩,⟨(R u44 Z3091 44),(R Z6921 u70 70),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z4777 u8 8) u72 72),Z7744,(R Z723 u70 70)⟩,⟨Z1504,Z5819,Z1504,Z1504⟩,⟨Z2397,Z6410,Z2397,Z2397⟩,⟨(R u63 Z3267 63),(R (R Z7034 u70 70) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z967,(R (R Z4892 u8 8) u72 72),Z967,Z967⟩,⟨(R Z1788 u36 36),Z6015,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2596 49),Z6570,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3591,(R Z7170 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3878,(R Z7395 u116 116),(R (R Z164 u8 8) u36 36)⟩,⟨Z1187,Z5071,Z1187,Z1187⟩,⟨Z2121,Z6164,Z2121,Z2121⟩,⟨(R u113 Z2946 113),Z6769,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4622,(R Z7553 u88 88),(R u79 Z551 79)⟩,⟨Z1399,(R Z5515 u90 90),Z1399,Z1399⟩,⟨(R u44 Z2261 44),Z6298,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3162 127),(R (R Z6948 u70 70) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4811 u8 8) u72 72),(R Z7828 u104 104),(R u79 Z749 79)⟩,⟨(R u22 Z1520 22),Z5850,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2478,Z6452,Z2478,Z2478⟩,⟨Z3328,Z7067,Z3328,Z3328⟩⟩,⟨⟨Z984,(R Z4915 u76 76),Z984,Z984⟩,⟨Z1871,(R Z6038 u70 70),Z1871,Z1871⟩,⟨(R Z2671 u36 36),(R Z6602 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3641,(R Z7195 u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3730,Z7226,(R u65 Z23 65)⟩,⟨Z1064,(R (R Z4975 u76 76) u90 90),Z1064,Z1064⟩,⟨(R u38 Z1931 38),(R Z6070 u70 70),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u22 Z2768 22),Z6660,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4006 u8 8) u72 72),Z7464,(R u79 Z340 79)⟩,⟨Z1292,Z5175,Z1292,Z1292⟩,⟨(R u44 Z2149 44),Z6202,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3002,(R Z6885 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4739 u8 8) u72 72) u76 76),Z7642,(R u79 Z657 79)⟩,⟨Z1438,(R Z5573 u90 90),Z1438,Z1438⟩,⟨Z2351,(R Z6362 u88 88),Z2351,Z2351⟩,⟨Z3222,(R Z6980 u70 70),Z3222,Z3222⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4845 u8 8) u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1617,(R Z5955 u70 70),Z1617,Z1617⟩,⟨(R u113 Z2530 113),Z6504,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3489,(R Z7094 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,Z7256,(R u1 Z41 1)⟩,⟨(R u22 Z1086 22),(R Z5009 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1998,(R Z6100 u70 70),Z1998,Z1998⟩,⟨(R u127 Z2840 127),(R Z6704 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4061 u76 76),(R Z7510 u88 88),(R u65 Z446 65)⟩,⟨Z1308,Z5245,Z1308,Z1308⟩,⟨Z2181,Z6236,Z2181,Z2181⟩,⟨(R u127 Z3051 127),(R Z6906 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z703,(R (R Z4761 u8 8) u72 72),(R Z7694 u116 116),Z703⟩,⟨Z1481,Z5734,Z1481,Z1481⟩,⟨Z2375,(R Z6388 u88 88),Z2375,Z2375⟩,⟨(R u127 Z3254 127),(R Z7000 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z922,(R (R Z4880 u8 8) u72 72),Z922,Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5986,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),Z6547,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3563,Z7131,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,(R Z7318 u88 88),(R u1 Z104 1)⟩,⟨Z1154,(R Z5047 u76 76),Z1154,Z1154⟩,⟨Z2083,Z6139,Z2083,Z2083⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),Z6731,(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z503,Z4206,(R (R Z7532 u88 88) u104 104),Z503⟩,⟨Z1376,(R Z5418 u90 90),Z1376,Z1376⟩,⟨(R Z2238 u108 108),Z6270,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6931 u70 70),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4782 u8 8) u72 72),(R Z7752 u104 104),(R u15 Z730 15)⟩,⟨(R u22 Z1508 22),Z5827,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2401,Z6420,Z2401,Z2401⟩,⟨(R u63 Z3271 63),(R Z7039 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z972,(R (R Z4896 u8 8) u72 72),Z972,Z972⟩,⟨(R u100 Z1798 100),Z6022,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2610 49),Z6579,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,(R Z7174 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3882,(R (R Z7404 u88 88) u104 104),(R u100 Z177 100)⟩,⟨(R u22 Z1197 22),(R Z5103 u90 90),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2133,Z6170,Z2133,Z2133⟩,⟨(R u113 Z2955 113),Z6782,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4646,(R Z7563 u88 88),(R Z562 u76 76)⟩,⟨Z1403,(R Z5525 u90 90),Z1403,Z1403⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6308,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3177,(R (R (R Z6952 u70 70) u88 88) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4818 u8 8) u72 72) u90 90),(R Z7832 u104 104),(R u79 Z753 79)⟩,⟨Z1542,Z5858,Z1542,Z1542⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z6464,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3357,Z7071,Z3357,Z3357⟩⟩,⟨⟨Z988,(R (R Z4923 u76 76) u90 90),Z988,Z988⟩,⟨Z1885,(R Z6044 u70 70),Z1885,Z1885⟩,⟨(R u49 Z2707 49),Z6616,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3649,(R Z7202 u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3738,Z7236,(R u65 Z28 65)⟩,⟨(R Z1072 u86 86),(R Z4984 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u38 Z1935 38),(R Z6079 u70 70),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2781,Z6668,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4024 u8 8) u72 72),(R Z7489 u88 88),(R u79 Z346 79)⟩,⟨Z1296,Z5183,Z1296,Z1296⟩,⟨Z2153,Z6212,Z2153,Z2153⟩,⟨Z3012,(R Z6890 u70 70),Z3012,Z3012⟩⟩,⟨⟨Z669,(R (R (R Z4745 u8 8) u72 72) u76 76),Z7648,Z669⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5585 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u38 Z2357 38),(R Z6368 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3226 u128 128),(R Z6984 u70 70),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4851 u8 8) u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1631,Z5962,Z1631,Z1631⟩,⟨(R u113 Z2534 113),Z6519,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,(R Z7104 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R Z7277 u104 104),(R u1 Z45 1)⟩,⟨(R u22 Z1090 22),(R Z5031 u76 76),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2016,Z6108,Z2016,Z2016⟩,⟨(R u127 Z2849 127),Z6711,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z459,(R Z4077 u76 76),(R (R Z7515 u88 88) u104 104),Z459⟩,⟨Z1314,Z5267,Z1314,Z1314⟩,⟨(R Z2185 u108 108),Z6244,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3062 127),(R (R Z6910 u70 70) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z710,(R (R Z4765 u8 8) u72 72),(R (R Z7715 u104 104) u116 116),Z710⟩,⟨Z1495,Z5739,Z1495,Z1495⟩,⟨Z2381,(R Z6395 u88 88),Z2381,Z2381⟩,⟨(R u127 Z3258 127),(R (R Z7013 u70 70) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z948,(R (R Z4884 u8 8) u72 72),Z948,Z948⟩,⟨(R u38 Z1730 38),Z5994,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2573 113),(R Z6558 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3574,Z7148,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R Z7340 u116 116),(R u65 Z118 65)⟩,⟨(R Z1176 u88 88),(R Z5052 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2105,Z6146,Z2105,Z2105⟩,⟨(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128),Z6749,(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4374 u90 90),(R Z7542 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1389,Z5495,Z1389,Z1389⟩,⟨(R u44 Z2245 44),(R Z6282 u116 116),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3124,(R Z6935 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4801 u8 8) u72 72),Z7764,(R u15 Z741 15)⟩,⟨Z1512,Z5835,Z1512,Z1512⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6434,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,Z7043,Z3317,Z3317⟩⟩,⟨⟨Z976,(R (R Z4900 u8 8) u72 72),Z976,Z976⟩,⟨Z1817,Z6027,Z1817,Z1817⟩,⟨(R u113 Z2635 113),Z6588,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3617,Z7178,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z3974 u8 8) u72 72) u76 76),(R Z7410 u88 88),(R u1 Z201 1)⟩,⟨Z1259,(R Z5114 u90 90),Z1259,Z1259⟩,⟨(R u44 Z2137 44),(R Z6180 u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2965,(R (R Z6799 u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u44 Z581 44),Z4680,Z7567,(R u44 Z581 44)⟩,⟨Z1407,(R Z5539 u90 90),Z1407,Z1407⟩,⟨Z2319,Z6316,Z2319,Z2319⟩,⟨Z3195,(R (R Z6957 u70 70) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z758,(R (R (R Z4822 u8 8) u72 72) u90 90),Z758,Z758⟩,⟨(R (R Z1551 u86 86) u90 90),Z5865,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2514 49),Z6472,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3417,Z7080,Z3417,Z3417⟩⟩,⟨⟨Z999,(R Z4930 u76 76),Z999,Z999⟩,⟨Z1917,(R Z6050 u70 70),Z1917,Z1917⟩,⟨(R u113 Z2732 113),Z6622,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3684,(R Z7206 u88 88),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3703,(R Z7213 u88 88),(R u1 Z9 1)⟩,⟨(R Z1020 u116 116),(R Z4955 u76 76),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z1923,(R Z6060 u70 70),Z1923,Z1923⟩,⟨(R u113 Z2744 113),(R Z6638 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z3984 u8 8) u72 72),Z7433,(R u65 Z237 65)⟩,⟨(R Z1283 u90 90),Z5141,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2142,Z6190,Z2142,Z2142⟩,⟨Z2984,Z6837,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z622 15),Z4718,Z7596,(R u15 Z622 15)⟩,⟨Z1412,(R Z5561 u90 90),Z1412,Z1412⟩,⟨Z2342,Z6348,Z2342,Z2342⟩,⟨Z3208,(R Z6969 u70 70),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4831 u8 8) u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5871,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2521 49),Z6490,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3452,(R Z7085 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R Z7241 u104 104),(R u65 Z34 65)⟩,⟨(R u22 Z1079 22),(R Z4996 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u38 Z1940 38),(R (R Z6091 u70 70) u116 116),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6691 u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4037 u8 8) u72 72),(R Z7500 u88 88),(R u1 Z414 1)⟩,⟨Z1301,Z5219,Z1301,Z1301⟩,⟨Z2168,(R Z6223 u116 116),Z2168,Z2168⟩,⟨(R Z3017 u90 90),(R Z6899 u70 70),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z689,(R (R (R Z4750 u8 8) u72 72) u76 76),(R Z7671 u104 104),Z689⟩,⟨Z1468,Z5639,Z1468,Z1468⟩,⟨(R u38 Z2362 38),(R (R Z6375 u88 88) u104 104),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3234 63),(R Z6990 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z888,(R (R Z4856 u8 8) u72 72),Z888,Z888⟩,⟨(R (R Z1656 u88 88) u128 128),Z5972,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u49 Z2542 49),Z6530,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3531,Z7112,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,Z7296,(R u65 Z70 65)⟩,⟨(R u22 Z1095 22),(R Z5038 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2027 u104 104),Z6120,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2860,(R Z6716 u70 70),Z2860,Z2860⟩⟩,⟨⟨Z476,Z4122,(R Z7523 u88 88),Z476⟩,⟨Z1363,Z5299,Z1363,Z1363⟩,⟨(R u44 Z2191 44),Z6254,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u44 Z3085 44),(R Z6917 u70 70),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z720,(R (R Z4771 u8 8) u72 72),(R Z7731 u116 116),Z720⟩,⟨Z1501,Z5752,Z1501,Z1501⟩,⟨Z2393,Z6404,Z2393,Z2393⟩,⟨(R (R u127 Z3263 127) u128 128),(R (R Z7020 u70 70) u104 104),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨Z964,(R (R Z4889 u8 8) u72 72),Z964,Z964⟩,⟨(R Z1763 u102 102),Z6007,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2593 u116 116),Z6566,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3585,Z7161,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z139,Z3874,(R (R Z7380 u104 104) u116 116),Z139⟩,⟨(R u22 Z1183 22),Z5062,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2113,(R Z6158 u116 116),Z2113,Z2113⟩,⟨(R u49 Z2932 49),Z6762,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z524 15),Z4510,(R (R (R Z7549 u88 88) u104 104) u116 116),(R u15 Z524 15)⟩,⟨Z1395,Z5506,Z1395,Z1395⟩,⟨(R u44 Z2254 44),Z6290,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3152 127),(R Z6945 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4808 u8 8) u72 72),(R Z7801 u104 104),(R u79 Z746 79)⟩,⟨(R u22 Z1517 22),Z5847,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2454,Z6446,Z2454,Z2454⟩,⟨Z3325,(R Z7054 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z981,(R (R Z4907 u76 76) u90 90),Z981,Z981⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z6034 u70 70),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R Z2668 u36 36),Z6598,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3633,(R Z7188 u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,Z7217,(R u65 Z20 65)⟩,⟨(R u22 Z1025 22),(R (R Z4968 u76 76) u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u38 Z1928 38),(R Z6066 u70 70),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u22 Z2762 22),(R Z6652 u104 104),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u38 Z256 38),(R (R (R Z3996 u8 8) u72 72) u90 90),Z7442,(R u38 Z256 38)⟩,⟨Z1289,Z5147,Z1289,Z1289⟩,⟨Z2146,Z6196,Z2146,Z2146⟩,⟨Z2992,(R Z6881 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4736 u8 8) u72 72) u76 76),(R Z7636 u104 104),(R u79 Z647 79)⟩,⟨Z1425,(R Z5568 u90 90),Z1425,Z1425⟩,⟨Z2347,(R Z6356 u88 88),Z2347,Z2347⟩,⟨Z3212,(R (R Z6975 u70 70) u104 104),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4837 u8 8) u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5883,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),Z6496,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,(R Z7091 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R Z7250 u104 104),(R u1 Z38 1)⟩,⟨(R u22 Z1083 22),(R Z5006 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u38 Z1944 38),(R Z6096 u70 70),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2826 63),Z6699,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4042 u8 8) u72 72),(R (R Z7505 u88 88) u104 104),(R u65 Z437 65)⟩,⟨Z1305,(R Z5231 u90 90),Z1305,Z1305⟩,⟨Z2172,Z6230,Z2172,Z2172⟩,⟨(R u127 Z3045 127),(R (R Z6903 u70 70) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z695,(R (R Z4755 u8 8) u72 72),(R Z7685 u116 116),Z695⟩,⟨Z1478,Z5694,Z1478,Z1478⟩,⟨(R u38 Z2366 38),(R Z6380 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3239 63),(R Z6997 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4877 u8 8) u72 72),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5980,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2546 49),Z6538,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3542,(R Z7121 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R Z7310 u88 88),(R u1 Z91 1)⟩,⟨Z1130,(R Z5043 u76 76),Z1130,Z1130⟩,⟨Z2038,Z6128,Z2038,Z2038⟩,⟨Z2875,(R (R Z6728 u70 70) u116 116),Z2875,Z2875⟩⟩,⟨⟨Z484,Z4146,(R (R Z7528 u88 88) u116 116),Z484⟩,⟨Z1370,Z5308,Z1370,Z1370⟩,⟨Z2235,Z6262,Z2235,Z2235⟩,⟨Z3093,(R (R Z6925 u70 70) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4778 u8 8) u72 72),Z7746,(R u15 Z726 15)⟩,⟨(R u22 Z1505 22),Z5821,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R Z2398 u102 102),Z6412,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3268 63),(R (R Z7035 u70 70) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z969,(R (R Z4893 u8 8) u72 72),Z969,Z969⟩,⟨(R Z1789 u36 36),Z6016,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2597 49),Z6572,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3593,(R Z7171 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3879,Z7397,(R Z165 u36 36)⟩,⟨Z1191,Z5072,Z1191,Z1191⟩,⟨Z2122,Z6166,Z2122,Z2122⟩,⟨(R u113 Z2947 113),(R Z6776 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4626,(R Z7555 u88 88),(R u79 Z555 79)⟩,⟨Z1400,(R Z5518 u90 90),Z1400,Z1400⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6300,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3163 127),(R (R Z6949 u70 70) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4812 u8 8) u72 72),(R Z7829 u104 104),(R u79 Z750 79)⟩,⟨Z1529,Z5853,Z1529,Z1529⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z6456,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3351,(R Z7068 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z985,(R Z4917 u76 76),Z985,Z985⟩,⟨(R u38 Z1873 38),(R Z6040 u70 70),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2672 u36 36),(R Z6604 u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3642,(R Z7199 u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3732,Z7227,(R u65 Z24 65)⟩,⟨Z1065,(R (R Z4976 u76 76) u90 90),Z1065,Z1065⟩,⟨(R u38 Z1932 38),(R Z6071 u70 70),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u38 (R u22 Z2769 22) 38),(R Z6662 u116 116),(R u38 (R u22 Z2769 22) 38),(R u38 (R u22 Z2769 22) 38)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4008 u8 8) u72 72),(R Z7472 u104 104),(R u79 Z341 79)⟩,⟨Z1293,Z5177,Z1293,Z1293⟩,⟨(R u44 Z2150 44),(R Z6208 u104 104),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3003,(R Z6886 u70 70),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4740 u8 8) u72 72) u76 76),Z7644,(R u79 Z658 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5577 u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2352,(R Z6363 u88 88),Z2352,Z2352⟩,⟨Z3223,(R Z6981 u70 70),Z3223,Z3223⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4846 u8 8) u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1627,(R Z5956 u70 70),Z1627,Z1627⟩,⟨(R u113 Z2531 113),Z6510,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3493,Z7096,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3771,Z7268,(R u1 Z42 1)⟩,⟨(R u22 Z1087 22),(R Z5010 u76 76),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2001,Z6102,Z2001,Z2001⟩,⟨(R u127 Z2841 127),(R Z6706 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4069 u76 76),(R Z7511 u88 88),(R u65 Z449 65)⟩,⟨Z1309,Z5254,Z1309,Z1309⟩,⟨Z2182,(R Z6238 u88 88),Z2182,Z2182⟩,⟨(R u127 Z3056 127),(R Z6907 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z704,(R (R Z4762 u8 8) u72 72),Z7695,Z704⟩,⟨Z1482,Z5735,Z1482,Z1482⟩,⟨Z2377,(R (R Z6390 u88 88) u116 116),Z2377,Z2377⟩,⟨(R u127 Z3255 127),(R Z7007 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z939,(R (R Z4881 u8 8) u72 72),Z939,Z939⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5988,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2550 49),Z6548,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3564,Z7133,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3849,(R Z7319 u88 88),(R u65 Z115 65)⟩,⟨Z1167,(R Z5049 u76 76),Z1167,Z1167⟩,⟨Z2084,Z6140,Z2084,Z2084⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),(R Z6741 u104 104),(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4222,(R Z7537 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1382,(R Z5424 u90 90),Z1382,Z1382⟩,⟨(R Z2240 u108 108),Z6272,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3120 u108 108) u128 128),(R (R Z6932 u70 70) u88 88),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4783 u8 8) u72 72),Z7755,(R u15 Z731 15)⟩,⟨(R u22 Z1509 22),Z5828,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6424 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),Z7040,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z973,(R (R Z4897 u8 8) u72 72),Z973,Z973⟩,⟨(R u100 Z1799 100),Z6023,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2632 113),Z6580,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3614,Z7175,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3884,(R Z7407 u88 88),(R u100 Z183 100)⟩,⟨Z1200,(R Z5104 u90 90),Z1200,Z1200⟩,⟨Z2134,Z6172,Z2134,Z2134⟩,⟨(R u113 Z2956 113),(R Z6794 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z568,Z4658,(R (R Z7564 u88 88) u116 116),Z568⟩,⟨Z1404,(R Z5531 u90 90),Z1404,Z1404⟩,⟨Z2295,Z6310,Z2295,Z2295⟩,⟨Z3183,(R (R Z6953 u70 70) u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4819 u8 8) u72 72) u90 90),Z7839,(R u79 Z754 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5859,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2509 49),(R Z6466 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3359,Z7072,Z3359,Z3359⟩⟩,⟨⟨Z989,(R Z4924 u76 76),Z989,Z989⟩,⟨Z1886,(R (R Z6046 u70 70) u88 88),Z1886,Z1886⟩,⟨(R u49 Z2719 49),(R Z6618 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3651,(R Z7203 u88 88),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3739,Z7237,(R u65 Z29 65)⟩,⟨(R Z1074 u86 86),(R Z4988 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u38 Z1936 38),(R Z6080 u70 70),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2790,Z6670,Z2790,Z2790⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4026 u8 8) u72 72),(R Z7490 u88 88),(R Z349 u72 72)⟩,⟨Z1297,Z5186,Z1297,Z1297⟩,⟨Z2154,Z6218,Z2154,Z2154⟩,⟨(R Z3013 u90 90),(R Z6891 u70 70),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z671,(R (R (R Z4746 u8 8) u72 72) u76 76),Z7650,Z671⟩,⟨(R Z1445 u76 76),Z5601,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2358,(R Z6370 u88 88),Z2358,Z2358⟩,⟨(R Z3227 u128 128),(R (R Z6985 u70 70) u104 104),(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4852 u8 8) u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1644,Z5964,Z1644,Z1644⟩,⟨(R u113 Z2536 113),(R Z6522 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3500,Z7106,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3797,Z7288,(R u65 Z63 65)⟩,⟨(R u22 Z1091 22),(R Z5032 u76 76),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2019,Z6110,Z2019,Z2019⟩,⟨(R u127 Z2850 127),Z6712,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z465,(R Z4090 u76 76),(R Z7518 u88 88),Z465⟩,⟨Z1341,Z5290,Z1341,Z1341⟩,⟨(R Z2186 u108 108),Z6246,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3063 127),(R Z6913 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z713,(R (R Z4766 u8 8) u72 72),(R Z7716 u104 104),Z713⟩,⟨Z1496,Z5741,Z1496,Z1496⟩,⟨Z2384,(R Z6396 u88 88),Z2384,Z2384⟩,⟨(R u127 Z3259 127),(R Z7014 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z949,(R (R Z4885 u8 8) u72 72),Z949,Z949⟩,⟨(R Z1736 u36 36),Z5996,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2574 113),(R Z6559 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3575,(R (R Z7155 u104 104) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,Z7341,(R u65 Z126 65)⟩,⟨(R Z1177 u88 88),(R Z5053 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2107,Z6147,Z2107,Z2107⟩,⟨Z2912,(R Z6750 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R Z510 u90 90),(R Z4378 u90 90),(R (R Z7543 u88 88) u116 116),(R Z510 u90 90)⟩,⟨Z1390,Z5497,Z1390,Z1390⟩,⟨(R u44 Z2246 44),(R Z6283 u116 116),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3127 63),(R Z6936 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4802 u8 8) u72 72),Z7765,(R u79 Z742 79)⟩,⟨Z1513,Z5839,Z1513,Z1513⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6436,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,(R Z7046 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z977,(R (R Z4901 u8 8) u72 72),Z977,Z977⟩,⟨(R u100 Z1848 100),Z6028,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2636 113),(R Z6590 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3618,(R Z7181 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z3976 u8 8) u72 72) u76 76),Z7412,(R u1 Z206 1)⟩,⟨Z1260,Z5116,Z1260,Z1260⟩,⟨(R u44 Z2138 44),Z6182,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2972,(R (R Z6803 u88 88) u116 116),Z2972,Z2972⟩⟩,⟨⟨(R u44 Z585 44),Z4685,Z7576,(R u44 Z585 44)⟩,⟨Z1408,(R Z5540 u90 90),Z1408,Z1408⟩,⟨Z2326,Z6318,Z2326,Z2326⟩,⟨Z3199,(R (R Z6958 u70 70) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4823 u8 8) u72 72) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5867,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2515 49),Z6480,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3418,Z7081,Z3418,Z3418⟩⟩,⟨⟨Z1004,(R Z4931 u76 76),Z1004,Z1004⟩,⟨(R Z1918 u102 102),(R Z6051 u70 70),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2733 113),Z6624,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3686,(R Z7207 u88 88),Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31603 ok31603)
