import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s25444 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95668450738200) (lf 9002839868166017318962) (lf 90117)) (node (lf 26940786647049) (lf 1080963973643681816) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912858300615) (lf 1098953083654496264) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121147495) (lf 747672308155727880) (lf 8121147495) (lf 8121147495))) (node (node (lf 2885787659) (lf 11543511075) (lf 9002947965552190685254) (lf 2885787659)) (node (lf 7852154917) (lf 963864889532268584) (lf 7852154917) (lf 7852154917)) (node (lf 121510599237829) (lf 108864469516324) (lf 121510599237829) (lf 121510599237829)) (node (lf 2105567) (lf 9002812825677532119052) (lf 2105567) (lf 2105567))) (node (node (lf 116558232961156) (lf 1080977173353726030) (lf 116558232961156) (lf 116558232961156)) (node (lf 94905178124558541550665770) (lf 954876382243618894) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103053766813) (lf 118760075051058) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326245) (lf 7674692292762348781588) (lf 3326245) (lf 3326245))) (node (node (lf 270359) (lf 138550008840208) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 963875879816708160) (lf 1630403) (lf 1630403)) (node (lf 16980517099) (lf 118760812568650) (lf 16980517099) (lf 16980517099)) (node (lf 3514795) (lf 990906273405468708) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 138549404860440) (lf 1098997068280528946) (lf 1597579)) (node (lf 8633859947400709554314) (lf 8053850136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843434513) (lf 936825694683004940) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389615707) (lf 6789203534629336137736) (lf 8389615707) (lf 8389615707))) (node (node (lf 1206980094371930116) (lf 95668451147822) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 65424633258023) (lf 8855301938875533361192) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003847) (lf 860285396503117862) (lf 65426781003847) (lf 65426781003847)) (node (lf 8658067521) (lf 747678904554389524) (lf 8658067521) (lf 8658067521))) (node (node (lf 10330320810210796666888) (lf 131952335061104) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35738222026781) (lf 1080983768879988826) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095471648) (lf 118760075100216) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3391803) (lf 1098997066267262996) (lf 3391803) (lf 3391803))) (node (node (lf 1826971) (lf 954868679756480528) (lf 1826971) (lf 1826971)) (node (lf 1035941177349128326) (lf 1135020364117311566) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194319) (lf 118761349439570) (lf 16175194319) (lf 16175194319)) (node (lf 3506553) (lf 972891879862042662) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000375941) (lf 107212853477404) (lf 972891881070002232) (lf 10000375941)) (node (lf 855780147877691534) (lf 1080958479038808092) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605092925651) (lf 1004400583371014164) (lf 133605092925651) (lf 133605092925651)) (node (lf 14020102025499227619388) (lf 972885280778911752) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 26939175837705) (lf 107214598504502) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653868811560468630) (lf 927837192293302318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564376788) (lf 118758665084970) (lf 14564376788) (lf 14564376788)) (node (lf 3285391) (lf 9002758786880050085908) (lf 3285391) (lf 3285391))) (node (node (lf 14698373275) (lf 138546786795536) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472861) (lf 8855301942174068244526) (lf 139101174472861) (lf 139101174472861)) (node (lf 1597603) (lf 891820484734795844) (lf 1597603) (lf 1597603)) (node (lf 3342661) (lf 14495907876) (lf 3342661) (lf 3342661))) (node (node (lf 6509830161) (lf 1135026961187029008) (lf 6509830161) (lf 6509830161)) (node (lf 14698537163) (lf 1135026961187078234) (lf 14698537163) (lf 14698537163)) (node (lf 2105585) (lf 5460866824533992112136) (lf 2105585) (lf 2105585)) (node (lf 10938941456) (lf 882806686598234160) (lf 10938941456) (lf 10938941456)))) (node (node (node (lf 13356032135) (lf 107213658980392) (lf 9002947960054632546364) (lf 13356032135)) (node (lf 3959873587) (lf 8043735265026314502172) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 990873288258060308) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664395965) (lf 972858892767887372) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12013756563) (lf 1135014320964337722) (lf 12013756563) (lf 12013756563)) (node (lf 8120639513) (lf 100067101835318) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057755) (lf 14497079344) (lf 68725987057755) (lf 68725987057755)) (node (lf 3490073) (lf 6936777493816350752788) (lf 3490073) (lf 3490073))) (node (node (lf 103914386186389) (lf 963862685005709328) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222010417) (lf 8855401025763917086774) (lf 35738222010417) (lf 35738222010417)) (node (lf 16175128745) (lf 1004413780866187334) (lf 16175128745) (lf 16175128745)) (node (lf 3195219) (lf 118759604289572) (lf 3195219) (lf 3195219))) (node (node (lf 100616656707719) (lf 102266124582936) (lf 100616656707719) (lf 100616656707719)) (node (lf 1712325) (lf 860288693024784392) (lf 1712325) (lf 1712325)) (node (lf 2007157) (lf 6936642379230459625480) (lf 2007157) (lf 2007157)) (node (lf 113262784528400) (lf 1098986069003108400) (lf 113262784528400) (lf 113262784528400))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214866432024) (lf 9002857882564526833714) (lf 77978150488493595035746308)) (node (lf 11342766217) (lf 1080969471201902616) (lf 11342766217) (lf 11342766217)) (node (lf 131405532684431) (lf 76972189581324) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880279) (lf 8117315064743311228936) (lf 16577880279) (lf 16577880279))) (node (node (lf 9597722763) (lf 131954482970736) (lf 1098997069891141706) (lf 9597722763)) (node (lf 7852236857) (lf 94569275260968) (lf 7852236857) (lf 7852236857)) (node (lf 119311307415701) (lf 114362027737124) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056383) (lf 8117396131735627300876) (lf 2056383) (lf 2056383))) (node (node (lf 1677910023) (lf 117658683703382) (lf 1677910023) (lf 1677910023)) (node (lf 103916399648939) (lf 113261241368654) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135028616763703452) (lf 1004423675128807474) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3162411) (lf 7748515297854340235284) (lf 3162411) (lf 3162411))) (node (node (lf 188431) (lf 95663954444304) (lf 188431) (lf 188431)) (node (lf 6778691653) (lf 105561170116672) (lf 6778691653) (lf 6778691653)) (node (lf 1925293) (lf 1098989372571549770) (lf 1925293) (lf 1925293)) (node (lf 3375473) (lf 134154915053604) (lf 3375473) (lf 3375473)))) (node (node (node (lf 872488965) (lf 107213927710748) (lf 9002857885863061717048) (lf 872488965)) (node (lf 12684992683) (lf 6420223628153316507676) (lf 12684992683) (lf 12684992683)) (node (lf 62128917192721) (lf 122610043158540) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980599019) (lf 9002812823478508863496) (lf 16980599019) (lf 16980599019))) (node (node (lf 774704907278172292) (lf 95668451344430) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93696104730989123407855638) (lf 8855392010868080934952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415315) (lf 936839988334166054) (lf 135804250415315) (lf 135804250415315)) (node (lf 8657969249) (lf 828743699055018004) (lf 8657969249) (lf 8657969249))) (node (node (lf 10330428900450345582600) (lf 138549404860536) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723570860061) (lf 11543707744) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 882808887433527356) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 846767993437601828) (lf 3350935) (lf 3350935))) (node (node (lf 1564815) (lf 1135012667535654928) (lf 1564815) (lf 1564815)) (node (lf 4765294601) (lf 9298122900026426048596) (lf 4765294601) (lf 4765294601)) (node (lf 16040911055) (lf 1004423677276291154) (lf 16040911055) (lf 16040911055)) (node (lf 3375485) (lf 990885382684278826) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1105927) (lf 107212853674012) (lf 990910677626093624) (lf 1105927)) (node (lf 35737416622121) (lf 8855220867485170778140) (lf 35737416622121) (lf 35737416622121)) (node (lf 133605361377491) (lf 1004406080929234964) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599029) (lf 972888579313844232) (lf 16980599029) (lf 16980599029))) (node (node (lf 82209907356971112272592904) (lf 878307492936286266) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825655833) (lf 95669055127598) (lf 3825655833) (lf 3825655833)) (node (lf 51133398278219) (lf 1098983323848310826) (lf 51133398278219) (lf 51133398278219)) (node (lf 3178765) (lf 9002776801278559600660) (lf 3178765) (lf 3178765))) (node (node (lf 51129505521677) (lf 819740897712504848) (lf 51129505521677) (lf 51129505521677)) (node (lf 1135012671898730652) (lf 8855392014166615818286) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6778560549) (lf 936856481008582724) (lf 6778560549) (lf 6778560549)) (node (lf 3457353) (lf 846774590507466788) (lf 3457353) (lf 3457353))) (node (node (lf 319523) (lf 131949449314320) (lf 319523) (lf 319523)) (node (lf 14698504331) (lf 1135039055815180400) (lf 14698504331) (lf 14698504331)) (node (lf 7852679251) (lf 6789032397843495747592) (lf 7852679251) (lf 7852679251)) (node (lf 92369915805712) (lf 1098979471933243440) (lf 92369915805712) (lf 92369915805712)))) (node (node (node (lf 22541666230281) (lf 100067102187574) (lf 972886384317087812) (lf 22541666230281)) (node (lf 1089973376620322978) (lf 981870487116922908) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045589) (lf 1099000914557960212) (lf 64327672045589) (lf 64327672045589)) (node (lf 1056887) (lf 936825693676011532) (lf 1056887) (lf 1056887))) (node (node (lf 1677893651) (lf 963877535526600768) (lf 1677893651) (lf 1677893651)) (node (lf 66524279021593) (lf 102266124894266) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718605853) (lf 120952655151152) (lf 68725718605853) (lf 68725718605853)) (node (lf 3440925) (lf 7748434233061047418900) (lf 3440925) (lf 3440925))) (node (node (lf 103914654638229) (lf 1134999473395925008) (lf 103914654638229) (lf 103914654638229)) (node (lf 141300197728441) (lf 1080963974181027894) (lf 141300197728441) (lf 141300197728441)) (node (lf 1884328) (lf 945864779774967878) (lf 1884328) (lf 1884328)) (node (lf 3424599) (lf 118759872757796) (lf 3424599) (lf 3424599))) (node (node (lf 8486322024707362447522) (lf 117659287601176) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1712269) (lf 891817738707189768) (lf 1712269) (lf 1712269)) (node (lf 8389599349) (lf 9002677715489687502856) (lf 8389599349) (lf 8389599349)) (node (lf 119859854393360) (lf 936859778536783920) (lf 119859854393360) (lf 119859854393360))))) (node (node (node (node (lf 1335429) (lf 117658683621400) (lf 8117459203021131530290) (lf 1335429)) (node (lf 10994736874783047434250) (lf 981901273039798296) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092566125265038) (lf 860285394758287372) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577650871) (lf 828737101985349640) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476885643) (lf 138551552737404) (lf 990910679370924114) (lf 11476885643)) (node (lf 4093943829) (lf 783718700582027304) (lf 4093943829) (lf 4093943829)) (node (lf 134705007206549) (lf 14497079332) (lf 134705007206549) (lf 134705007206549)) (node (lf 1958111) (lf 9002857861673805905932) (lf 1958111) (lf 1958111))) (node (node (lf 12282159251) (lf 1080983768276009050) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 116559776055380) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 882810542673657912) (lf 778327) (lf 778327)) (node (lf 3211569) (lf 9002902902068126203924) (lf 3211569) (lf 3211569))) (node (node (lf 1319067) (lf 864791188308672528) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 8043735292514105196622) (lf 1630279) (lf 1630279)) (node (lf 2072749) (lf 118761215221840) (lf 2072749) (lf 2072749)) (node (lf 3506545) (lf 936839987327270950) (lf 3506545) (lf 3506545)))) (node (node (node (lf 2483134469) (lf 878301993364799516) (lf 9002893914660080746552) (lf 2483134469)) (node (lf 1433647) (lf 819749700650844188) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 105013292859412) (lf 1728595) (lf 1728595)) (node (lf 16846315707) (lf 8117396129536604045320) (lf 16846315707) (lf 16846315707))) (node (node (lf 11745222795) (lf 864791194952532022) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 1080956277062631464) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571270) (lf 1098983323579875366) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249050817) (lf 909808493555646484) (lf 17249050817) (lf 17249050817))) (node (node (lf 6107389979) (lf 11542921232) (lf 6107389979) (lf 6107389979)) (node (lf 8389107741) (lf 138550008840312) (lf 8389107741) (lf 8389107741)) (node (lf 1925351) (lf 936852082962071612) (lf 1925351) (lf 1925351)) (node (lf 3473729) (lf 846770192460890148) (lf 3473729) (lf 3473729))) (node (node (lf 2214830105) (lf 113257751363600) (lf 2214830105) (lf 2214830105)) (node (lf 180325276237832) (lf 1080980466318442580) (lf 180325276237832) (lf 180325276237832)) (node (lf 1974385) (lf 120960775348316) (lf 1974385) (lf 1974385)) (node (lf 3506557) (lf 9002893906963499352106) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9597689991) (lf 107213927809064) (lf 7674728343549600366652) (lf 9597689991)) (node (lf 62126769446959) (lf 837755299040804892) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929188018558074372242) (lf 891794096455729172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139105067049149) (lf 9002947931467330224136) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1812111379) (lf 981891933633462330) (lf 1812111379) (lf 1812111379)) (node (lf 31339772715033) (lf 837769597792239670) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003407855819) (lf 105015977410608) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326221) (lf 882786895388868628) (lf 3326221) (lf 3326221))) (node (node (lf 51131384569869) (lf 1080949679992307728) (lf 51131384569869) (lf 51131384569869)) (node (lf 516155) (lf 1080959576134516782) (lf 516155) (lf 516155)) (node (lf 2023655) (lf 118760409915460) (lf 2023655) (lf 2023655)) (node (lf 3260747) (lf 118759201587236) (lf 3260747) (lf 3260747))) (node (node (lf 1466531) (lf 85769960259608) (lf 1466531) (lf 1466531)) (node (lf 14832771275) (lf 666607518017028104) (lf 14832771275) (lf 14832771275)) (node (lf 16443662547) (lf 972854494452875272) (lf 16443662547) (lf 16443662547)) (node (lf 95668450738192) (lf 118759872757808) (lf 95668450738192) (lf 95668450738192)))) (node (node (node (lf 79790579942186610048679940) (lf 105564659515427) (lf 9002947964452679057476) (lf 79790579942186610048679940)) (node (lf 4094107699) (lf 1134992876326617116) (lf 4094107699) (lf 4094107699)) (node (lf 119311307530437) (lf 6375735332) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007711) (lf 972870987395973132) (lf 1007711) (lf 1007711))) (node (node (lf 1677893637) (lf 1080971125838446656) (lf 1677893637) (lf 1677893637)) (node (lf 12886417590) (lf 927847087897952320) (lf 12886417590) (lf 12886417590)) (node (lf 68725718556701) (lf 860290894866645042) (lf 68725718556701) (lf 68725718556701)) (node (lf 3408159) (lf 7305739396888977145876) (lf 3408159) (lf 3408159))) (node (node (lf 121508719730829) (lf 105564659515408) (lf 121508719730829) (lf 121508719730829)) (node (lf 1153027620231151776) (lf 963872581281824826) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1958123) (lf 122610043633734) (lf 1958123) (lf 1958123)) (node (lf 3244381) (lf 936856480001851428) (lf 3244381) (lf 3244381))) (node (node (lf 1384489) (lf 11543707672) (lf 1384489) (lf 1384489)) (node (lf 1810573) (lf 945830694914506760) (lf 1810573) (lf 1810573)) (node (lf 139104664576213) (lf 828737101985251336) (lf 139104664576213) (lf 139104664576213)) (node (lf 131954482479120) (lf 1098992666072973360) (lf 131954482479120) (lf 131954482479120))))) (node (node (node (node (lf 1335431) (lf 13087014936) (lf 972891880667349042) (lf 1335431)) (node (lf 129204361732267) (lf 117655797940248) (lf 129204361732267) (lf 129204361732267)) (node (lf 7583965263) (lf 882810539720867852) (lf 7583965263) (lf 7583965263)) (node (lf 1693423836756623416) (lf 936823494652854280) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 9887580933094851559428) (lf 864786796906020910) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11363716799950966112276) (lf 7084369471799921393704) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9003002018649834406036) (lf 122610311200804) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105473) (lf 9002902897670079692812) (lf 2105473) (lf 2105473))) (node (node (lf 14429905047) (lf 131954482479200) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 117659287683158) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827023) (lf 909828286174543928) (lf 1827023) (lf 1827023)) (node (lf 3359031) (lf 8117504222524730900500) (lf 3359031) (lf 3359031))) (node (node (lf 1826977) (lf 1135007169977434128) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 981897974907617358) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584210991) (lf 1004423677142073424) (lf 7584210991) (lf 7584210991)) (node (lf 3408249) (lf 9002812839971183280166) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630814725) (lf 878307490923020316) (lf 8117459206319666413624) (lf 4630814725)) (node (lf 25841409253391) (lf 954857689472204828) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438002440724053245970) (lf 747678908379611156) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298289549712696230074) (lf 7674692286165279014920) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892968591) (lf 107214598307894) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 1134999473396580392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 882810541734133802) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 990873288056274964) (lf 3187075) (lf 3187075))) (node (node (lf 12550643867) (lf 105557411430416) (lf 12550643867) (lf 12550643867)) (node (lf 103916399599773) (lf 819750797746552878) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990891) (lf 990895278490615868) (lf 1990891) (lf 1990891)) (node (lf 3178821) (lf 103358119936036) (lf 3178821) (lf 3178821))) (node (node (lf 2214797329) (lf 1080980466318344208) (lf 2214797329) (lf 2214797329)) (node (lf 12175256455500754599946) (lf 1135024762163822678) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13577380161132323012656) (lf 134155385634932) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3408255) (lf 846774590507466800) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11208351879) (lf 927848736896958504) (lf 9002902924058358759484) (lf 11208351879)) (node (lf 62125695639569) (lf 9298023790048298139676) (lf 62125695639569) (lf 62125695639569)) (node (lf 51132995625029) (lf 945860935041040404) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249050845) (lf 666609713886167052) (lf 17249050845) (lf 17249050845))) (node (node (lf 10134659219) (lf 1080971125435793466) (lf 10134659219) (lf 10134659219)) (node (lf 4362543129) (lf 963870387358842934) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956933029609626) (lf 111063492804656) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522833) (lf 118757188304916) (lf 3522833) (lf 3522833))) (node (node (lf 85837127663781805736280076) (lf 783718697226534928) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 864791192066850870) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 1098986074036666436) (lf 16040911015) (lf 16040911015)) (node (lf 3457359) (lf 891813885987192868) (lf 3457359) (lf 3457359))) (node (node (lf 88859811120682653817520134) (lf 1080956277062172696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13624713357) (lf 765686709819359240) (lf 13624713357) (lf 13624713357)) (node (lf 16846315731) (lf 6124985639985762959368) (lf 16846315731) (lf 16846315731)) (node (lf 102265520603152) (lf 936856480001851440) (lf 102265520603152) (lf 102265520603152)))) (node (node (node (lf 92368171745412) (lf 113262785298510) (lf 990910678431400004) (lf 92368171745412)) (node (lf 4094058533) (lf 819749701456150568) (lf 4094058533) (lf 4094058533)) (node (lf 121510330785941) (lf 105015977410596) (lf 121510330785941) (lf 121510330785941)) (node (lf 115457138689183988937637950) (lf 936825693676109836) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 117108525670533) (lf 1135014321366990912) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 105564659777600) (lf 1531963) (lf 1531963)) (node (lf 139103053766869) (lf 891810589130145842) (lf 139103053766869) (lf 139103053766869)) (node (lf 3178789) (lf 8117396136133673811988) (lf 3178789) (lf 3178789))) (node (node (lf 8117414157133615939724) (lf 119858310889488) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 581699) (lf 8043735284817523802176) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 1098987168514957382) (lf 16040943787) (lf 16040943787)) (node (lf 3408225) (lf 118760543928356) (lf 3408225) (lf 3408225))) (node (node (lf 31339370061863) (lf 1080959575597105176) (lf 31339370061863) (lf 31339370061863)) (node (lf 61028331806791) (lf 990866691188293640) (lf 61028331806791) (lf 61028331806791)) (node (lf 138554908754132) (lf 936823494652755976) (lf 138554908754132) (lf 138554908754132)) (node (lf 138551552344080) (lf 134154915053616) (lf 138551552344080) (lf 138551552344080)))))) (node (node (node (node (node (lf 155653) (lf 107214061027352) (lf 7674692309255023198258) (lf 155653)) (node (lf 31338833158153) (lf 100063611633688) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405666967695) (lf 860268902083624972) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121147479) (lf 6789149491433807593480) (lf 8121147479) (lf 8121147479))) (node (node (lf 5033271307) (lf 11544060000) (lf 9002956972751445442630) (lf 5033271307)) (node (lf 7852154901) (lf 981879288041783336) (lf 7852154901) (lf 7852154901)) (node (lf 134705007239381) (lf 108858027065380) (lf 134705007239381) (lf 134705007239381)) (node (lf 2105535) (lf 6936804511016068513804) (lf 2105535) (lf 2105535))) (node (node (lf 954848892909928580) (lf 1135020368882270286) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550665754) (lf 981897980007891022) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353237) (lf 118759201955890) (lf 16980353237) (lf 16980353237)) (node (lf 3162407) (lf 7748479269057321205780) (lf 3162407) (lf 3162407))) (node (node (lf 778273) (lf 819750793317302288) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 981890278326222912) (lf 1663171) (lf 1663171)) (node (lf 1974507) (lf 122610043666506) (lf 1974507) (lf 1974507)) (node (lf 3539297) (lf 1098992666072973348) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1335443) (lf 138551552344088) (lf 9003001997752602951730) (lf 1335443)) (node (lf 8633913990596238000266) (lf 131949449314328) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7584096337) (lf 945832893937762316) (lf 7584096337) (lf 7584096337)) (node (lf 8389615675) (lf 6936777487219280986120) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537246859) (lf 107214061436974) (lf 10537246859) (lf 10537246859)) (node (lf 65424633258007) (lf 864783495485456424) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 860288695038050342) (lf 65426780905495) (lf 65426780905495)) (node (lf 8658034801) (lf 765693303332306964) (lf 8658034801) (lf 8658034801))) (node (node (lf 10330428900450345598996) (lf 131954482544752) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723839311931) (lf 119858311135322) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450596896) (lf 122610043519032) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3440955) (lf 9003001981259928535060) (lf 3440955) (lf 3440955))) (node (node (lf 1237135) (lf 105559559241744) (lf 1237135) (lf 1237135)) (node (lf 1035945575395639430) (lf 1080977168320561230) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194287) (lf 122610043732050) (lf 16175194287) (lf 16175194287)) (node (lf 3539321) (lf 828755793683021866) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221601413) (lf 1080953531236483100) (lf 8117504242315940200504) (lf 13221601413)) (node (lf 1071961176664260774) (lf 94568469954588) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 118211795902611) (lf 860288693830090772) (lf 118211795902611) (lf 118211795902611)) (node (lf 114852675792889672658288700) (lf 9002893888271801679880) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 44531361882121) (lf 1135007172595253302) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515577) (lf 954858790057574446) (lf 1515577) (lf 1515577)) (node (lf 1777878) (lf 122610043404330) (lf 1777878) (lf 1777878)) (node (lf 3293443) (lf 765693303735009300) (lf 3293443) (lf 3293443))) (node (node (lf 8043618171440365453450) (lf 756690501989793808) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905906333) (lf 864786794020339758) (lf 139100905906333) (lf 139100905906333)) (node (lf 1089999768120737954) (lf 909834889686761540) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3162439) (lf 120952453464100) (lf 3162439) (lf 3162439))) (node (node (lf 6510092321) (lf 131948912312336) (lf 6510092321) (lf 6510092321)) (node (lf 15772278987) (lf 9298239996915272777818) (lf 15772278987) (lf 15772278987)) (node (lf 1974481) (lf 630578717038575624) (lf 1974481) (lf 1974481)) (node (lf 13086425104) (lf 936849882931986480) (lf 13086425104) (lf 13086425104)))) (node (node (node (lf 7305658333200028598407) (lf 1135014319756378152) (lf 9002956967253887303740) (lf 7305658333200028598407)) (node (lf 133603213631667) (lf 954848889352650780) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158293) (lf 1004423673115541524) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980353213) (lf 9002677717688710758412) (lf 16980353213) (lf 16980353213))) (node (node (lf 14161436819) (lf 927848738507571264) (lf 14161436819) (lf 14161436819)) (node (lf 35737953443865) (lf 1135007173199233078) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555816989) (lf 14496292912) (lf 53332555816989) (lf 53332555816989)) (node (lf 3244315) (lf 7231925398996240449556) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230805) (lf 92365419511824) (lf 121506572230805) (lf 121506572230805)) (node (lf 96718788228421268288241696) (lf 963870383869182006) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1966310) (lf 936857586962661446) (lf 1966310) (lf 1966310)) (node (lf 3227987) (lf 990893079265738788) (lf 3227987) (lf 3227987))) (node (node (lf 127005875314855) (lf 105564659515416) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027366541) (lf 828737104602660872) (lf 14027366541) (lf 14027366541)) (node (lf 8121131123) (lf 7674512142180183867400) (lf 8121131123) (lf 8121131123)) (node (lf 116561319460880) (lf 936857579513495600) (lf 116561319460880) (lf 116561319460880))))) (node (node (node (node (lf 1106053) (lf 105564055535640) (lf 7674728338052042227762) (lf 1106053)) (node (lf 12416524425) (lf 105561169854488) (lf 12416524425) (lf 12416524425)) (node (lf 8781650092566125297862) (lf 747674510333100044) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880247) (lf 765686706665242632) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403029131) (lf 11544060024) (lf 990910679236706384) (lf 10403029131)) (node (lf 3825508373) (lf 1135001675372658728) (lf 3825508373) (lf 3825508373)) (node (lf 134704738771093) (lf 114355585286180) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023663) (lf 9002839847275296391180) (lf 2023663) (lf 2023663))) (node (node (lf 3691192343) (lf 117660831187030) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393267) (lf 1135020367338766414) (lf 138001394393267) (lf 138001394393267)) (node (lf 1826911) (lf 1098983324385181746) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 8117450179329202356244) (lf 3195179) (lf 3195179))) (node (node (lf 778263) (lf 1080959575597105168) (lf 778263) (lf 778263)) (node (lf 11953940565910645915652) (lf 1080969471739166784) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2072817) (lf 1098989367538212938) (lf 2072817) (lf 2072817)) (node (lf 3408241) (lf 1098999263142838308) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2483101701) (lf 783715955829489692) (lf 7674728341350577111096) (lf 2483101701)) (node (lf 11611234445) (lf 8855193845887406506012) (lf 11611234445) (lf 11611234445)) (node (lf 12396716473473078771728) (lf 990868890211549196) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16980599003) (lf 6936804508817045258248) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154255887) (lf 107214061633582) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 954855488033030184) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441649815) (lf 118758396649510) (lf 119311441649815) (lf 119311441649815)) (node (lf 8657969217) (lf 846758097832935444) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269787) (lf 138551552344184) (lf 1269787) (lf 1269787)) (node (lf 4362575901) (lf 138550008840288) (lf 4362575901) (lf 4362575901)) (node (lf 876647) (lf 909832140706365500) (lf 876647) (lf 876647)) (node (lf 3375425) (lf 936839987327189028) (lf 3375425) (lf 3375425))) (node (node (lf 1826959) (lf 981897974504865808) (lf 1826959) (lf 1826959)) (node (lf 5436399625) (lf 981901273442500692) (lf 5436399625) (lf 5436399625)) (node (lf 16040911023) (lf 1098993770618060882) (lf 16040911023) (lf 16040911023)) (node (lf 3391869) (lf 6936777505910978658346) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2617319431) (lf 1134996726765027356) (lf 1098997068683182136) (lf 2617319431)) (node (lf 26941189333009) (lf 783712105122873372) (lf 26941189333009) (lf 26941189333009)) (node (lf 133605092909203) (lf 882810540257738772) (lf 133605092909203) (lf 133605092909203)) (node (lf 139105067245757) (lf 9002920909869565952008) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 82209907429036952849072140) (lf 927848738104918074) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639543) (lf 1080959579624177710) (lf 8120639543) (lf 8120639543)) (node (lf 67626072629275) (lf 105015306240048) (lf 67626072629275) (lf 67626072629275)) (node (lf 3195149) (lf 801722100888240148) (lf 3195149) (lf 3195149))) (node (node (lf 33537050976269) (lf 864776894657298448) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135011022429847708) (lf 1080959575597514798) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892455) (lf 1004417079266902084) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 882803388063301668) (lf 3162443) (lf 3162443))) (node (node (lf 352291) (lf 1135039055815114768) (lf 352291) (lf 352291)) (node (lf 129207314800843) (lf 14497079391) (lf 129207314800843) (lf 129207314800843)) (node (lf 7718199347) (lf 6936606350433440595976) (lf 7718199347) (lf 7718199347)) (node (lf 107213658325008) (lf 891816085010481200) (lf 107213658325008) (lf 107213658325008)))) (node (node (node (lf 1677860873) (lf 107214598930486) (lf 9002902928456405270596) (lf 1677860873)) (node (lf 1089971177395601554) (lf 8855419025868775440412) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135043605) (lf 105014500835364) (lf 64327135043605) (lf 64327135043605)) (node (lf 1056879) (lf 118756651335692) (lf 1056879) (lf 1056879))) (node (node (lf 46730922074131) (lf 981891934036115520) (lf 46730922074131) (lf 46730922074131)) (node (lf 106115288719529) (lf 1080966176693944378) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725987057749) (lf 122610311200816) (lf 68725987057749) (lf 68725987057749)) (node (lf 3490077) (lf 9002812830075578630164) (lf 3490077) (lf 3490077))) (node (node (lf 103914386137229) (lf 95669054717968) (lf 103914386137229) (lf 103914386137229)) (node (lf 869299194305118368) (lf 1135007169977974838) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1966248) (lf 1004418178912763974) (lf 1966248) (lf 1966248)) (node (lf 3359067) (lf 990895278289027108) (lf 3359067) (lf 3359067))) (node (node (lf 8486285992611741450374) (lf 119858310889496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1810629) (lf 909801897895477256) (lf 1810629) (lf 1810629)) (node (lf 8121131109) (lf 747672307484622856) (lf 8121131109) (lf 8121131109)) (node (lf 10939531280) (lf 945870276460675120) (lf 10939531280) (lf 10939531280))))) (node (node (node (node (lf 1597573) (lf 117660831105048) (lf 9002902918560800620594) (lf 1597573)) (node (lf 10994736881380117200906) (lf 116554675683352) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092016033906830) (lf 801717705861644300) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710259515448) (lf 846751500763267080) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13624500363) (lf 819750800632234030) (lf 1098997070428012626) (lf 13624500363)) (node (lf 7852236837) (lf 8855220874082240544808) (lf 7852236837) (lf 7852236837)) (node (lf 134704470204565) (lf 14967046180) (lf 134704470204565) (lf 134704470204565)) (node (lf 1958079) (lf 7674728317161321299980) (lf 1958079) (lf 1958079))) (node (node (lf 14429642899) (lf 119859854639194) (lf 14429642899) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 1080980470345105492) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 882806688410271800) (lf 778319) (lf 778319)) (node (lf 3244337) (lf 972888580119150612) (lf 3244337) (lf 3244337))) (node (node (lf 1319063) (lf 100062001020944) (lf 1319063) (lf 1319063)) (node (lf 5839118407) (lf 954876377143345230) (lf 5839118407) (lf 5839118407)) (node (lf 138554573144236) (lf 122610043715664) (lf 138554573144236) (lf 138554573144236)) (node (lf 3539313) (lf 118758396264486) (lf 3539313) (lf 3539313)))) (node (node (node (lf 4630618117) (lf 837759151358033948) (lf 7674737348549831868472) (lf 4630618117)) (node (lf 26941189349415) (lf 837764099160358940) (lf 26941189349415) (lf 26941189349415)) (node (lf 50033618231379) (lf 81370236092436) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846250203) (lf 9002839845076273135624) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892706443) (lf 878307492667850806) (lf 13892706443) (lf 13892706443)) (node (lf 101717107859607) (lf 92367030583336) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 1098969576328912934) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248952513) (lf 936830091722522644) (lf 17248952513) (lf 17248952513))) (node (node (lf 85232590957988797898440714) (lf 95660598820880) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115557187757) (lf 7084369475098456277038) (lf 106115557187757) (lf 106115557187757)) (node (lf 1990887) (lf 118760075132988) (lf 1990887) (lf 1990887)) (node (lf 3506497) (lf 909820588183601188) (lf 3506497) (lf 3506497))) (node (node (lf 2214830097) (lf 1135020364117164048) (lf 2214830097) (lf 2214830097)) (node (lf 180325276221448) (lf 1135023662652194900) (lf 180325276221448) (lf 180325276221448)) (node (lf 1657395039200723024) (lf 122610312216668) (lf 1657395039200723024) (lf 1657395039200723024)) (node (lf 3539325) (lf 9002902914162754109482) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10134560903) (lf 878301994170105896) (lf 972885284268572732) (lf 10134560903)) (node (lf 62125695688721) (lf 9297996768450533867548) (lf 62125695688721) (lf 62125695688721)) (node (lf 8929206032956583854226) (lf 909808494965243924) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 17249050869) (lf 972892977360420872) (lf 17249050869) (lf 17249050869))) (node (node (lf 3422724115) (lf 102265520914490) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136297) (lf 864791195556511798) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675210) (lf 103360468844592) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440913) (lf 891794094777827348) (lf 3440913) (lf 3440913))) (node (node (lf 85835946946058649289785356) (lf 85769960259600) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516151) (lf 9298239972726016966702) (lf 516151) (lf 516151)) (node (lf 1892551) (lf 122610043617348) (lf 1892551) (lf 1892551)) (node (lf 3293515) (lf 990889780730806308) (lf 3293515) (lf 3293515))) (node (node (lf 10773348921001831055364) (lf 94569274605592) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1712331) (lf 105012487553032) (lf 1712331) (lf 1712331)) (node (lf 16443662515) (lf 8117197971152999383048) (lf 16443662515) (lf 16443662515)) (node (lf 107214061027344) (lf 990895278289027120) (lf 107214061027344) (lf 107214061027344)))) (node (node (node (lf 92368171745412) (lf 105564660326464) (lf 972892981386952772) (lf 92368171745412)) (node (lf 3825623077) (lf 1080949680529866780) (lf 3825623077) (lf 3825623077)) (node (lf 134704738771155) (lf 105015306240036) (lf 134704738771155) (lf 134704738771155)) (node (lf 974959) (lf 801717702841729036) (lf 974959) (lf 974959))) (node (node (lf 5704458261) (lf 105564055994432) (lf 5704458261) (lf 5704458261)) (node (lf 12416630952) (lf 954868685662224448) (lf 12416630952) (lf 12416630952)) (node (lf 12839492374438441861204) (lf 1004406082942500914) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3440927) (lf 7453313349478921994260) (lf 3440927) (lf 3440927))) (node (node (lf 6936696433977169445004) (lf 113261241024528) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1153027620231119008) (lf 981886981401952314) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2056427) (lf 990900776048754758) (lf 2056427) (lf 2056427)) (node (lf 3277149) (lf 118760409694244) (lf 3277149) (lf 3277149))) (node (node (lf 26940786663461) (lf 138550008840216) (lf 26940786663461) (lf 26940786663461)) (node (lf 990906280788394124) (lf 118760074706952) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 138554908754132) (lf 846751500763168776) (lf 138554908754132) (lf 138554908754132)) (node (lf 10939727888) (lf 990907372917112880) (lf 10939727888) (lf 10939727888))))) (node (node (node (node (lf 1597575) (lf 131952334995480) (lf 8117504239017405317170) (lf 1597575)) (node (lf 102815948431499) (lf 119853210615832) (lf 102815948431499) (lf 102815948431499)) (node (lf 5436465169) (lf 882782499154460684) (lf 5436465169) (lf 5436465169)) (node (lf 1693423836756607032) (lf 118756382998536) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1206973497100812292) (lf 878307492130979886) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1499191) (lf 819747499211669544) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 134153237332004) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8658067577) (lf 972891878117212172) (lf 8658067577) (lf 8658067577))) (node (node (lf 963870385950048390) (lf 13087211616) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227823600260169882) (lf 1080981569856733270) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695248) (lf 936853738202202168) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3424567) (lf 9002947938064399990804) (lf 3424567) (lf 3424567))) (node (node (lf 1269911) (lf 102261024309264) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 9298140911126400680014) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449731119) (lf 1098992671106433104) (lf 7449731119) (lf 7449731119)) (node (lf 3424633) (lf 972878685722312742) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9463472261) (lf 927848736091652124) (lf 9002902921859335503928) (lf 9463472261)) (node (lf 61026049810471) (lf 963864888726962204) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020455122562727954) (lf 860280997248581652) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2072701) (lf 972880882732335112) (lf 2072701) (lf 2072701))) (node (node (lf 927837190347636870) (lf 1080963977066709046) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 9076653869361651925158) (lf 819750801236213806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564376788) (lf 936853737262678058) (lf 14564376788) (lf 14564376788)) (node (lf 3219847) (lf 1098959680723779604) (lf 3219847) (lf 3219847))) (node (node (lf 14698127515) (lf 6442647568) (lf 14698127515) (lf 14698127515)) (node (lf 139100906021021) (lf 837765194645454894) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925315) (lf 1098983325056270396) (lf 1925315) (lf 1925315)) (node (lf 3227973) (lf 107756703318052) (lf 3227973) (lf 3227973))) (node (node (lf 4362346521) (lf 1135023662652096528) (lf 4362346521) (lf 4362346521)) (node (lf 12175328513094792527882) (lf 1080981566367072342) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657395039200477232) (lf 1098999268176199772) (lf 1657395039200477232) (lf 1657395039200477232)) (node (lf 3441023) (lf 936846584397054000) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13355835527) (lf 963877533915988008) (lf 9002920938456868274236) (lf 13355835527)) (node (lf 62126769446929) (lf 8043708243428550230044) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327672045651) (lf 1004418175557320724) (lf 64327672045651) (lf 64327672045651)) (node (lf 17249050813) (lf 6789068428839538032652) (lf 17249050813) (lf 17249050813))) (node (node (lf 10403094675) (lf 102265521111098) (lf 10403094675) (lf 10403094675)) (node (lf 8120705081) (lf 981884785868357686) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956382669815962) (lf 111057050353712) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375385) (lf 990873288056373268) (lf 3375385) (lf 3375385))) (node (node (lf 85837127663780156267462668) (lf 837761893560287248) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564855) (lf 9298023804341949300790) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 1098986069003329604) (lf 16577781959) (lf 16577781959)) (node (lf 3490127) (lf 909828284765110308) (lf 3490127) (lf 3490127))) (node (node (lf 100617059377319) (lf 92367030124568) (lf 100617059377319) (lf 100617059377319)) (node (lf 1810635) (lf 105012487651336) (lf 1810635) (lf 1810635)) (node (lf 16846315699) (lf 666607514862911496) (lf 16846315699) (lf 16846315699)) (node (lf 107214866432016) (lf 945863679390810160) (lf 107214866432016) (lf 107214866432016)))) (node (node (node (lf 11275411590) (lf 116561320181844) (lf 1098997069488488516) (lf 11275411590)) (node (lf 4094058517) (lf 864785697729937448) (lf 4094058517) (lf 4094058517)) (node (lf 134704470319301) (lf 122608163455012) (lf 134704470319301) (lf 134704470319301)) (node (lf 2105595) (lf 118756651433996) (lf 2105595) (lf 2105595))) (node (node (lf 85771907383428) (lf 981897981551394894) (lf 85771907383428) (lf 85771907383428)) (node (lf 32439015923739) (lf 1080969475228827712) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733455517) (lf 936846585403932722) (lf 121510733455517) (lf 121510733455517)) (node (lf 3195173) (lf 9002839851673342902292) (lf 3195173) (lf 3195173))) (node (node (lf 8117414155484147122316) (lf 11543511056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 954868680561950784) (lf 614467) (lf 614467)) (node (lf 16846250187) (lf 936859779543466058) (lf 16846250187) (lf 16846250187)) (node (lf 3440993) (lf 1098987168514752548) (lf 3440993) (lf 3440993))) (node (node (lf 26940786663433) (lf 95665565057048) (lf 26940786663433) (lf 26940786663433)) (node (lf 61028197556295) (lf 1004423672310235144) (lf 61028197556295) (lf 61028197556295)) (node (lf 16913440980) (lf 118756382900232) (lf 16913440980) (lf 16913440980)) (node (lf 107212852920344) (lf 1098999263142838320) (lf 107212852920344) (lf 107212852920344)))))) (node (node (node (node (node (lf 90119) (lf 100066497314840) (lf 972880885550907442) (lf 90119)) (node (lf 31339370061833) (lf 102262634922008) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405532717255) (lf 666609717040283660) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147447) (lf 7674593206973476683784) (lf 8121147447) (lf 8121147447))) (node (node (lf 5033385995) (lf 13087637600) (lf 9003002008747719229510) (lf 5033385995)) (node (lf 4094107685) (lf 94569275064360) (lf 4094107685) (lf 4094107685)) (node (lf 121510599237781) (lf 111063492804644) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056439) (lf 7305739392490930634764) (lf 2056439) (lf 2056439))) (node (node (lf 116558702747780) (lf 116559172075604) (lf 116558702747780) (lf 116558702747780)) (node (lf 94905178124558541550600218) (lf 113261241172046) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832803997) (lf 122610043469874) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 8117414150532183326740) (lf 3211559) (lf 3211559))) (node (node (lf 221207) (lf 864786790262095888) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 9298140903429819285568) (lf 1728707) (lf 1728707)) (node (lf 16175161517) (lf 990902975072010314) (lf 16175161517) (lf 16175161517)) (node (lf 3342691) (lf 118761349333028) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1597587) (lf 878294296783290396) (lf 972880885953560632) (lf 1597587)) (node (lf 8633913991695749628042) (lf 138546787581976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510223377) (lf 118760074739724) (lf 6510223377) (lf 6510223377)) (node (lf 8255135803) (lf 7674647250169005228040) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537246853) (lf 1080959579020197934) (lf 10537246853) (lf 10537246853)) (node (lf 93694038668630720082395158) (lf 8043708250025619996712) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856248672278) (lf 1004403883113906214) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8658034785) (lf 81367081975828) (lf 8658034785) (lf 8658034785))) (node (node (lf 10330428896601853558792) (lf 1135039058432458864) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094124061) (lf 1135026964408533082) (lf 4094124061) (lf 4094124061)) (node (lf 843877) (lf 1098983324787834936) (lf 843877) (lf 843877)) (node (lf 3506491) (lf 91262686642212) (lf 3506491) (lf 3506491))) (node (node (lf 1564823) (lf 1080969471201902608) (lf 1564823) (lf 1564823)) (node (lf 8486466157489704943750) (lf 8043744303011894837332) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 990907379560972370) (lf 16040943823) (lf 16040943823)) (node (lf 3187075) (lf 846770192460939306) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 1080971123422527516) (lf 9002947957855609290808) (lf 13221666949)) (node (lf 1071961176664260750) (lf 1135001674567352348) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361361107) (lf 860290892853379092) (lf 133605361361107) (lf 133605361361107)) (node (lf 14020102025499227422780) (lf 972886380290555912) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 44533509398541) (lf 1135014320695902262) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362543159) (lf 963865989312331822) (lf 4362543159) (lf 4362543159)) (node (lf 1777876) (lf 990885382885965866) (lf 1777876) (lf 1777876)) (node (lf 3318163) (lf 6567806583544469602324) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 94568469200912) (lf 1286173) (lf 1286173)) (node (lf 864795044787617948) (lf 9298023799943902789678) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7852564549) (lf 909834883244310596) (lf 7852564549) (lf 7852564549)) (node (lf 3211591) (lf 134148203610148) (lf 3211591) (lf 3211591))) (node (node (lf 12953329821) (lf 8053850128) (lf 12953329821) (lf 12953329821)) (node (lf 13893197963) (lf 131949449314400) (lf 13893197963) (lf 13893197963)) (node (lf 17248952529) (lf 630578717843881992) (lf 17248952529) (lf 17248952529)) (node (lf 89620666875920) (lf 118759604289584) (lf 89620666875920) (lf 89620666875920)))) (node (node (node (lf 1122313) (lf 95669055676462) (lf 1098997068951617596) (lf 1122313)) (node (lf 133602945163411) (lf 9298113862040845713436) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327672045637) (lf 1098983322371915796) (lf 64327672045637) (lf 64327672045637)) (node (lf 9445872513900345000124) (lf 76969035464716) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7748434236364146507923) (lf 954870336271843392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 864793394579767354) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605909) (lf 14967046192) (lf 68725718605909) (lf 68725718605909)) (node (lf 3375389) (lf 7305712375291212873748) (lf 3375389) (lf 3375389))) (node (node (lf 121508719730843) (lf 1080956277062172688) (lf 121508719730843) (lf 121508719730843)) (node (lf 96718788228421268288176160) (lf 981884780768084022) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16108011688) (lf 936857580520210502) (lf 16108011688) (lf 16108011688)) (node (lf 3277139) (lf 1098979471933243428) (lf 3277139) (lf 3277139))) (node (node (lf 100617059360903) (lf 113261241024536) (lf 100617059360903) (lf 100617059360903)) (node (lf 1810641) (lf 882810539452432392) (lf 1810641) (lf 1810641)) (node (lf 68727597867109) (lf 972858892499451912) (lf 68727597867109) (lf 68727597867109)) (node (lf 117658683621392) (lf 118760543928368) (lf 117658683621392) (lf 117658683621392))))) (node (node (node (node (lf 1138821) (lf 107215269134360) (lf 972885283597484082) (lf 1138821)) (node (lf 101166412513416) (lf 113256140750872) (lf 101166412513416) (lf 101166412513416)) (node (lf 8191291231262545068174) (lf 765688908842614796) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577781975) (lf 972870987127537672) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476770955) (lf 13087637624) (lf 1098997070293794896) (lf 11476770955)) (node (lf 7852204069) (lf 6862972514117985091624) (lf 7852204069) (lf 7852204069)) (node (lf 134705007206597) (lf 122609505796132) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023647) (lf 7674692288364302270476) (lf 2023647) (lf 2023647))) (node (node (lf 5838675991) (lf 119857706958938) (lf 5838675991) (lf 5838675991)) (node (lf 103916399583387) (lf 963886880033259604) (lf 103916399583387) (lf 103916399583387)) (node (lf 794719) (lf 1099000916571226162) (lf 794719) (lf 794719)) (node (lf 3309867) (lf 9002893894868871446548) (lf 3309867) (lf 3309867))) (node (node (lf 778255) (lf 95665565057040) (lf 778255) (lf 778255)) (node (lf 14295801989) (lf 9298239982621621616704) (lf 14295801989) (lf 14295801989)) (node (lf 16980517037) (lf 945870277333106768) (lf 16980517037) (lf 16980517037)) (node (lf 3457393) (lf 828753594659766310) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630585349) (lf 878297595318222876) (lf 972885284000137272) (lf 4630585349)) (node (lf 12684992653) (lf 756690507358601244) (lf 12684992653) (lf 12684992653)) (node (lf 16174948559) (lf 1004423672578670604) (lf 16174948559) (lf 16174948559)) (node (lf 16980598971) (lf 7674674271766769500168) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301739535) (lf 1135002774548742190) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957927) (lf 8043744278822639026216) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 122610043371558) (lf 135804116164807) (lf 135804116164807)) (node (lf 8657838145) (lf 882786895388770324) (lf 8657838145) (lf 8657838145))) (node (node (lf 3959660571) (lf 85763786211344) (lf 3959660571) (lf 3959660571)) (node (lf 8389140541) (lf 131952939040880) (lf 8389140541) (lf 8389140541)) (node (lf 942187) (lf 909830485197799484) (lf 942187) (lf 942187)) (node (lf 3408193) (lf 118758396182564) (lf 3408193) (lf 3408193))) (node (node (lf 8191210140627507527822) (lf 113256140750864) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5436383241) (lf 8855419056655101018196) (lf 5436383241) (lf 5436383241)) (node (lf 16040714415) (lf 1098993765584724050) (lf 16040714415) (lf 16040714415)) (node (lf 3416479) (lf 9002857878166480322602) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764803079) (lf 1135014318951071772) (lf 9003002001051137835064) (lf 4764803079)) (node (lf 62125695688745) (lf 9297942725255005323292) (lf 62125695688745) (lf 62125695688745)) (node (lf 8929206034056162730178) (lf 882786897200971796) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980599005) (lf 972891877848776712) (lf 16980599005) (lf 16980599005))) (node (node (lf 82209907429036952849072136) (lf 954870335869190202) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 35737953558553) (lf 95669055324206) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357961242) (lf 105015708942384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244301) (lf 828743699055116308) (lf 3244301) (lf 3244301))) (node (node (lf 51129237020685) (lf 927827290380009488) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671898615964) (lf 95665565466670) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 6912794663) (lf 945863680263340100) (lf 6912794663) (lf 6912794663)) (node (lf 3195211) (lf 891810587452260388) (lf 3195211) (lf 3195211))) (node (node (lf 1368227) (lf 138546787581968) (lf 1368227) (lf 1368227)) (node (lf 8634058124478159274122) (lf 860264503768612872) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 7231754255613330292744) (lf 16577896691) (lf 16577896691)) (node (lf 11544059920) (lf 909830483788398640) (lf 11544059920) (lf 11544059920)))) (node (node (node (lf 2751602697) (lf 102266125443130) (lf 7748569367438147846212) (lf 2751602697)) (node (lf 1089973376418857106) (lf 9298140883638609985564) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12544308438262509879316) (lf 105014769303588) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1056863) (lf 972868788372684812) (lf 1056863) (lf 1056863))) (node (node (lf 1946361877) (lf 105564055797824) (lf 1946361877) (lf 1946361877)) (node (lf 105565532897448) (lf 102266125090874) (lf 105565532897448) (lf 105565532897448)) (node (lf 53332555767837) (lf 134153237332016) (lf 53332555767837) (lf 53332555767837)) (node (lf 3522845) (lf 6936804515414115024916) (lf 3522845) (lf 3522845))) (node (node (lf 121506572181645) (lf 100067101294608) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231151800) (lf 9298023806540972556346) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925227) (lf 118760544919622) (lf 1925227) (lf 1925227)) (node (lf 3490139) (lf 1098981670956531748) (lf 3490139) (lf 3490139))) (node (node (lf 8486322021408760414342) (lf 11543511064) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832672909) (lf 936853734980976648) (lf 14832672909) (lf 14832672909)) (node (lf 8121131093) (lf 74770012209160) (lf 8121131093) (lf 8121131093)) (node (lf 13087014928) (lf 118761215098928) (lf 13087014928) (lf 13087014928))))) (node (node (node (node (lf 1138823) (lf 119859854393368) (lf 8117477217419641045042) (lf 1138823)) (node (lf 102816082665643) (lf 116556286296088) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712209) (lf 828739303625916428) (lf 1712209) (lf 1712209)) (node (lf 13872528070710259515448) (lf 882780298319101960) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7453250302387237781643) (lf 878301994572759086) (lf 9003002015344788996178) (lf 7453250302387237781643)) (node (lf 7852236821) (lf 783718702192640040) (lf 7852236821) (lf 7852236821)) (node (lf 9003002018649834406084) (lf 120959097602084) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1827007) (lf 9002893890470824935436) (lf 1827007) (lf 1827007))) (node (node (lf 12282159239) (lf 1135026965952036954) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 116559776251988) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827035) (lf 891817741928415288) (lf 1827035) (lf 1827035)) (node (lf 3391797) (lf 9002920916466635718676) (lf 3391797) (lf 3391797))) (node (node (lf 1319055) (lf 1080963973643681808) (lf 1319055) (lf 1319055)) (node (lf 5302181895) (lf 9298113889528636407886) (lf 5302181895) (lf 5302181895)) (node (lf 1957999) (lf 990906280049344592) (lf 1957999) (lf 1957999)) (node (lf 3252619) (lf 1098969576328527910) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 878304192388087836) (lf 7748524324844804292664) (lf 2483200005)) (node (lf 26941189349391) (lf 864785696924631068) (lf 26941189349391) (lf 26941189349391)) (node (lf 102158438020456222141603906) (lf 122605478903828) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846250171) (lf 7231970428395444469768) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745222791) (lf 981891933365026870) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 1080956277599633448) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 105014769352746) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304157569216) (lf 945837291111481364) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 10537361555) (lf 100059182202896) (lf 10537361555) (lf 10537361555)) (node (lf 106115557187741) (lf 819750796135940142) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892547) (lf 122610043551804) (lf 1892547) (lf 1892547)) (node (lf 3522881) (lf 97859890708516) (lf 3522881) (lf 3522881))) (node (node (lf 4362346525) (lf 981901273039798288) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 981902372954128470) (lf 1663051) (lf 1663051)) (node (lf 1657386792661942320) (lf 134154915668084) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 3359103) (lf 972891880130478122) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11208302727) (lf 878304193193394216) (lf 7674737350748855124028) (lf 11208302727)) (node (lf 35737416572945) (lf 8043645193033766928412) (lf 35737416572945) (lf 35737416572945)) (node (lf 8929206034056095482002) (lf 936853735786283028) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141304224719069) (lf 1098997065461956616) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5570207763) (lf 107214866743354) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136281) (lf 927841590339813430) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191345281055680184474) (lf 107764957872176) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3457297) (lf 909808493555744788) (lf 3457297) (lf 3457297))) (node (node (lf 85837127537679366701088780) (lf 1134992876326060048) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516143) (lf 864791190456238134) (lf 516143) (lf 516143)) (node (lf 1892519) (lf 990899676537126980) (lf 1892519) (lf 1892519)) (node (lf 3342667) (lf 1098976173398310948) (lf 3342667) (lf 3342667))) (node (node (lf 1368103) (lf 819747494782369816) (lf 1368103) (lf 1368103)) (node (lf 14832722117) (lf 74773166325768) (lf 14832722117) (lf 14832722117)) (node (lf 16577880275) (lf 9002641686692668473352) (lf 16577880275) (lf 16577880275)) (node (lf 100066497314832) (lf 1098981670956531760) (lf 100066497314832) (lf 100066497314832)))) (node (node (node (lf 9195012228) (lf 105564659540032) (lf 8117513256112264724548) (lf 9195012228)) (node (lf 3825623061) (lf 9298239962830412316700) (lf 3825623061) (lf 3825623061)) (node (lf 119311307530389) (lf 122607492284452) (lf 119311307530389) (lf 119311307530389)) (node (lf 974943) (lf 828739301008605196) (lf 974943) (lf 974943))) (node (node (lf 5704491029) (lf 107215269593152) (lf 5704491029) (lf 5704491029)) (node (lf 105565532897448) (lf 963875884916981824) (lf 105565532897448) (lf 105565532897448)) (node (lf 12839366271999406669852) (lf 882810542271004722) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3490079) (lf 7674674278363839266836) (lf 3490079) (lf 3490079))) (node (node (lf 8117288054694580748428) (lf 116559775957008) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1597507) (lf 1135009369001033786) (lf 1597507) (lf 1597507)) (node (lf 1925323) (lf 1004423676470984774) (lf 1925323) (lf 1925323)) (node (lf 3318163) (lf 1098986069003108388) (lf 3318163) (lf 3318163))) (node (node (lf 31338833174565) (lf 819750793317302296) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 118756383383560) (lf 1695823) (lf 1695823)) (node (lf 16913441010) (lf 882780298319003656) (lf 16913441010) (lf 16913441010)) (node (lf 13087211536) (lf 1098993765584617520) (lf 13087211536) (lf 13087211536))))) (node (node (node (node (lf 1204363) (lf 10939727896) (lf 9002947954557074407474) (lf 1204363)) (node (lf 6862972516324592599178) (lf 119854821228568) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192783) (lf 891789698409218060) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056315) (lf 990866690986606600) (lf 2056315) (lf 2056315))) (node (node (lf 1206980094371930122) (lf 963877534318641198) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 31339772796967) (lf 8855274917277769089064) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834291348) (lf 134148203995172) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8658067569) (lf 8117504218126684389388) (lf 8658067569) (lf 8658067569))) (node (node (lf 31337759285257) (lf 138549404860512) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 117659287879766) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600452128) (lf 936849883938816056) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522871) (lf 8117513229723985657876) (lf 3522871) (lf 3522871))) (node (node (lf 1269903) (lf 1080966172666970128) (lf 1269903) (lf 1269903)) (node (lf 1035945575865442498) (lf 1080977167783559246) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194347) (lf 1098992666073096272) (lf 16175194347) (lf 16175194347)) (node (lf 3449251) (lf 9002857875967457067046) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 963877533110681628) (lf 972888582535069752) (lf 10000343173)) (node (lf 131403384971407) (lf 981879287236476956) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020456222074355730) (lf 105013292957716) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329235005) (lf 8117414143935113560072) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 26939175854093) (lf 1080971125167358006) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653869361651925142) (lf 837765199745728558) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564376788) (lf 936842187357421610) (lf 14564376788) (lf 14564376788)) (node (lf 3227907) (lf 6567788569145960087572) (lf 3227907) (lf 3227907))) (node (node (lf 14698111123) (lf 131948911722512) (lf 14698111123) (lf 14698111123)) (node (lf 106115557073053) (lf 7822284274044454305838) (lf 106115557073053) (lf 106115557073053)) (node (lf 1990851) (lf 1099000917242314812) (lf 1990851) (lf 1990851)) (node (lf 3260741) (lf 111055640854564) (lf 3260741) (lf 3260741))) (node (node (lf 6509830169) (lf 117654187327504) (lf 6509830169) (lf 6509830169)) (node (lf 12175328519691862294538) (lf 1080983764853325914) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1974511) (lf 1098999263142862940) (lf 1974511) (lf 1974511)) (node (lf 3506559) (lf 1098976173398310960) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11208417415) (lf 107213658783784) (lf 972891881338437692) (lf 11208417415)) (node (lf 11216124826914795094032) (lf 927827291588378652) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51132995624981) (lf 118760074805268) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549853) (lf 6936642381429482881036) (lf 16980549853) (lf 16980549853))) (node (node (lf 12013707411) (lf 107214866939962) (lf 12013707411) (lf 12013707411)) (node (lf 3825541145) (lf 100067101638710) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 114362027737136) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 1098959680723877908) (lf 3408153) (lf 3408153))) (node (node (lf 85837127663781805736230924) (lf 864783491727163408) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564847) (lf 927841585239539766) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 1099000917779185732) (lf 16577781927) (lf 16577781927)) (node (lf 3211601) (lf 936849882931986468) (lf 3211601) (lf 3211601))) (node (node (lf 96218610196615) (lf 95669054717976) (lf 96218610196615) (lf 96218610196615)) (node (lf 14832722061) (lf 74773166424072) (lf 14832722061) (lf 14832722061)) (node (lf 16309182643) (lf 6567707497755597504520) (lf 16309182643) (lf 16309182643)) (node (lf 105564055535632) (lf 118760409694256) (lf 105564055535632) (lf 105564055535632)))) (node (node (node (lf 11275411588) (lf 117660831809622) (lf 9003002007648207601732) (lf 11275411588)) (node (lf 7852236851) (lf 927836092513239080) (lf 7852236851) (lf 7852236851)) (node (lf 117112149942421) (lf 107764957872164) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105591) (lf 990868890009862156) (lf 2105591) (lf 2105591))) (node (node (lf 954848892909928580) (lf 113260637192270) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 67623924949035) (lf 105564659974208) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353243) (lf 1004417078058942514) (lf 16980353243) (lf 16980353243)) (node (lf 3227941) (lf 7231970434992514236436) (lf 3227941) (lf 3227941))) (node (node (lf 8117414157133615890572) (lf 131952938975248) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 680003) (lf 8855392024062220468288) (lf 680003) (lf 680003)) (node (lf 16846250155) (lf 1004417079669555274) (lf 16846250155) (lf 16846250155)) (node (lf 3473761) (lf 118760812396580) (lf 3473761) (lf 3473761))) (node (node (lf 31338833174537) (lf 864791188308672536) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465358) (lf 1098953083654234120) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023543) (lf 990866690986508296) (lf 2023543) (lf 2023543)) (node (lf 11544059928) (lf 6936804531906789441586) (lf 11544059928) (lf 11544059928)))))) (node (node (node (node (node (lf 155659) (lf 107214597963800) (lf 8117414167024857743410) (lf 155659)) (node (lf 12416524455) (lf 105559559241752) (lf 12416524455) (lf 12416524455)) (node (lf 113813078204559) (lf 105012755988492) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986667575) (lf 972868788104249352) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033517067) (lf 131952939393136) (lf 972891882277961802) (lf 5033517067)) (node (lf 4094107669) (lf 1080958479844114472) (lf 4094107669) (lf 4094107669)) (node (lf 134704738771141) (lf 111057050353700) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056431) (lf 972878683977482252) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 981902379597906006) (lf 1237015) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 1080977171810222158) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353181) (lf 990896933328093234) (lf 16980353181) (lf 16980353181)) (node (lf 3309863) (lf 9002857866071852417044) (lf 3309863) (lf 3309863))) (node (node (lf 221199) (lf 954858784151683088) (lf 221199) (lf 221199)) (node (lf 1613893) (lf 1080969471202164800) (lf 1613893) (lf 1613893)) (node (lf 2072811) (lf 1004423676739420234) (lf 2072811) (lf 2072811)) (node (lf 3285391) (lf 120960775323684) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 94568940011548) (lf 8117414170323392626744) (lf 7158066364012550996100)) (node (lf 103915460059277) (lf 774711505353768988) (lf 103915460059277) (lf 103915460059277)) (node (lf 7583965201) (lf 118756651819020) (lf 7583965201) (lf 7583965201)) (node (lf 16980599027) (lf 972875385174114312) (lf 16980599027) (lf 16980599027))) (node (node (lf 11611119757) (lf 1080971124630487086) (lf 11611119757) (lf 11611119757)) (node (lf 93696104730989123407855654) (lf 927833888658145320) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 882796792805621798) (lf 119311441748167) (lf 119311441748167)) (node (lf 8658034753) (lf 801722100888141844) (lf 8658034753) (lf 8658034753))) (node (node (lf 10330428900450345598984) (lf 1135039060579942512) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8389107771) (lf 131952938975328) (lf 8389107771) (lf 8389107771)) (node (lf 876645) (lf 882810542942093372) (lf 876645) (lf 876645)) (node (lf 3522875) (lf 828753594659684388) (lf 3522875) (lf 3522875))) (node (node (lf 1826967) (lf 105561169854480) (lf 1826967) (lf 1826967)) (node (lf 5436399685) (lf 963886874932985940) (lf 5436399685) (lf 5436399685)) (node (lf 16040943791) (lf 990907373118521426) (lf 16040943791) (lf 16040943791)) (node (lf 3219847) (lf 936842186350526506) (lf 3219847) (lf 3219847)))) (node (node (node (lf 882786900221427845) (lf 89620667629596) (lf 972892980581646392) (lf 882786900221427845)) (node (lf 1071961176664227982) (lf 7084333436405832597532) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410819158163) (lf 846758100181942292) (lf 120410819158163) (lf 120410819158163)) (node (lf 14020102025498824769596) (lf 9002902895471056437256) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 44533509398537) (lf 864793393975787578) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825655849) (lf 981880387821846574) (lf 3825655849) (lf 3825655849)) (node (lf 1794139) (lf 1004423674591936554) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 6936741465019331723284) (lf 3211529) (lf 3211529))) (node (node (lf 51129237069837) (lf 783712100156669968) (lf 51129237069837) (lf 51129237069837)) (node (lf 1135012671898730668) (lf 927837187193028654) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7852564517) (lf 936856487451033668) (lf 7852564517) (lf 7852564517)) (node (lf 3424585) (lf 828760191729549348) (lf 3424585) (lf 3424585))) (node (node (lf 303139) (lf 138546787385360) (lf 303139) (lf 303139)) (node (lf 15772377291) (lf 1135039055815114848) (lf 15772377291) (lf 15772377291)) (node (lf 1990771) (lf 6567671468958578475016) (lf 1990771) (lf 1990771)) (node (lf 107212852920336) (lf 990893079265738800) (lf 107212852920336) (lf 107212852920336)))) (node (node (node (lf 13745036271623) (lf 107214062059566) (lf 9003002003250161090620) (lf 13745036271623)) (node (lf 837769598262853778) (lf 963856088607408156) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995510293) (lf 1098959680724262932) (lf 51132995510293) (lf 51132995510293)) (node (lf 1056891) (lf 828739301008506892) (lf 1056891) (lf 1056891))) (node (node (lf 1220629) (lf 963875884313002048) (lf 1220629) (lf 1220629)) (node (lf 66524816023577) (lf 954865387127341114) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398294557) (lf 120959097602096) (lf 51133398294557) (lf 51133398294557)) (node (lf 3391773) (lf 7674647256766074994708) (lf 3391773) (lf 3391773))) (node (node (lf 88521223348365) (lf 92367030124560) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268019740704) (lf 100063611977782) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16108011688) (lf 1004417079401119814) (lf 16108011688) (lf 16108011688)) (node (lf 3424597) (lf 936852081955274788) (lf 3424597) (lf 3424597))) (node (node (lf 6715398561535624495238) (lf 116559775957016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14832771213) (lf 882780300131205128) (lf 14832771213) (lf 14832771213)) (node (lf 68727597867093) (lf 8117233999950018412552) (lf 68727597867093) (lf 68727597867093)) (node (lf 117660831105040) (lf 1098987168514752560) (lf 117660831105040) (lf 117660831105040))))) (node (node (node (node (lf 1204357) (lf 113262784528408) (lf 9002893911361545863218) (lf 1204357)) (node (lf 1400875) (lf 113257751363608) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297806) (lf 105012756086796) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577781943) (lf 801715503818473480) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476787339) (lf 138550009159804) (lf 9003002014245277368400) (lf 11476787339)) (node (lf 7852204053) (lf 7084333443002902364200) (lf 7852204053) (lf 7852204053)) (node (lf 121510330671253) (lf 115461539381284) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023615) (lf 972880883000770572) (lf 2023615) (lf 2023615))) (node (node (lf 5838921751) (lf 119859854442586) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393259) (lf 981901278542774356) (lf 138001394393259) (lf 138001394393259)) (node (lf 778331) (lf 860290895269298232) (lf 778331) (lf 778331)) (node (lf 3326251) (lf 972886381095862292) (lf 3326251) (lf 3326251))) (node (node (lf 86441664369572614215221262) (lf 1135002771930857488) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 116561454579844) (lf 1135012667536113728) (lf 116561454579844) (lf 116561454579844)) (node (lf 1974445) (lf 1004418179583852624) (lf 1974445) (lf 1974445)) (node (lf 3482023) (lf 846767993437683750) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 819744752848519196) (lf 8117450199120411656248) (lf 1409392645)) (node (lf 103365704237196) (lf 783720903631814684) (lf 103365704237196) (lf 103365704237196)) (node (lf 16107839694) (lf 1098955282677751820) (lf 16107839694) (lf 16107839694)) (node (lf 16846315739) (lf 972878683709046792) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301985295) (lf 878304194132918326) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957911) (lf 8855419032465845207080) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 1004423674323501094) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249050865) (lf 891794094777729044) (lf 17249050865) (lf 17249050865))) (node (node (lf 6107144219) (lf 92361661284368) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311901) (lf 1135039059036438640) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 936853738470637628) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440961) (lf 990883183660941348) (lf 3440961) (lf 3440961))) (node (node (lf 1318945) (lf 1080977167783411728) (lf 1318945) (lf 1318945)) (node (lf 180325276237892) (lf 9298140914424935563348) (lf 180325276237892) (lf 180325276237892)) (node (lf 8855513644349823500462) (lf 1099000918718709842) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3441021) (lf 972885283060613162) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4765048839) (lf 94569275613224) (lf 7305793462074738245692) (lf 4765048839)) (node (lf 35737416622097) (lf 7084387479601361141788) (lf 35737416622097) (lf 35737416622097)) (node (lf 8043744303020015894674) (lf 1004410478975811604) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980598973) (lf 8117504215927661133832) (lf 16980598973) (lf 16980598973))) (node (node (lf 1204243) (lf 963877535123947578) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 1135002775152721966) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825607806998102042) (lf 101161445556272) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293453) (lf 846758097833033748) (lf 3293453) (lf 3293453))) (node (node (lf 51131384569877) (lf 85768349646864) (lf 51131384569877) (lf 51131384569877)) (node (lf 532543) (lf 1135002771931267118) (lf 532543) (lf 532543)) (node (lf 1958119) (lf 1004418178778546244) (lf 1958119) (lf 1958119)) (node (lf 3244363) (lf 936846584397053988) (lf 3244363) (lf 3244363))) (node (node (lf 1400995) (lf 94568469200920) (lf 1400995) (lf 1400995)) (node (lf 14027415749) (lf 630578720997998600) (lf 14027415749) (lf 14027415749)) (node (lf 16846332147) (lf 7674476113383164837896) (lf 16846332147) (lf 16846332147)) (node (lf 13087637520) (lf 936852081955274800) (lf 13087637520) (lf 13087637520)))) (node (node (node (lf 2751668233) (lf 107214867365946) (lf 972891881875308612) (lf 2751668233)) (node (lf 8929061901273685835922) (lf 1080949679992864796) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510599237843) (lf 12818186276) (lf 121510599237843) (lf 121510599237843)) (node (lf 1007735) (lf 765688905688498188) (lf 1007735) (lf 1007735))) (node (node (lf 46731190542357) (lf 107215269396544) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565532897448) (lf 1135009372222488634) (lf 105565532897448) (lf 105565532897448)) (node (lf 68725987057693) (lf 860288695843356722) (lf 68725987057693) (lf 68725987057693)) (node (lf 3359007) (lf 7231952420594004721684) (lf 3359007) (lf 3359007))) (node (node (lf 121508719730837) (lf 102266124582928) (lf 121508719730837) (lf 121508719730837)) (node (lf 9445602264933595545760) (lf 954865382027067450) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181262891) (lf 118760544133190) (lf 7181262891) (lf 7181262891)) (node (lf 3178845) (lf 891820483057057828) (lf 3178845) (lf 3178845))) (node (node (lf 8486322024707295297670) (lf 131952938975256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613965) (lf 936823495659749384) (lf 1613965) (lf 1613965)) (node (lf 8389566549) (lf 801715503818375176) (lf 8389566549) (lf 8389566549)) (node (lf 131952334995472) (lf 990906273405468720) (lf 131952334995472) (lf 131952334995472))))) (node (node (node (node (lf 1204359) (lf 10939531288) (lf 9002920932959310135346) (lf 1204359)) (node (lf 96218878664843) (lf 1135023662652096536) (lf 96218878664843) (lf 96218878664843)) (node (lf 6510223439) (lf 860290892316508172) (lf 6510223439) (lf 6510223439)) (node (lf 1693419988264583224) (lf 891787497708060680) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1155085) (lf 837765199141748782) (lf 1098999269853921372) (lf 1155085)) (node (lf 7852040213) (lf 9297942731852075089960) (lf 7852040213) (lf 7852040213)) (node (lf 8117540287063797563540) (lf 120952655151140) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445859000902036996286) (lf 7674737324360576057356) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429642887) (lf 131952334995552) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 1135023665873649748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827031) (lf 1004411580903374904) (lf 1827031) (lf 1827031)) (node (lf 3424565) (lf 972891878654083092) (lf 3424565) (lf 3424565))) (node (node (lf 1564833) (lf 100063611633680) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768159698950) (lf 963883576398102606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211023) (lf 990906273606893648) (lf 7584211023) (lf 7584211023)) (node (lf 3375481) (lf 6936777503711955402790) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630683653) (lf 864780749122306076) (lf 972886383511781432) (lf 4630683653)) (node (lf 61026184060971) (lf 927836091707932700) (lf 61026184060971) (lf 61026184060971)) (node (lf 102157552558725185994768402) (lf 860278798225293332) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846119099) (lf 7305757404690416893960) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892706439) (lf 100066497658934) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418983) (lf 9298239969427482083368) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 860290894329774122) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162371) (lf 118757188206612) (lf 3162371) (lf 3162371))) (node (node (lf 10537361547) (lf 102258473893904) (lf 10537361547) (lf 10537361547)) (node (lf 139101174472891) (lf 8855256906177794457646) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892515) (lf 990896933999181884) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 101158828245028) (lf 3547567) (lf 3547567))) (node (node (lf 6509830173) (lf 116554675683344) (lf 6509830173) (lf 6509830173)) (node (lf 12175328519692063694914) (lf 1080981565830070358) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13577380161132323012656) (lf 134154915053663) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3383707) (lf 828760191729549360) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355786375) (lf 878307491728326696) (lf 972886383780216892) (lf 13355786375)) (node (lf 62126769446953) (lf 8855301932278463594524) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 936830092729516052) (lf 1744981) (lf 1744981)) (node (lf 141304224719037) (lf 666609713080860684) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5570453523) (lf 1080966176089964602) (lf 5570453523) (lf 5570453523)) (node (lf 4362543145) (lf 954863188104085558) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956933029675162) (lf 107758515421232) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490065) (lf 936830091722620948) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736280084) (lf 94569274605584) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581247) (lf 8855301946572114755638) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 1004423676336767044) (lf 16040911047) (lf 16040911047)) (node (lf 3359055) (lf 846777889042399268) (lf 3359055) (lf 3359055))) (node (node (lf 88859811084653856798556166) (lf 864783491727163416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663173) (lf 747672311309844488) (lf 1663173) (lf 1663173)) (node (lf 16577880243) (lf 666607514057605128) (lf 16577880243) (lf 16577880243)) (node (lf 107214597963792) (lf 891820483057057840) (lf 107214597963792) (lf 107214597963792)))) (node (node (node (lf 92368171745412) (lf 107215270019136) (lf 9002956971651933814852) (lf 92368171745412)) (node (lf 7852204083) (lf 783720904437121064) (lf 7852204083) (lf 7852204083)) (node (lf 134705007206611) (lf 105015708942372) (lf 134705007206611) (lf 134705007206611)) (node (lf 909407) (lf 846753699786522636) (lf 909407) (lf 909407))) (node (node (lf 117108525670547) (lf 1135012670153392192) (lf 117108525670547) (lf 117108525670547)) (node (lf 12886417576) (lf 981890283426496576) (lf 12886417576) (lf 12886417576)) (node (lf 14832853205) (lf 1004410480989077554) (lf 14832853205) (lf 14832853205)) (node (lf 3522847) (lf 972878684514353172) (lf 3522847) (lf 3522847))) (node (node (lf 8117414157133615939732) (lf 117659287601168) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 565315) (lf 927847082797678656) (lf 565315) (lf 565315)) (node (lf 1925291) (lf 1098987173548294214) (lf 1925291) (lf 1925291)) (node (lf 3375457) (lf 936857579513495588) (lf 3375457) (lf 3375457))) (node (node (lf 22542605918217) (lf 864786790262095896) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523139655) (lf 122610043125768) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443654356) (lf 891787497707962376) (lf 16443654356) (lf 16443654356)) (node (lf 138549404860432) (lf 120960775323696) (lf 138549404860432) (lf 138549404860432))))) (node (node (node (node (lf 1335435) (lf 13087211544) (lf 9002956961756329164850) (lf 1335435)) (node (lf 8633913991695816810658) (lf 1135026961187029016) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 53331750412305) (lf 909804096918732812) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389615723) (lf 1098953083654111240) (lf 8389615723) (lf 8389615723))) (node (node (lf 1206980094170578948) (lf 981880387217866798) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 30239992635415) (lf 837761897721184296) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 134155384815652) (lf 1761367) (lf 1761367)) (node (lf 8658067553) (lf 1098997065730392076) (lf 8658067553) (lf 8658067553))) (node (node (lf 84626873552489231146975240) (lf 138551552344160) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4362575931) (lf 119858310938714) (lf 4362575931) (lf 4362575931)) (node (lf 12987084341976450695200) (lf 1004418177973239864) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3359035) (lf 9002956945263654748180) (lf 3359035) (lf 3359035))) (node (node (lf 1564827) (lf 102262634922000) (lf 1564827) (lf 1564827)) (node (lf 963883583311200390) (lf 113257751511118) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194343) (lf 1099000918584492112) (lf 16175194343) (lf 16175194343)) (node (lf 3473785) (lf 972885282792177702) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221568645) (lf 981891931620196380) (lf 9002920936257845018680) (lf 13221568645)) (node (lf 131403384938639) (lf 94568469757980) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953392339) (lf 860285395295158292) (lf 120410953392339) (lf 120410953392339)) (node (lf 14020102025499227619420) (lf 9002857859474782650376) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 26939175854089) (lf 100066497855542) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653869361651826838) (lf 864786797510000686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564376788) (lf 118760074985514) (lf 14564376788) (lf 14564376788)) (node (lf 3260675) (lf 6936723450620822208532) (lf 3260675) (lf 3260675))) (node (node (lf 14698111115) (lf 8053260304) (lf 14698111115) (lf 14698111115)) (node (lf 139101174472877) (lf 864786792409727022) (lf 139101174472877) (lf 139101174472877)) (node (lf 1990819) (lf 891820491177246788) (lf 1990819) (lf 1990819)) (node (lf 3293509) (lf 114354578391076) (lf 3293509) (lf 3293509))) (node (node (lf 4362346513) (lf 119853210615824) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233317385788735498) (lf 119854821277786) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194321) (lf 1099000919389798492) (lf 16175194321) (lf 16175194321)) (node (lf 3539327) (lf 846777889042399280) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13355901063) (lf 1080971124227833896) (lf 8117504244514963456060) (lf 13355901063)) (node (lf 1466419) (lf 9298086840443081441308) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 122610043224084) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549821) (lf 7674512144379207122956) (lf 16980549821) (lf 16980549821))) (node (node (lf 14161191059) (lf 1135009371618508858) (lf 14161191059) (lf 14161191059)) (node (lf 8120639529) (lf 1080963977670688822) (lf 8120639529) (lf 8120639529)) (node (lf 53332555817045) (lf 114355585286192) (lf 53332555817045) (lf 53332555817045)) (node (lf 3424537) (lf 6789203541226405904404) (lf 3424537) (lf 3424537))) (node (node (lf 86322065875085) (lf 927833887449874448) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 954863183003811894) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 909835982755938374) (lf 15503777959) (lf 15503777959)) (node (lf 3162451) (lf 945857082320945188) (lf 3162451) (lf 3162451))) (node (node (lf 127005338443943) (lf 100067101294616) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663117) (lf 1004400582565707784) (lf 1663117) (lf 1663117)) (node (lf 9224480056519836713138) (lf 6789068426640514777096) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 107215269134352) (lf 990899676335603760) (lf 107215269134352) (lf 107215269134352)))) (node (node (node (lf 1138699) (lf 119859855065178) (lf 972891882009526342) (lf 1138699)) (node (lf 3422855189) (lf 954857690277511208) (lf 3422855189) (lf 3422855189)) (node (lf 134704470319253) (lf 107758515421220) (lf 134704470319253) (lf 134704470319253)) (node (lf 2105583) (lf 6789203536828359393292) (lf 2105583) (lf 2105583))) (node (node (lf 116558702747794) (lf 113262784675918) (lf 116558702747794) (lf 116558702747794)) (node (lf 94902964506261946789871642) (lf 1135012670757371968) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14832853149) (lf 945860937054306354) (lf 14832853149) (lf 14832853149)) (node (lf 3309861) (lf 7453331363877431509012) (lf 3309861) (lf 3309861))) (node (node (lf 270363) (lf 11543707664) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 9298113881832055013440) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 945866978798223434) (lf 15772246187) (lf 15772246187)) (node (lf 3490145) (lf 118761215098916) (lf 3490145) (lf 3490145))) (node (node (lf 31339370061861) (lf 100062001020952) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644900102929432590) (lf 1098983321566609416) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147507) (lf 1098953083654012936) (lf 8121147507) (lf 8121147507)) (node (lf 13087637528) (lf 7674674294856513683506) (lf 13087637528) (lf 13087637528)))))))
set_option maxRecDepth 524288 in
private def p25444 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e163dc86788def1ef433c46f58f7619e2379c7b50cf114be3c2852e831f1bd40c746ef8dee063a371c6f3031d1b0e377818e82671b8c09940098d86002235fc6bf00111af635e80088d6f1adc00446e7836e143429087790f5a1b9c09681570f56188c32187770f6e1c7c1418302860f0d4418342ff86a20bfa181c35106050c161a88304899f143c26744cd8a1e1332252c51109490ffe28983fe87730dec1dc43bd86f60ef21dbc37b076d10ee1be843aa283143428f451b8a1a146a28ec50d0a3944ee0e1913aa25f0d64897438f86fe0e3a07fc51501fd447e1ac911e88a70e1422950f7838243da873c6ad21cd44262b79108a1e3177487850d986ee4362872c35121c943ae28a90eaa1930d7486450b98a0242e2121c35d0485104e28c8412843b073c10e4221839e088210fc1cf043d134e28a84d2879b0e0c1e64b5983a22d62206c5190819102e28c840a8823146420842bb86b60aea15fc35b057d0b061ad82c086370d6418d431586b20c52189c359062507b60e681ec83d307340f441ef839a07ba111c1cf0445099e0e8826684d707441354455870a1152227c385089d079e0e681e687470e041d144b98a2e12e225bc517096d12d628b84b485730d6c15c42bd86b60af2859c359216509be0e8826e84d30744134426d83a209b2112c1cf04490e961c083a487430e041d0439d87020e721cfc381073d12c628b84b08967145c259436d86ae0db21b7c35706dd0dae1ab836aa16b168485a44db8a2a136a26bc51509ad135628a84d489b3145426c512987024502226c3850899444e0e791128a83150489450fb838a43ea86ac51721a905f60e8817ca1bb0d6c86e42b3839a0aca8a6c12322971dec36fc79d0dbd452606f8102a28f06ac34b46f18de2063a8a2c5330be91c6e3ce871aa28707141b8423f8d2e08fc0d6514180c2157c1d2513f816a02c4013513d8a6a006c0f5513b8a1a1ab428f51399db63f4c0a58e7ca0eb04b40ab446388c641d289bc6a509da379c89ac1b722671e0c0ab86ed8e6e1bb2898c1310c4a10cc266512f8c5a0c52291c50d0a450e3e01f838ea25b15542b4512b8b3e16742a14e3d8ef61e6e3ce879a9bcf14340db84ed0a3d370671e8de7029e05446e04de79bce052c6e950958aaa159271ecde11b96053471e507d9e4641f4230909490c3218440f80690fe9438e35790e32246150a894c535003607b218bc359062d1c3e394870e88a7037c22951278026006c03951258a2e12fa226c5150a2e1132891c55d0ab21a5a890c253168511461c280df08a1447e3168316a1c71abc871511d870a114288dc3810aa60e8288cc1cd0aaa07a218cc3590631445e1ac862d0631445609c8178a22715fc0498222a2231a6c2f48642848f0d74123510d86ae07141b54213a21a084a887c2430b4f16ac2d385428427072c0408212a21b1c243644dc99b9238440618e749b9303140638dc8a2170d642e785d3062944260e5808704251cfe3ba873ea20f197c2fa51058cc2120c2fd51038a6214cc31c50b78abe42da880c4290d52166487fc77d21fb1e3c3c685b8a1f70d043588370a1f31a841b150f78a1a1aa42148520a1eb021c10850f3849a095c4c250f181c61152154c3530551439e1a790e684cb009c0888265057943be286852102aa43b63bc86298f5a1b9a313c6290c4e150a7c8cf3f1f2207dc70c41eb839a07aa85bc1cd216d0dce1ab8372881f146405c840ea1d718bc22284d6a1d31ccc3bfc7810efd439e0e18366a1cb189409883028c6b0d6431a90e38b3a1a5a870c51506b218dc34b417d8bba038c135417b82f606440be46c78f4e1b1a86fc62d0d2d4376308811905791d2e3a587a50e71436e00a800d00e943662a2803708d60e2a86bc5c10b7a1a5a86ac611023212d2869c74b0f4a1b22868c127219f1864866c6e10f021e82865c1950326091c34582bea193168c123410586a6042c30282ab0c321c643db879681ff18ac26b407d820a003c07f407b80fa002c03d42b38aaa081c159805d03d9431e07d90c581b603640d6440f8b5a103a122c35d048942b628c85ad08251d960e890ac8ea7146420747438f4a1d2a35cc6b90e851c263d287088e8b02a400e80fa8d831b043b246bb8d761d12386c74f0f2a1d8a385c6c50e1909061ae82408d8b1b143a947058e0a1e9c38550c389124302381c7a50e0543061bf838ea17f037c23a8102a17b1df436ac78f0da942ee0898117004d044608a8111004d0dc61ab8370a17318ac09d84d6a16f01840f650b58a2a10b41e0840ea1670cd40e28370a1631c7c3db87a886cb0d3c1b24b5981ba09aa54cca9905b60b1416b8a9a95332a645ac82c715452a6616582df153127f685790b105c20b2c4fe50b1a15e2d641648a0aa15f0b6c16282d91405411e8168459208d38c674480c11c6142b606e85d304d542ae0c9819b02f142960ca819d02f1428615682f083a7071c0e94ffda1423ff48528f6d04e64022850d0a121530a2413882851ea9427e84f8289050a3d12853c6830cf604e418b50a584ee0a347a447d38fa623c43ef825311351f4e3e988a7049e1fc2851cf3905023ee27fecffd2143428413e82931e8d42867b282792001427e79b82931f913ff67ab8ffd050240a284ec2d905b6207a3e9c25104b61f4a84dc25104b6263284cc1c306c5) (q (ReplayFast.packedGroup 6 0x2b49028522a493050431b84d6a3ef1a7c8fb5247837a01ac21291a8a48b04b43118302a487183c16052418d3e1384290523f867a0dc291ec1c1084a148a3c2c4ef02b11c8e38d87228e431c843c247b3944a1ecc50250f9a1f2191a3d9c3290f6519ce3bd877d0f361e3430c86730b651c7691c871d0f0548ee27484e7176545760db812f09c645748a0522b85aa48aa91cc2d502160aae30282aaa46f48d459284e3148948d627084ef147948ce08c84b8a46318848b8522f837a049a916c6030c2948ae085922680f300fc03c5229887e12c23ddc00d0f75489e3529185837a461284cc505230605e40bb80a3213146c60dd832d0d420b641b14bc582720c625d1c06b2361287651284e1143904d62829183026a009a4d8c9b1178a272420f8ba2936326c42148421173d26c64e2841d136148962d680b90821479e08791e6a44705a486252218e421cb290fc08d243b15dc110515f8386457a90dc139223d48662e985f68f7f1aa40e087bea42f07048b950ef887e12d2374c50d021a43bc29140bf825a0d440d980bf02a602f4060811f8dc61b7c08f40bf8dd21b9436f86c3017e047a8f5c5ad23d548560358126a42715f4111521182ae061408f520f81da06c40ab520d8c421912905c2530b6d474e8e98156a4130a0470f5207807a01d2902c3fd0eb31d643be5115814e0ce488a4135826a03dc0ba520384c24392900c4eb037a47da748cfd51d22030471f51f3821e47ca8ffc0dd04cd47f608c84b6a3f7094c56651f984b22a228fbd14123eb43e432151f38a220d4430382610cf30aa438e8678a2e31a7c8b841e5848e07740f282f2a3e344fc12343c9879210fc34284d6a3df0e141c184d4a3db09847dc51eb8172091a8f4c127031203328f3c60705510f2621f84d5096a0f2485d51bd821610948de51e5881e444c8a851e3879204fc26c51e1807a01d48efc01701f547761e0867b0cfe476e26c91d9833a1d4a5b9c6230c422dca8ebc2eb06e619f433f91c6a3ab1bb40ac51d38dd61c923d9c12d0c461ecc0ac51d18dbe1b8a8e7c04101511b9e27786e6a1eb01a487a51cd842e09128e5c3510e3e1b0c181810704be0af28e4c19d09b147160ed824304821a2c8e251c783b6091c8e2c1a3057d470e2af80610745464e1999192a38308548a8c0b922a146fe3688740a37b0b248c351b5807a46d28d2c359234946ee01e90cb004d46e687c9140a36f156c1d151698c5645a28a5c1b701de452c6f351b5892643028cac0dd02011efe2cb80ad0f7d464e8ca821506e206440ca9192a32304b48c851b3826a04dc0135191865246428d8c10b024d46be09d8178a35b1e242db47bd80da1ef28d5c13501ee05da8d4c5232297452c09451a78c121a5a8d2c631062e175e2eb8696a34707148d0c6b306e1467e3549180a33b00cc04f519b80ae01d28ccc0ab0b321efa8cbc4ef0d3e14828cac2150cf619fc18c819d22e944061299100a32745d43438318a323188c182518f8aee087a8c6c7490ef9462e0ed82bf0346432285ad0b5078202dc05984d5088e009a8c4c06b0199461e0e0806b230b148c8a58126a307029407c8174a21f1aa488790f6a303457c8bfc7330efe148a8bec0af07fd45ee2148522a2f318dc26d51778486076c4fe5161849e02ac065c36522c2032a8bac21504891bc631486f08f671914376c6ed0f6545ce06686d50efa148a8b8d10f0a4145be2aa81eaa2db154c205516b82761362394c7290f6145a61e084d8a2cf0f042075165828218dc26c466b81de055a2ddc68b096d16d62dd866b0b69458e3558364a2c31b5c399515f8d5a0d928aed0ed02b1456e87485208b7345542dc47938e6a1e4a8aad1550a4545663708732a2af0e4c1d851558efe1e4236cc6d90199454e2d18244a2a316b4122514f8aa615a23dec7bd019944c631084cca21f191487cc7870ef143d685e80cc8a5f1c3c29750f3890a01f2877c6c30eed438e0e28372a197014402981aca13303dc0134f3b831e1bda3dfc0cb0f7b16dc36cc6d90f251eee00a80728f733cec2a28f448f6f1a7c3dac4ef22811eb62d182428e4f1c9c3c147ab81c6177413647a78016005c08147a5839a438a11fc35d047d09961ad82648f3b0d748874795836e43ba28fc6a50a3d041616a81048f1f143c898478184b243ca1a7c34f21f11dd62b790f48edb065c8654367869e0d9a108c1cb04210efe1bd83be8a43143429042ab86a60aaa0ecc1c903b1075e0e481d687770dec1dd42a786a60a9a152c35305490c061a883008e6f0d3c84c4363869e0d8a1c5c377071510e61be8438872f0de41cb443586fa10d221ec37d087910de1be843687fb144c1fe46ef8e6e1bba39ac7370e691c9e39b87268e3b1cdc38e46d98e6e1b620c7c781031d1bae3c086ea8eb71e043ad47298f021db236bc7810dad1b863c086e08e031ca438046d18e521b42004c77500111b3e3ba86ce8f1b1e3c3c647598f1e1d623a4c78f0e911d9e3ce87668e2f1e7438b47698f3a1da23a3c79d0e8d1e1e3d687aa8e431eb439047158f5a1c52379c7b70de51b0e3db86c28ed71edc3b547578f6e1d5a38fc7b70e3d1c663db87188ee71e1c3b941338f2a04ca3b8c7950ee11d3e3ca874e8e271e5438946cd8f2a1b323aec7a70eb91c463d387108d6f1e9435b475f8f4a1d7a33cc7bf0cf1) (ReplayFast.packedGroup 6 0xa4467952e984fe09ec63d452d899214b41de52e78676199268bc0dd0205329628b85191a2e44a465252e5811a08825cdcb9109d62e6a971c48b22494b8602a8078a5bf05bc03e515985b2048c8ac836297872f0c53a52dd82a2027a5e1cbc309c62f1a96dc0dd01f546fe1c591bf013d14260b785150922142296cc5770445113e28b851508e2113a96bc6db024d485e20f80ad242d4b5628b8519195a44a46b852d38a2e130a968ccaf225235d2967c5770b2516e635485b8a59b174c965c0dd04d91bd63cd86f48d7f1b0435f52c99c7a1862963c4852249113e227800f2181113623d844ca55b145c28c92aca58b10745d64a658a2a29945d784e317654b0e28a8519012615fc1e645098cc21422960c5d304d91cc612d8730a57f145c28a90f09adb00e46b652bd85820bc295dc0450912040295cc58b085d4ade15f826897030dcc5c052b5a1fe1482398c6ab0b2e06fc210873106cd4ace354842921fe43da366c6cd0d7943f6312872124051cc687e8730a563145c28a92ae889b174422652af81be113a878c38521e14ab602b839e8c8f1a7c32352978e5e1e6c30c529594ca29862708a60a4df38f48a0526b8a1a13ac2f3851f24bb38f430a50df88f60e3a85cc6af21bd377602781d68cf3181433c4dcd9b9a0a041418dd69b9b377414b8dee8a5b14b421d4d258c56134a685c0830135341e09d84da992b0ab41354c598c2248ca625c03100563732621c1f303a530fe01c854907153046353836318071e8c30a42ef86b20d5c92e4171980e1a540b88cf504fe312a0b8cc59180e1a540b88c1104fe300a0b8c2ef188630fc233846b1a0e05c46854c4384fe49ac1398c4285df152401c8c95187e0e2c3a0870105dd323e06b8c8e85df152401c835b06ae074c13981f105de310a64ac27f0a9200e41ad835707161d0438081d3051607c41778cee82e30d641ab81710cc20d22647c5cb08753166603869518b233c413f8c4498b3301c34a8c58990b1a54636c27919e9316613c8291187d1e8e39a87a2980f1a54603926b18ed30c6618846b1935301e6398c0718b230c45f0829d06b20d6c1ae835704e231e40b58345044e31b4637823316660b6c59c4c818aa64a1262cc27518e51a5662c8c0701c60d641ad835723fe09a42e98c810d2a08b41a34695991e31f4618846106b21a541ab822d068a05c485c8c9509360f7c64284c9161d320664d8c31052a31e2632c70303ad316612f8c590a92151c94a4c59990249f462c80e318ca118423592891b553196632829706b20d6c1458d2498cb0d6c1ab82ef007207c46b64c5981c631649448c6508be30f401c8be103e635b66b681d29a4b49bc692528986b20d6c937527d86b20d6c8ff50c3859e0b9c4fa4d6da4fa1bfa640c25f06b20d6c8ff9295179b0a5c62543bd810613241de402d979a00b40148c18979b2f940198bcc986f1b243a183ba93ef094c12d89f697c330dc1ad835d2232081c5f08c8118ee4ab46184c8197c230dc1ad835d2232081c94b8c81188609fc6774c8185164ac25ffc48721812f861ad8c3706ba4464103820917fe32046b6828d17c135b65ff8c810a8e0d6c61b835d223207c401581d3190200ac6b68bff0a8e30dc1ad835d0aaa07bc00b800b0dfe1cfc86192b30715430e37f86cf005630dc9448d3f19aa0eac6a383e9183203046a1809a9adb32041ad8c3706ba44641038bff0aaa07bc00590c3051a3482640cc3706b60d742aa81ef00164464104928919024abc63e90c319212ffe1ad8c3706ba15540f7800b17fe430c6da80170016124c0804bff97fe30dc1ad835d2232081c63e8d111ab21d941398cf497ff2ffc61b4d6387520eb46b14bff86b60d742aa81ef002e002c88c82091ada2ffc080848b17e535de24584c49adb4a246b683a91aed4ace22b81009adb0d6c1ae855503de005c0059289075235b42458100a56309cc94b8c3ea55f0ea45e952ad84ea4a5c6394d438102020c65c92911a854aae117857704494aa62e18562a21315bc29791088dc71c6c37152a786ba0d5c952ca77049e29ea951c10d245a4a868668122967b096c1298b3ca53f19742f9529d8ba2037c23f911ca537002c00b8100a5330a0467a529786b20d6c1ae826904ce14cc00b81eea52b0d641ad8d5924de33d2949c08101354a461ac835d251f15fc0498224a51b15bc1dd40af8a2602bc0c7528b926a0b3c49c528986b60d74943c55f00c207ba93dc08324f54a16253928380ae0e8a940c0870ade0ef293fc083013d12f625384bca4fb1cfc1c5527b8dfe1b3c04f527996660b544fb527787de05d293ac5d10be5038e1ac835b01c617741375273808a430a635c35906ba463a61bcc3718d549c60b58344a4df174c134526d8102027a651c01d0201328636686fc986f30dc6508273194649ae1ad835705e149a62e885f68cc7198c1a45267894e1142932c5530745498e06f81009963121c1c74c3786b20d6c13491ff0ba630dc14b8cb0a4c3124c92fc0452181497632f834688a71744229520b8b32482a92dc32d069d49661a886230de5495e35581bf04b6032a225c5330742112a2edc1cf039a090a225c44b0971175e2ed85d6a4ab181413082cb054d494e3118644a4a33bd482282971eb94736013913f2399493e0ca8752a49b450471e861aa497066c26d52058382))) (q (ReplayFast.packedGroup 6 0x45a419890f8a69303b49a453dd80d248aa9edc4e315054ede50093b682a706f429187790c5203b49b291a9030a03040a950fd86a643f289ad1350a414f669a2897ca7af1a9455a531195ae4e2458846bda6223e0c75982831e9d05fe0bf86bc8c27184c32046478f0e191a9c1cb2d15be2904085938303624f560768122a7a7015c20653d18bd22caa9e1c97b04a62b2237ad3c315c11b8631086f4813b1b843d0809ca787042c9e153cf8daa03223cac1850f294f360858758a23b1364269813d2239456e356915b0e6d3d3635485229dcb3b947a653cb86564d729e4d34f12fa4cde99b8afaa78f00e41c553c58c0a0b5430c51d1a3a2048a866d0cd024d4f0e354842323094f06262843f09854efe2a68396a77b1a949ddc127219a18529dcc9ef05860bac9dbcadf165a4e2459353b582320afa9d9c2e713dd4ec624292dea75f108c4bd4c6598ca1be29d6d3232757005c03a53a984c225ba9d3c1c10a4642f685e80c89bbb15346ee53a5884e10644b94ebd9d7a0a0476053a3836a4e86197834ea7371aa49cd539f80624e749494001806200049cecca103a54e6e99e85229b9b04bc8ea920c82ff37346f4827f1c5105769c584d882b7056c0bf815ca7334444309c66f0c254e5e35291a8830303b48d441298c361e843708125825206040925211836613bc8b48acb0ef61de406086df0c5248429a1c18502ad2b2e277916921da0572382c705150e25f41258acaa65f4d0c543932f12f91b9e34f86e6a71f1314261846f09714cee99d938ea72b3d1c1418ea8a7274e4c17082cb12694e4e4cb82c9127d4e461708ab4a71f2e2c1658b5694034e3c17082cb14014e3e5b482c914454e367c1828f1d6537ae10281f91bd53dee1198ea29e9b3dec75782831e994a5e02984b8a4bb37ec7bf83ad1ee5433e03081ea9eef37ec0fd8f2c974718148678ba28d7b37346ff4133a52e0d8a068cdf91eee3dc2042c5e924ba148a033c5e90d3602b428981b90c2a1e843cb86e10eb6063c92c86f30246049c1fe80d1010a188407680f100ce04cc35e538b828204ec1a544ab80be12ac1d15389837a181408586a50a461dec9c3c6df0e361e6c3ac8123050618529c2c10b270648bc59353838c0a1b6c37087190f420aa41308aeb066e2cbc9c0c69b0bd218529bfc0c51cd54df6302810b1e754d660e1841726b14dee3529379837a148a9bbcf8304ee3d3a9bad35305c24dca9b4d36915c20b1457e4705a6ea093412c896a83af1c140eb537592ae094c53b53739262094c4ee53719576094c4b6536f9bf63dcc1d48f789eef0ea47bb518d80c2446a3cfd18d0a451d2630c87490f3d4db6352934ca6d706ec9ac536985960b6c569536781da4d968a68522a6c7278c12d8930a6c303cc091535f866e09b28fcd1f912fd4d760e19358a6b744ec8748736a6b31ab48bf8736a6af096c4bf535585b625fa9a9d1fb12fd4d4658b85e916294d3e9a7825304a225c29a7cabf04b625aa9a6d2c90a454d2e0ed82bea69303cc51c40a188ae131204ec6050c310006050800101394d1e02b911aa68b107c5835343a68625c412b8956a687096412d8a7a9c7b38f4291534184b6260299fc2e913c54cf63be878d0b654cee16d82d914454ce61968b2ea66f093c5654aefa66e0cb418f8aeea66f2b941938afea66b17bc2f68b30a66704348c2533180ae0e82997c25515f54cb63cb8614a2130dec88451cd8bb647328d4c1bd23511ba60de86e883cb02d40f2519984a64662065c1bf0195099629e8264a5bb020496e526b8d3649aa918c4e12461481620f92048f7f10843df4785836e1e12900c69f24012e8e0dc8ba2a2c306fc8b05187884a461a373c3270dcd4cae99287cca61306dc98452f989c64be2994c03103a542e61ac90b8a64f00cc1c540af86aa02ba91dc4e32475460e28291828a3f143428f52678d4a0412922c209225939ee3598372822b045473d52338c2248ca625c0391895487e1949244a32f11d49335169836e465a46fc4fd22d11dd60e587748e6f1ab439b48c78456487a229c47f08a520ce463883311be0c84425483386460cbc41948c7918e23dc1948836a64b092c4275323807a04028fec61123f94c862a785510d2d4c7e277910ea47f071491f531d89f64c723acc60505510ffe290875907fd4c7621f931b8276135a98cc03f00e90b4603782d1245d41a629a8562973b18bc5ce4e459c8a0eb41d590689c8b39141d38e40a62f066c0c98174973b04ec22484ff09ad112e00b8113089526be4d793170836109c5ce5317935e26b420c89c2935f10942118417135d4c56105807aa627016c0d64e7b83c20afa6e8d3131ba2030c0638e7a9ba337440628e1aa6273fb472680c11d354c46988827f052e4072988cf1b05023b9a772cee5050209fc7884ee59dca0a5c8094bdb97c207dc0f98bdaa61f175c136530d8376048a985c1cd0702157c3135233a466046423984b6a613138c8a048139022204c2a15307838606ec51053059bf6389c13c8e3aa607098414c53019e323e0414b908ea5ff16942a152fd8d0e1d4a97dc0ad0842165c1ff408d811a088a97cc12f25e54bde0db8156a5eb070420f9240a5e706dc0ac42cf859e0b3451052f18d4a48b2977c297050631d2976c79b0c294bae2e985f4a52b4a54531515d8d4a4572974d2e918ea) (q (ReplayFast.packedGroup 6 0x132c38285a1094a14748958de50bd206f49fb94170ef613843cd92f102aa092c5418b9d150105565638b9d1589043e07a8155021d44ce0c883708a3b219c1258850894b4c944324187804244aa087c6a50a1a25cc26589ef126227743fe87ff139e50f42d081c1015644ac17589e5083e043c22081870eee45a42c589f2830f0d542ca868b0eae45f40c383910d86041c25c4155858625cc265815514824f844a285a105d628dc28e8a3082ab06f416186a512e603b4a19876722660bac0aa920127061684976941509494bb6076924682ab06f48a0877b0ef21b7c3148125024606140858155018225b2900c67f06e206444b984e30b164edc59088df27b144ce2658de78b161c126f2c41f27d229f23b3c2c312e6132c9ef8981165e0bac2d08ae31616147620f938881eb19fc07a90fb228642cc18e851d240227c228ec67f01ea07141b982c322860c7485990fb12e6132c2ca851d164e2b244f693e7165616841aa82eb27e5147628e893113ce27cc4f081c109d6188c2f691f68a3b1a94161932d05d6504c56093de81eb25cc33f8de506e60db40d7831d01ea2cb44bf89f1162a2ca452185a109da03bc584841f0a3a44cc3bc83370c522cc40ad81218182048207acde501ea27b45888a3f01de0b84236c07d25d903d633f8de506da0c741b981910d4a25cc3438595262227bc49889e7139e168407a84ed0bda379c89b89e50ef604bc902876713d60ed4a08846ca62301f49a482e125db131477b4de5a87e0bac16189731bca2cb44bf89f1162a2ca45218ae10b42070407684ed02162c2420f93ee9bcb50fc17582c309961a1c6f2897b159227b451f8add037202ac1aa80ed2852042c336869b02462cac36d87190d861d64095812d04be2ba419b83169bcb01f416186a51bca273c51c8a31037a50ba6f2c6a5058637944f389df25da379a6f2c2c30d4a25cc07694410b424c4410584c5282a031c6f25311a6224fb4252544196262b7c085914ca827504c561543f89961c142cf8568a87b4f944e952558d3650f217fc2610ef61ddc38d871f24aa08cc17f543d836e50ca56dc3a118b12b6622283c109a502760de810b0d4603b404e812295a306f429193890ef62b8c568879b0bd24c749788ad895a32b8c5688adb0bd2188c27091f6a877010407d520196522c545988aed0bde188c900532d837a4cb458b942f15c54cb628685e915822b5c9968ae6a8532c4451f942915b950be085942ea87314140bd5437839a074415d5433866250caa1ac1b122821dec3bc86df0c524d0e9a18122a86713bc2f49399a73245022a7c54f0ac9474e90f8329025a474a9bac54f0ac54dce2d8856aa6e31dec3cd8616a6a743ac4bc497392e614cc9a7c5b10ac525ce26593530d4619fc2d88705269e4dcc9e1897328624dc4175943506e60db40e2831d28664dd40de815301da25dc0869364a8630b549c44973883a10a4a188972a5ff16a497f5435899619fc2d88705269e1a4c34386910d160bac9da91230ac550ce5178253128950c62d485a5283550be3029426a85b0cc451a542b888a4c6aa14c10b0c0a06c4a13c0f30bda4a820c3c6870b2a061c095812f07fa27ac1da844909b54d9e08581bd05924d9aa12c385070221f462c886a8ed312d42588117074117761c28381096116ae0e883850bba150a265c5a30b56158a252c97f271225b2087c50d0d0e16544f289df126227a41a9810f0c0a07040568523240a1dec3bb83b50ed21bcc36184a5099604ac21891d789b627aa3b6c2eb23ae076c3b654238ffa1ffc2a15421911622342a1541f910622142a1514d837a03bc8a68de68cd3189409884cc8c374d244f380f5139d185e30d86690c2d507633085faa8371f3c3e68542a3f347e4596541992fe093c5665397a72e25eaa0bc5e90d4a505a976c77b0bda4bb2996c60526594f9e9f38a84a82f4e6428d53e1a7c2289aa0ac41712e54e663bd87790f361e1c9cc541392ea092c53f53dfa7be2a2aa08c43109b5503e0478220a81b03cc092540b81da290c9c48a30a813136ca03c19b09710b4608582d0a5db181497654058c4204bc32194038dda055a8dcd1b924a5184e3cd87870c254dae173936a8c2717a43094af189862bc4262540182164ffe34f9184a7fb0c5c57453fb88e212e2578c43f18b12b060de926b0bce19bc90045018a0245aa43ac6a5248d21c6578824f15810426567824f15fd03c69cb89e305c21a6c084936b157e21c443a8af1240a054c03580ab01e1278e4ee824f13c54e5e57c824f1591042634d832d0662278c55f887110ea2bc457c806b01564814078d3a701060b840359397230e03c407481090d9b1b3404f52a1a54218529fcc309043d2b2e0768acaa7ef1a94291532da4b24cb29f8c71927e14fd617093f4a2672c5457684ed025a44cc28e53f596564fce34d8b0515d22b7428986798c4609840858678a7e31c7c152823306014fbe8a6851ca7db13b40dc82e10d4a1e54060914a8f2b03b417086a50f2a4d92952d2a527da25c4124896aa7db255c952d2a504aa092c55f53eb82320b029cbc417272d0486076833122d213bc3bd87790dbe18a4090818525ed2b2e1988acaa7d3092c20f8ac0a7cf25ec1258ac8a7cb24c412589dca7c72a244bf824b15994f864a2824b145d4f7e4c0824b159d43e635285e909de) (ReplayFast.packedGroup 6 0x26a259bcb5704b62cda85ed0bd0a41420606e943a910b1a944424e5185c2461a5c6d07121020ea47284b57a66e2d5a52bc5d108e617da523ca5704a6291a5a2cb8d04a62d124cac04f277d00ee01d80749323264497a8994932f265c94582e705aa26424cbc9a7127e0b344cb533784a62cca1ffc69f07fd4cb60e086a5084a4d32992c32d06562552988c6a70d46269259bc24f166d4bd61288982a5db0e6c03151878d4a01ac212918703124e9a890c98f04a2272a84dc5bd26e92cfe890909b04b62cfa890d2f51385426e5c3824f16952826504909b1716093c5a8509ba1364482504d2ed139127de50489f7127209444994b3f84a62cfa504ca09127a093c4fc52f5931209444d152eda136269a91ac0df092939c69ba858f015d39b673680c11c1a08cc7034e6d9cda08cc7384e8f9c760304747521186e6064c15f411d9c9a0474820520582f212140b952018d0e1a2ca0451d384c2474a81bd041205a0e9c81b51b989de46e23cfc79f076147ce0de93bca3af1a9c1b1507fa03a09e47c150039ece400c140906082671a9c09942278d0e089c18b907e96c3180c3028b60a01b41ec140900ca0ff15e41124e459c8a393483783a920fd047608e8f16a3a3155c1ce4a538032005400581e10222018a132c11504c923d684e88f505c22032526c31f06560cb4529408b81160944195832d1499022e195832d14e9022604580890359472e4b1841712bd45f602d83a0a25709848f350b1812206b25b1c10b16c53cae27b84d29c0b0b8492a4de581de13c434f9434980742c49294b9d81da06c434d85e909492c2e08382c089971884274812f09952b6e2f486a527312b5627b924895a342c49014acd821a180c1709426958b43ec3fd4a818d0e19fc1f8866493c713eca154973821618149c34885a7ee180c964487d89ba126a438c26113c11d9e32f85f88ddb38141008f2a8dd31094a0a46798d7a05fc1d58ee48ccf073410645af8892177a2d5c1c1083e148a2cfc2011c0d167629985390b5d1476076832b03620d8c39787330dbe1bac9a144cb82ae1bb488844a58216181495042ff870a0e0462c887c84c70cac18f8a32830f1a7c07684ef2869054e08691d082133aec0f98ec081eb06f49fb877b0f3603c62f48616815f25cc26580af272e04240a980f112fa25c42d082e701ea25b4a0a938882bb0b9c8d885e9180503d62d0941505ce4d740ae80f51289057617393ca81e3132c05780f10211054e4f189308213506457e40f5863a0c7c07a896e81e3132c9cb8973266e03c42c5810881e3132c4b993370b4221c420f859501e1043e55e831f157d03d62ce868702722f1418b81cf0442098c0c340af92e6132c33f868b01ea043c9f18acd165a222c446897f13e22ca4055859d0b42167c89581c11612107c0ae837306da064c0e2831d148602bc57089f10592054a057cb0906aa045415e825f0b56098c576812d15b62c7408686e9015e199c392830282bb25cc59685a116122ca44f884cb159a1a1c33f859505860bac570810b02a643ec8a190b316620c74576869f0c4609848f993f1163a1ddc98e92f51645054e4f88ae102162ca44b98b2d0b422c2420f850d03821674265940b148605545768153063a0cdc9088b3082a719fc1b8819102a5055619280be82a7290c4f88b2928162b840858687062e0c640be82210126136c59184e327dd043e265810f12f627b49f381530cfe0dcc0e28a3f06da0c740c98973164e1684582851303720b84076815d15ba042c302815482bb25cc59385a1160a144c44188852256167c2ce868b022a0af42d5826315d202fc0868adb1631054e2658ac906aa25cc59385a113da19fc2ca82eb02a643ec85993f482a70bac56e860513da042c1618973164e1684582851309962b240558355037228fc0768153063a055605f8ae9066e2cac9e8869b2541054e4f6810b0d0e19fc1b8819102a61b6c09141538e321b0c154812d04be4ff2087c0f5021e19fc1b6831d06e6064c0c881af0d4a25cc34385950d16054c4f789310ffa1ffc2ce85a10b3e44ac4f2841f240a148c0aa83b50eee0b2c38f89df057a097c2d5826309b6278487289ea82ab25cc4f785a113ca107c26589dd0156167c2ce867f06e607144e7836d063a064c0c881af0d4a143434385950d164814291815d076a1ddc4f9833713c204b417f89df057a472c2d5862523ad054e33f836d063a0dcc0e28191035e1a944b982e1094a16742cf8153128a506c07681552869054e4b9867f06e606bc0c881c506da0c74252859f0b42167417081930d4a1a1c2ca868b02ba054c9768337146e28cc20f920527ee4e241da877714621c7c15e825f0b56439426d8a3c82a72914585841f02a5057618e86a50d0e165431d9255146e107c9029417076a13740ae9234894b0b84352897d1482054ca1980c527b22cbc8ae88df1641055626e84e326a5043e07a810f0cfe450c18e90b321f60b0c352850d09961a1c2ca8155287a27cc4f082eb0c46277c8f9860513d243f498e89ea82ab19fc8a1831d216643ec16186a50a1a132c34385950ece17a40aa82eb15a212942d0851d12d625b44b783550cf114760de80c7083e2b540858605277912964b9897d15be031c9c241558bd206f426587050b3a167c0aa896f2836188c28291f709c225e409d90ea82ab)))) (q (q (ReplayFast.packedGroup 6 0x1a1c8e4545589a6135434391d8a89f154c25c543f8a2614342159449289650fa8bcc14122f1512e07f84fd0c564f04269544981fe144c288850d28965104a248b9717262e8421f84f91a495126288850d2892105407f944f2881514e26280ff0d0e3caaa25c42b0a1e1434a2585e9177d512e21585130a1a512c2f48b9ea897105407f944b289f1434a278753081606741c084a724021354a28c4f71209513e07f944b0d0e513c21f8f2aa89f16842868bb1084e26daa26c44925fd512e288850d28932e9c288850d082a03fc2898b97088a1d4c20580b724c91116288850d1212144c5cb850f176a242c34392ff088a3caa900c40b0ea6129c1cc819d07aa136a317d20108150f5631786330a8503fe28985110a1a51041e08b9701fe51041e085130a1a2e7a07fc38328820f1c2868513078223f4a1e83d5085617a45d080ff0bda2e4a07fc43f01fe066c25c94478aa6162c2b154418a1e143421594410a1a143c5df858b0bd22f02a20cbbd084e26fa868c50f0a2214345da43dd8a26144428683c1172d0f5686883d507ba5104287850d1836335c06289bea88b4dd42b185530821434628694410a1e0eb450d8bbf05c219d40c1818b0cda4342a21c5a126e9510621585130a1a13f41e084f7172650fe2f78ba0a87b15443048542a86b00fc8cd5433808a11f48605285a32e14cc942542988ca36c2a13c03d23354d3e0a6875126631dcc27a456f8ae60efe2ba84d2810f144c28780870ade0efa5f8c39d26622fd42538bf0a10305ac840475d8a26143c3ae4c678a1e14442e484348ebb020c1dc442ba84e319c2158d5b006e0eb41d38c011b6e35e42a99283094e36b4230942b0d821cf41c58549193910aea138c67286630041d58d791b6e154ca14800b00860e8c61784a7018636b4215942b08ba0fac6de442b8a2614343b0875d269e10aaa19d42718ce00fca14542f829a13d2a15c50f0a22035421b54298a26143c28683ef218230bc1f583d708ae36f46c5814d010613d43b7c3b90e861dbaa13d427285650a4600542b807a0e9c8cd8d78a8530eb4a13cd5b24e636daa0dc6b106d9310e2a48c42a2b702049cf82330a4e0842297c1cb0a5d3b8e0e1915a8b0b16142a14ead9d5a0a5c1408ee2a427183425b4f4b861e484a756cead05063d2a8bec5a3219245f412154198a6215a2a09c5d704d1504600a80b103da4322a05c06902fd50262ec85d50d2d500e30486970bb212e28bec0b1044503a6074807080c3446c2a9917d00c243229fec55503d94fee2e785cd0d2d4fd6103912c95b318bc56c522181ee03e489f51f5858a098439b92210601348e34f84eb0bde188c8fa851a9a43348c69081aca7e7096c1b35215837248528bdc6a9038245ea873c2e721cd2a4e0ba809702e112be257805f074526e602190c092bb25745498965049e2a824c3c9b9130d4fc62ba83cc8ab7156c34b53efa642158a547d3e70ad525764ae825b04a225624aeca8f04a625728e8d1c3048e16b48e853ed9546259c12d8ab49faf06fc7eb4ca1994249b29f4c53b0b254bce979840aa7cf08342aa8562a7c714cc2b153e18aa6158a9efc97515e6096c58953d98a6645f22acc5591fbe3fec2358edaa7a314c42c953cd80ee014402b8410a797108492b53bf873a4bce1d1805b0ea50aa6397872b0e361c7c97982a883031a940c053b7814e05ea8bfc1c322fd4ed62b08626a74f154c2b35399840e15aa9c3c14d02a23b3a95ac381256911e60b68478a69b0b549e6444b8c12112a4f1c62f13c514063158500a67b18449da50cf8abe433a90dc33b24350f268f783c88f7b109c3de50b5a3de42d294bc057252d4ad62ab8542a51b444c1f9473b89e61dc439d45598ab23b742328ed08ab311a42338fe083d315640f4452f8ade14bc3ba51498d524ad27f1c6a9267a148253dca7b13a60b9c5444a7994f22a144e9922b15113f5e8b187938f264d3270bc08725192d9e5b38afa9c03080c70041eb8ab207aa3dcc7b90a8e15247f04479808211e48a44e159c2e3f647eb8e149c2f3f8c7eb83a71c2d3f8e7f18e189faf0eac1d68fd6a70b386c7c981f71e813f967f28fdd0752386a9b8d3711fd94e0e62c84c2a6e3386c1d68fdc9fc70ea47f15353898a4fec261534985aa129278ec1bb05ce04ce301813296cf4d2452049ff838606ec40b42cf859e2d9c17389fe9e173c7422f8f0aa5ef04bc27192f686cf1aac1b3534d8d5616da8bfd17f21cd46060e186ad23014d261908aeaa68712142625337898a110c2614319842a04e419c8318a323500c3224727a2d21c9c8c84b67859e2d9a978ce3301823a2a042c6a5010938f62f48a478d4a38f4978408b968a022c1988a468eb31d64979c18506052d262819218968b2d2412d8b448e4b1c9406286eb25e5179e2f384eb23ed23a625c88e88f471e8c9c052f5839e08ba4d4c3311351019e1708603021a019a090c1bd02414a2e0de937127ed2b2e3d58c5883b3013c0ec412182422b2a866c10d219a48b2078c2e101e119ae278866a8f6b1a6c3da51d38b2202ba601cc0323212cde16a8b9c93232cdc4c85187864a0c9c52c4b7d8fd623b412788a096eb0cc45ba4b3d85223c6a4dccb3d13722df25a4cb45049e2d4a4dcc24f1691268607691d2930f26844dc8251130d2d6e1658b5aa243070c2914b57a242) (q (ReplayFast.packedGroup 6 0x26c36487090d6e456c2e480d7198e318c68485770926154c2e983c28eb3145c28c804b009a4b4232ac5170a320ea407f8d748c2714646cc83a7075a35d49a38bfa8b9303540698d09257e36a21a7c6a105b60d3c39786130e5910ee2e4843a8a4b1494775845f1dd114962358461203d084604081d78caa149c29281d7042119560e986550df214ac38482108cab31940e9462f8596098430286230c5e1e5c9c0462f8e321c7c3ac457b89de06dc8fb442ba2f643a49f943c983260dca0c5cdc71baa0a046e140ff8aa60e7202dc18b0a22143428980ff172e016c1e4857b094e10ac2418a0d0a26143c2868b992492463447f88fd268e154c1ea856309a601844d68b47251e01ac5ec8bd704662f72215c3c9098a15ea1e4c0ff03160f24860800b22350f2628680ff0a2623fc47e8511172e143c5cc805b090e123421f838d077e0f24306819b21dd062e289850d01fe23fc47e8511172e143c5cc805b031615ec671838f21be12345e592288317143407f85130a222e5c02d85e10cea060c0c5866d141a2e7c26284872466237c2158b5c8b4b0cf48d0457b81fe516c9a38b7c888b34e46948467188d0f2e8ea864281ff105407f8bf10796016c8ee865509ee17e2202ca6f084e253a1e5c50d0796143c07f86750cda4f8c5df86af0d662f045c1815d14350f2e02d85d101fe19fc33d84150782102ca2c8752844f512c20840ff80b61054113890901fe173c2e883cb289a1014a2c94430ea5101602d86750a1e142c336850d1756512466043cb80b603fc2e885a51212089c33a850f0a1619b4286841507822eac2418cc1080a514a07fc5a51212089c02d850d082a15ec1e580ff0906241497f83c1240103fe20a89090af60f2c2d282270a161434a2880fe87970e141c183810c5d03fe97f80ff088a0f542a183cb0ea606a43f586968af71694484822700b6143c285850d082a243c5d5890d08ee120ca29839925fe150c2bd86850d1e160c9f7457b896a068c0d287530af61a5a660c5f127f62f045df8a1b06ae05745c145a58b4a2fc6287850d00b6178433a8183031619b45df8a1b05c24eec03589be8b4b2424113805b0a1a10541e0945523920e142e8843f073224142d283d523b516962d292b492132fc4113850d0a222e9c484890b0a1e2ed420a8f2b15b20f0497f91d919813cae287850d0a222ed41e0850f0a1a14445da84150aa64722660c3d50a860f2c26c4bf18a2214341138ba70a1e13dc5da422788ae016c2fd850f0a1a14441138bb500b6105427e850f0a1a14445da862b08ae0f0488e85d128a910260a08637062d089e204822708ae06a4285805b0a1e14344df8427177a16849fd858b0be5245e99e8b6491bf0eb41d58d408fd71a14256945888131024113819d11be06a4285805b27f6115c2f945dd86e60d22204c68b044e068c20484b9278212da215c2d527750f0e86080110a85089e050805b0a26143c288841508560f0c34585a50b5a17742e385d30ba2514c25a8405033636046d08d0301ae10f43b1874f010e0ee43ae8cc100fe309c11392e48bbb1a2c2ee891725fd0f0e215805b0a1610543a984110fd60e6448b83830785245e287850d121910ae20a842b28b91fae9fd85d10b9a069425a442b80b610543f585d10d1617742d285a90856150a3f5c68b28a612d420292fc885716842868917084e1faa07fc5330a6e0e64222405ba88203fc28985110a1a016c5cb88fd11fe10ac5be8bf119c60e3c27b843f179718341dfc3d517960efc2a14ce39ade0eac5fa4bf181fe1434289805b08562df42888b97288248a4860838f0086309c5fa80c313592f2e2248bf088571434289805b0a222e5c07f8553179610ac5f8c6090ed110ae286851300b623fc47e8511172e510407f842b07420f542a1800b17962fc41e3c3c71e552fc62868513172643046d0845f1aa12f2e1d0800b288203fc218843f21822fc41d68d50888b4bfc20584110796068c909854280b7492ca20805b089210fc1c280ff082a11145be90c10782004497f840a96fb35441d38d6e888b51041e0805b0732492ca208449087e0e1420a84452182004497f83d50ea606741f584d8888b1054207805b0732492c2569441070a03fc285850d179635441d68bf528861d4c0ca85630ad2082c73d8ce316fa0f5486b405ba88203fc1e0844500b6154c941945a80b751041e08445082a154c02d44458a22143420a945680b70e8c005805b218211143a9524ba8820f04925545b9aa20eb45fa524b8a221434925944108561054a2d945f09b606743a984450bde2e9aa2fc41528821444286924b1212242c343916d07a94bf60cd81a325fa136a925d44101fe1054a29945f0d161a1c202924b0969517e20a944128be068ca2e545f882a03fca299441096a1a14a2c945d87821d4aa2cc19d080e136aa29c4b30962068c3458410a893143c286851328862e625d1c2d517450f0e1e1854281ff143c28680ff289210ac2f68bbea89b102c206868b2897068c25c543f833a136a07fd43f01fe1444286945928a60e14a2e944b17722474a26545d8a22143420a87530816067425388df1771514ea2c943f01fe143420a945b0c5e0e04a2987532402067448e862b09b5516e20a94550a22143427e8bb8a8b351242f7842aa8af102c2d089bd084e2eda8e4c40b081a) (ReplayFast.packedGroup 6 0x13a46e647258b420e6c20843b595964372180c20b208108666488301005a1c946998be106b2065c0cf83570432197c1a3834919c208b40f98c2500620ed40258bf3236a0e3c2468174843308646da4757892601f2392c7570e4a317413d92891a011ece5269187149d1d5e3928c5d052a36d2392cc9106b20d6c8ff82791a010ed65f08655197e237c6704301870e0ed41808c250e4a05c2180c3b50caa32fc180865f192200e45f0835906ae0d240a28ce11942310a1dacc91076a340413c8d3286030c046da472788ca4c9a392c35906ae08b4938466382de198a1dac35906b64a246da829723fe3172180cc9104330d641ad8297050231748ff8d00826b08645118135076a1c9449f825b04b2282c4f889db157e0cfc18083708e4b086451181350d62306450546438a2e469a10cc21913e10c060ca8207048d0a9e29985688433163409ac3b5144a28841808a0b127e09544f889db026a2744277832f043202e4507841f0e4e45dc7714219876a09142128726826b0c04505893f04aa276c4f883b5026a065415341358602282c49f825513b627c412d8a23260e2894510869f0c86068c05c8a0f083e1c9410c85210f061cd409a81db17c908660ce881f103a137427581752442285209ac32d076a207c40e8243041e086410a8a050c4604d48fa8a0317e20afa392c0a713e1190e1da82a7848e09148ba820f054e2812180c93f144a288434f81c113e2464c502862306021ddc3bc871f0c521e1c39289d109de0ca4096921f02ae0a0c3214725a326281431183b50b4a0cf48868a230586096419389db0eda280c152c26105490c064f8919314421c944e885a51446096418089db0eda280a392c1c1144a1a7c2779169018a1eca180ca25144227c48c98a050e4a0ed440f881d064e098418089d10b4a07148868a2303ca43dc2758a1d142a04ec84c4725863a0cf44e88261060313bc8b4812d0e4a487a152c77b0eee1c6c38f83030602061410782a503aa090a2acc43f15a90ed61da8a2087fb115c03e8558876b168c51185ad141e1a1c2ca86a9083a30b46238a2517f6318c26e84ef143a27448b583b5127e02b41fe875723592fee6238a25185a168c51185ad141e107433f831d17f6282c4f88333247e281437389d098c730b42d18a230b5a283c20e867f0b2a45240db81c313a2450c5054c478b2227c2616cc2d23a62892616c0af0b46288c2d68a0f083a30b44e8893f04b6282c8c986e714091c9e10782150e4e2812616c0af0cfe48fc50585a31446306612d893e97f728842d68a0f0b46288c20e9307233d0a9e51081d503b60a9c5014135927e47ac507841f0b46090c10c820f048e02d404781ab032a067418f835f103e207416182f11dc604d45fd8a24826b207c40e872709d6274450a80a702692fee2d1835d0d5e4ed434b8bf18ac2182c2a142a784c20c7c98386ad215e47d41b1866f0e5e1c6c15345a5838a16925f2c35f13fa496a5eec1190c22437416081db05ed04f609e844709a92f66862810097a7082484d8246979b15249934bcb86a6042c3774b7d97c22f4c0fd8c6e968f02b49e54b338d660db255fc33f283526b61418f44930b4f442b24983864e18ba10ec21d011e42c24acc1f503ee38424a7ce011f19243612985990d5224268bd842921fd24169f883f291fb14dc2b147599d5a403c13f8f0c8c2714c42b245c98a62158a0ebc401268d043e060809a805b33541ac835d06ae00b40eb8c6b0b92043a177c01d001a03ea0ebcc7d005a0d641ae81d7197215dc112801d18da0d641ad826683af31f418e820f045e025c642402d99aa2f846938655197217240eb8be5009607ec177822d183200b41088c7c83af335469386550b922f841ad835d06ae075c63e81f314ee2afc55d820b1a220b344ee41d78caa2f8434981a9045a306463e86131a8600c40eb804f1a7e4d1c2a992a90ea50bbe6938c7d05de35645e6835906b647fc94c4655845231aa309d29118fa00c46a18be106ba33542e481f303ae013c69f93470c2610046888d47041603144ac41d799722f842e481f303ad184e94885c906b60d749a384011a8e184c32a80c513060b34499465587be3062309cbe106b60d741ab8b33130a0a74062869519e917265f0823319710f0e0dd81bf127503fe9c38e59029e39da004c0091931015628b851901fd002602a8d5707de002202ac5190786184a004c0090a3201541e1c5c3085d01563098d5680130f0c5fd800903e200fc675807703e6015465740098caa355c00483d71b0d00261e18bfb0caa355c00485471b7e32c46d94009985a020c1e18bfb0caa355c01881c703a6172400482971b7d172663192731b65002637f92ad1aea0de43ac85c90012013c65787eb84124b823acd1b518c5195661680310a92074c37f873f0716115c2628db2878730b41e18dbf0a8e19546c387590fd64b0c66383cf273e030c6cc4655878636fc2a38c2d0caa1d661008cea8cab020c01881d30dfe1b3c04d80c119d50f0e6168031038e33ac10080c1078635d41bc88fd1b0e020c32a8d5701361d6436486b70b92498463148fda586331c9cf854907ae355a1e1c2010eb200c428b8519225232bc1e18d872586331c46fc23304210f0e1e187eb8caa355a1e1c08306f6146428b9129195e0e0406082010eb200c40e3844d1b52))) (q (q (ReplayFast.packedGroup 6 0x138c46846e38a1a45a43bc87830c521b8c18e8839101223440978bca8dc71e1497c86e2863320243ca88dc82ab33043ad9193004a14f43b6826f03661b9c192815509c64be437286290e3e1de490185210d4a23020aac50d0632055446243198dde2afc45a881505864e2448941598eda06cc8c9809711aa22e43c4891f06320564372871f04c2487a3c4c02507060e14377833f2876243c40c80ed064a31f23adc58f0db2246421088fe8db3107c21489008947330441d84a31082107c3b68831108216de42494310ff5128e660883b0042004c08f80a909462092266c83118b220f2251c0970b1e211442082590f7d047e29d837f0706047c1f9878f094613342e18592899b330441d8825082a163c42282590b2e21040e085b889471e3c08f84a310c621448c9858f10aa217c1948623263e2172251c38306fe0fcc2e181b30f1e0e0c1bf83f3082a330429d85932326203411485b7099a096436c84a28b6f0e0c1c291ef09a606743438244894706cc1c0838511fe247c46a8513015a165c34e8351025a16dc3c887890eb6063c92c92fb020e17f42518cb8901b20e440646d98db2232c48188fb065248c2406c1b3045e083c4068259099920e61c1838523de134c0c888358cf60dc2406c80d106a1b6449386e711b11b662cb86d8906b232c48183291805203648f83ff06623f4a36cd14909de138c48a45b58b6a01b436c478f8b160e0c1bf885707e508fe010853b0d0e18b411182448287009400d80210a7614d48be8223028607b48a981950356068c1b982b5047d1bbe1c183851a491b8e468812b23dd047e371811f06fe0e0c1f985c311111b8e08f837f0706464c2c883f30b1e105442284cd91b2249c3738918823f1db466084cd023e464c012853d04de047c2c8890311c22314335c51302ab098442680250026208c07d810b01da0b240aa8eca8c7f0984371411f8b6214f4012853b0b2609ac0a38013004a03ec43588790ffe20a443785130592042c0768155023d051e35883372266447a08fc1b30a7a0094135837f070218fc43588790ffe0d4c28980ad0592042c0768edb1da23b4c0a383a9023d18fe7398e6504fe3962266c5b10a7618ec2c9837f07060e141f98415063213348f784d30322067433d868706e208a412244cda3261a743b684cd036618fc48788d511720ca45688ce08c7f14843bc878719c223441989230899b210441a883f038230b218cd19306310ffe1ff84e909de243a1ffc84109c220fa18cc76d063220d4418898310910c6627788d51172260c48d42a385461a1c335831910721f7c2d188ef070a0e0c26988eb10ee0ffc04b8cc711e21aa427181b31982238c210812f0a421de431483310f090ffe1bf83830c7e0fca18cc38507060a8c343866b09a623ac2d188f10fbe21dc66088e30842165434580ad014e0c642c888c911f20d4431281310d3a23bc0e0851307020e1492084e107fe48c43bb831d0ed61bcc85584cd094223a2335c2a30b4623c43ef88770d0e1a2c66088e3015a144c1c0838509ba23bc0e090f70eee1e0c3b5866b107213fc282831911d62394464835102621e3c40686ee8cd721dc3358cc78b2223e2335c7df09ba0a8c2d188f111de43dc3bc87870c521aa40e083310cd6483447542a3854622ce2c78876854723c43ef8cd51982238c2cb842111de07041518839116623e42778fe29167164443b4857998210ba406c10711d119ae1c1838522f213dc46488e5025a19ac406463f838223c443b8cc111c610841c183850b220f9447c84ef0662443c918861d198d0a8e0e088f110ee215c66088e3084202b431f82a309ba3284475859109c223e2151c6a91982238c2cb85210eee1c7c0538cc111c6144c2c883e511f23284475862124620c748529175048e091446481db041e0d440989259060e22cc15186c28c7f23c443b80a70d520704210837f07060fcc2c884dd09fe141447c852111d623943bc86210f0e17bc31f4ce18652494a66ac7df00da23c466088e3084202b447782590382033436a877d22f533062d68cc0998f134c4754cc187020e0c05c8412997f424483c845f212d32e625c890a995f16842054ca1827647ba64cc0b9215932468539142990b0a4c7a84c7d9dfe3c142648f028cb310bc1f94165801e00340b2814284f709ec1498a0e84f709ec75d827d1d4d09ee13d82951ea9193632c864d0d2d31b6114834c98cb0b6c9ae4a9195222ac2631c1b709c644d262ec4ef036e45c23accead0eb1191e27793a1065e191c3964a9192c6094c54845718ae215cc34b4c4782160b549174b4196820dc2616c327246130962c4854298334dfc7bf4c038d3e13bc6014bfb92fa4d145934bf3867a44325c5c4290dcd269e1648b3884af4fb45c5825904ae269a5c5c9c904aa2e2a5f8cafd26ae2cb25b6c33116d92f9654a825312cd2b5630882f29317124496f47818aee2b52124c7810492262a5a0c195048d092612582491349262e4c5825516812b5696c821f011e091a565c57704560232527c1c127ed2896512895700de24c2512c06d00d6274a511c61127d528867de827f1db91d663ac8f748e470c9c13092030e46479a50ec1ed223201641224a1585020a4c14b8ee0941f283c13f82912011283e78382791dd527460ed82468dc7042c371934c82b304b4194815891bf) (ReplayFast.packedGroup 6 0xe0c657411f8c52483a033c2a3023e050c033812702a60a6c0ac84dd19820e0c1c2823f23262fcc87d923f058619ec33f8d07063233041378923123623745b990f7064e0a92137c9831012236446588d508424e2211fc53d0536009413590fb112222344c1886f02db0cd46484157942a283a0a9c159024e211442086a9108246f43fd41278536056466081271076210420f85b6824f1acc29d81c50b4a42cc73d917d040e1502033c1430546047c0ac84dd00ce049c3fd815702a5058e15a81ec82af1ffc66091930b4a20640e086d902c6055c45e41638b62070436c90f70ef21e1c0ab88c5115e230431183272221055e161853d0a7614d41c0838518b2204c4118e3d103d054e5f987fe824f2b14033c067024e43ec424412780ce05640dc84dd07020e140a98c590eda43ec41e882505c2043403481270dbe1dec28f884082a743ec418406782b2330429e815302ae17d444880670eda21aa033d12710d6019c034885080cf17a41c0838317fa392c7238dff038e0dd443c82ff07f60fdc0334157911a054e8c98cc109ba05640a9876d07020e1462c81b902ae2384467885511ba17a4086860300d20b749de88d482af14f4012919304da330426e815902a617d43b6912702ae21244958861067a0c9c71f8e23050237ca0abc53d004a464c1368cc109ba05640a985f500261db48938381070a31640ab884d0796218c0e2833d02da058c0808069240a4c120abc2e109ba0c9c311869b0bd244443d7879b02ae48b441e4157867a3db4748816d141d054e41888c5115e071419e85a5064e0dac45c86d90586505c46041438546047c0ac84dd0a7a009400981450366050c11f919305a209bc13680fb0796054c457832701da04b431181570dd61ec488888c082a714f40d98cc107020e1462c876d224e17d4251806910c2216442a885b05c2144c0568351025a03b40a944a38026051401280fb0a7a09b40bf43cb8a7a23143b6912710c617d4a05426f85a208fc8c981591982009429e829b04de05141e589030cd623821e5c1b309ba0f2c4658513015a0cc41648353025e234427b88d51bca23321a9c10b06a61bc490743cb836613744d042d1847e464c0ac84dd05a2201c3b69127101204b441183290c4606cc0a2853d004a004c13680fb103e17d434d85e902fe0f2c0608a211e890b468c9882310120ca4317881e847f05640d98cc10a7a14ec29a88791122144c056823f0eda21aca0f841f22d21e0c1688bcb0ffd0b461c18385025e04b443f917910dd08fe0ac889109ba14f429d853509460b44a0f8851198221e405681b3083e45a43be86d5047e0332168c15910a2330443c80ad0a2606cc29e853b0a6a0304062941f0d3e45a43bd87830dbe449ca1182d103fe452c43d84f710fe04bc5e5886b26660bfa168c3811bee0e4c1689424894721446608879015a22440d9853d0a7614d4a0f841f0d3e42f411fc0690ffd055640a91791011050e151811f0b2205640a2814302aa0b0c660853d0a7614d443c8889283e108411f876d10d650849c49422847f14d429d853d283e22240d984dd10a2096411f4155828a050c0ac8cc102a908fe36c853d0a7614d443c88892846214405690f521ed0556358853d0a7614d41c1838506e60db40c8831d0ca2136c43c888910fe507ca1184210d5204bc0768c628287008429d81431cf62ccc0ca83370446454a0a1c53d004a14ec0a1876d04d6051c0aa41438d62008429d8383070a08fc1b883370ca2088c0a1943f22a508fe2d1835d032a066411f90c90d2e0ad42a0449787020e14085810d083b22e462c890a82b31fb40ac87f10b1e1f3a0acc7f50d5213740ac87c7036e33043f0841d0a421dfc2cb851307020e1424b87db06a21f3c25186f70c0a180c3eb8c590fcd128e1c183850c3a188c31287f90fd21ac419f913309b5125e8c987ce82b333043f0851309ba0e0c1c284970fae0d4c3fa86a50c0a05643f88597083a128c3bb86f30c3a341c3f486210a0e1fe2251c6a50a35056635990fb2166450c0ac87f8892f1fd41c0838518b21f9c30186a50eda1f2c66087e105be125c3f8841d2592146a24bc76d0f960b7c87d91a30ff20c743e183ff837a2b6a08fc2a3023e41a435983ff247e1f3a1ffc7f507fe1f0c3b687cb05d20e041c28c590fce04343f686a5004a0dfc00987c7229a1f8c07d84c3092d0ffe3eb83ff0fea181483487ed0d4a33043f085130a7a00941c0838321f61bbc3e387e909c6128c18e935f066e1f6c13090fd20220fec80a44a38fda1a948d081950f8643240ea871d26110ffe3eb87f520d21fb43fc83ff234646843e381af032a1f0c3da90c90ef6075438d923887ff1fe43fa90690fda1acc29e802507060e1418e815922f242cc3f483ff0f8e09ac2fa81b70bd2132c7c5827f2045056618e87d70c5e1f6a08fc2a3023e43ec32c84a320d214ec35985a502b119662518ca106ba14f400d80210a7614d432c85a30d66169485982230c7245f412281ed056a451a32cccc127d20dfc1c180a70cb1128e0e2836b038a39ec29d833d0b250c6649388e1120624544958823118a165c35183510262144c056862503724df20acd0b302ab081c8be411f85460084009811f0152128c0aa85350ad105563b681b32326025c660875b02b2055446588af015a1b8c47086ef0632)) (q (ReplayFast.packedGroup 6 0x2ac0e881cf0c6e206c49081b91306235c0a0802506262444421812b0a1e13a419883528c6f074401180112346163c07d827b084217a44454541899a0dbc3fb88c30a8224942c7888e86df07440e682eb05760ae433e819306dd1506410892905aa24742149388899b15042664567838a46ba266c567099a01b442744cd899a1f222b3c567111e1a7c181932b06061f3405581c1084a45ca2cdc1d1039e0c9c19887d9004a1f122b3c8830a83163c29b856480e700640e680111e723e3c03981f71c2514f64368325104d14ee447832710d914d60ca837286070c0c150c5db039e073434386910cfe1eb41ae93ee853f0bf414f82a11e7514862fe82c089b73d3c7ae82751d650c8e191886c8643209c190886c899b01b403787c086070c0c43244cb81da01a409243038b1e164418143c9a0ce3dac140900686070f24399877f0606226445286ab0fa248f445043c9879222b21fdc0a725e90f26181889923622002168c1d1039e0ce4168430390ca0c0c2c888ac8607148443283c91126136c26583fb112e14fc0e8863b0c46133441581c5067a4684452869d0c821ebc3d487170e3e0984981920320120c0c073889f0bf204ac27d81768a430f2444982c91001133640081b10792224c1fd8897099a26821e4c3c905d6146e29b8568879307440e682bb057219f41e444cb8996136e1fd8897064a0c9c28d88ac8997136c26588ac89b7136c28dd0fb1055136e40084cb115a0514011801101da03ec28d84db1d55146e0e88a1509b70cfc43244cd89de2282265c5e9115112961898191106a0c521fdc1d1039e009441583fb01da2002210c1d1141e3db21fdc1d1039e0094210912f115a1294415833102820fec44f44a590560cc40e880230022200407d80ed142a3aaa210c33310c90fee21088a0828305041fd44a38022006403a4497894e470a21ec4e709e213b45e040ff81fe44e220ece8d20be053478043fb83a2073c31b831a879709244ae43bd823218449c791fc870b10a48cc43838d5a45fa1c0c2090acd0dfe209842e860b25644a742d38d0e199211bc1bd26910556342866480371a8c5d140138026131400d414381da4bda093c2d32659004e834858b002504260de936480430b8436f879b02460a5430a4013802624ac00d882309860b841c0838518b2231448f80212711019e7518ec505023b22012c33505a100860938423124d004e033802102aa004c40f8819046e4e043d0877f0f2e1a6c1aa83810706143492a87fb0a82205431084e10de6146c2ca859b082a0fea009c02102aa019c29e85f506fe0e14084830502860ef434d85e9079606f400985410a0a126c073843d09c24932009c69b004a0dfc009838501f6128c24d938109ba49ba1e5c109108200840338109060a050c1de869b02aa0d542a084970b320f2c0c1841d121e1b849c04497838a0cf48d0891887970c140a1802100ce04241de85e90d36055429e85f50a0a0dfc1c2849b01ce107424b92a0877b21240e2833d23421484491891b0a82244c0de84e1228244043fa4305821200840aa832d069e133442441098042055429e85f50212050c3508304821314f42fa8013004a051407d802102aa0cc40c380ed00ce08c41de913d123617a477d8013004a051407d80ed03620bcc14d869b0bd23b74951810909490ef6198818701da0ef4175891b173a22e21decefb0bd2246a0aac383070a0b0c47a8155103e2fcc48d88490d3e06f419884ef01da45043bc862925ee136c1de4155858617a4170881917e61fec198857b0c4618840aa406787964274033880305c222aa1e5c53d0bea132c40f88ab00ce1a841e544cd8a82244c48d84e126b5132e01084cb069e04c440c434f865a06ec1a744cb80ce228c03388030286006c70284c3105a127c0e2833d099646849c48423114d04c619681c3069d0086010813102850f2e8d887330efe0c1442485411236244c270913a860b00941bf8013070a051428e80fb10f90bfe086930c846f14f429d853507020e1430186051026316440341318d4214f429d85350ffe5084266815c804314f429d853500421ffca1088291c0a507a010c021038a14ec1b986b30b250086010853b06be019c2a0853d0bea14d41618651066a0f2ca10886710fe21bc34d85e90a1e260c098886b05d60bfc89e8603245a1e5c38f9259060a08dc11d8f948ca31504010853d0bea14ec29a8383070a508443f85e920c6416c264850520cd00861968143004214ec0338221063a0cc4193882910de2f1433d90b2824f105420b8127120516de20b91568b3f09643de454189f6328220ec381070a180c302841c8a431a7434d892282ab0e0c1c2815489b70ca483a44cd8c061814a1244cb87020e1444a8c59113912961c0838510b6316442944a387020e143018605099910f61c08385254612944838c591169108627181b70d3e50121fdc40b101d0f2e311862111a10ef646e917912250dd60d0869686330c640ff81f91e590c667a081f51f250b4609c831284df1444287843c803709bc00d801300e90ad62a48d6c854b1d0c1de42a385260a44790421180620842137c38106fe391429a92a8847f3ddc0f9859e83b315240e941598a9a07620a9c3a91d2d050e47787df02860704033889b116623c42cc87d30b71050e20a8429083e23c447181278702) (ReplayFast.packedGroup 6 0xaa41b1424f8e920eba0dfc10d0211063e682827f192505b60b68c69186a0a04620416da5de343413f8c9e814b04ec0c7838d014904ce2c1854282570c04726406786ae1acca04402381aa118421c40198a3604cc3ad87950032004425182f100ea06fc302812b00461f049968816804701ac251872d0606074401181cf002205b412780fb0f8a03b403382330c39093e00f833506821e3a095c72d03a2008c008812a837f004400c80750e5a0744011881d0f2e1fca099c667039a074451187950032004403a872d003e0c7409987dd0fe61f0478e87e48267007c18e824f00d6202c40e8811037e04ca127c01f06060744011801102fe1e1407d824f02d623cc473818b084223b406288848ccf006400882eb0ccd1d6e39681d10046006400887d50eb6201403a879780d604ae0bf812b01f51d6e18188bf1162093c178875a8f2b006400882c30ccd1e4e14b8ede8e4b10a452346f7821a45620b6c01f05d61f540b687250fed05b639681d1004600444c185e90fb23d140b686f68f1f1fdc4c187d88eb71d6c16d82e1101504ae00f8341067a0cd409547899f763fc41408f3e8f0b0744393475b83a21cce7e48f3705023eda333c0750ccd1cb600f853f220d1c9e6f692091c1d0e9651183a48e4b0cfc3e645998b3216e238ec2530b324aca38bcedd1d960a0475246f781f62882095c88f025621a2370c19f032e2a4a02fc05f262515fe37081748443024c2bf82208de73db41418f488de302dc01345e78382179a29bcfa11c0e0eb47cf40638a6e15542a98063004d156e1a1817a870315541c045578aae156a052c5050276063c1e080a507e51bbe16d87a324b5004e0098c248dd7004c8f843bf80260efa1eac01307a91b96009943c8dc7004c91046e1802646ca36cc0132769161600985848d57004c529469d80264bfa335c0132399169e00985a68cb3004c8dd465180261e92323c0130f39189e00986268223004c088463f802642ea013c013004d150e00985428c6f141488a462f935a3cd230ec1d1039a3af47504375833e0dd20e5c1b70395049e302812684f70c7413d459b83e62562215c1c30855150601c8c42830f14fc0c341d98072076229ec6ad224114ee5ed8b7c8a4302dc392451d8b462742266c5450e4d0f0e0e183c287f713dc56c438580b6315a1b7c05b19bd0d9e02d8d4886ab016c5f7432f80b6365a191c05b19510c8602d8cfa863f016c68e431580b632f217ec05b19150bee02d8c2085a3016c6bd429f80b63632132c05b1b3908ee02d8d648473016c6c84235802608c4181913e83971a7c8dc409d85c202720d7c2cb12e5063e27b90b4830f182c132415d8d42057209cc2d90a3903f619881868153072c8844073863e461a012c3051e4a3cdc0fe8dec803f007c2c58024803f007c01290fb027201cc29d80a906060d540e881cd039e1f3444388730156166412981bf0d56458c7d28f8f19a61cac17d82fd0d860a7c37981070a4221a2054c1d1039e0094897813910d901ce07e831f015201cc2c7887281fb07440e78025225e01cc436858d004901ce00f802521f601ca054c02521f6007a039c073063e01cc0e881cf004a44bc18187d911ae234c12781bf0b3210a43c9836705b6236a039c01f07f621ca00fc139003e07440e78025225e0c0c0e680a910da209c441812d036e063c29d8f8f05fa08ec11c826110d203f4439836f00e6213a0c7c1d1039e0094897853c81fb1434181835503a20734356915f0e661cac0c783850de502a6181801f046a07440e78025225e21b44138883025a06dc28687cd03a2073c012912f10da0c0c1aa824f265621cc1b78869062a1ff200fc1d1039e0094897830306aa007c00882d10d620dc409c87cd015206bc3fe886d104e220c055812d0a1a03f4995836f10d20c5631f888a81fb209c0128023039e00447d28e6f02a2052c7d48ec30a0603f2168c1d1039e00948978303027221cc3e68321049e3e9209cc591004b00940e881cf05a20c5444784cd06460cbc1898139104d133629f85f50b36150218ac4cd05a2128c0118011062a0fec425832b01f62084076861c8a830c0c0e681cf0a810c5697a80a70629166e29d830303a207340e7862e862b0b0c196859b0a76073c18181d1039a0c54317d0a305023cc41198f28862b4e8c3968787036a1a8432383150c81187618181cd039e3b3c76382331d7d166e19683030a7e07340e785f50b36211a18ac1d1039e1874311831511a50b46168802511ee0c0c29f81cd039e23cc2fa859b8bd215067ea8f9d04663eb229dc30303a207340e78fab1f7208cc7cb44a3839a128c106435380b634c2168c02510e60d4c012887311ee0b441988836884327fc47681bd10150c8e1918872870b17f4585435387f620ca0a0c03324d904ae445898310d90096266836f025621a40e881cf06a600941818231003e05021a9c541025613341b7835311761a743ea8303105e06cc43492f5012e0e1445b435386de163c434412b8a7e17d4181823103a2008c00f81cf002204ac13d80fb004a14ec0a0c0a7255504ae2a0853f0bea04ac181814104a607440e78353004a10842f48fd4884307448f688da86a70744011801101f610842f48a15108e20740768eaa8283074401181cf0022166c3f9862f0bd21f64210802501f504ae31b87ef0606))))) (q (q (q (ReplayFast.packedGroup 6 0x19c2e685cf0b7e17140d34067a7c617ca004c00900cd017e004805e894700242ab44a18012504a227c0090ae11136004864c887300245ec421d80120872219c00928051086004930e882f00249f74089801202221fcc00928110f6600493fa875f00249904365801242e21b1c0090bad0d0e00492228683002432c43018012469217fc00921950986004865084a3002489141bb8012435a0d6c0090c6906ae00490c4834f002434b4199801206b20c7c00902be431a003c0070006026a0b6c505097d01564f7943115bd002696981a718be063c02a800902de05b496f82a9091e06641308d7082db063c0b680550012069c6828c5f01ba05bc0dd41a7834e36e414b8c92834f063c02a80090cc24bac0b691051a09063e0c7816d00aa00240d38c7516924baa0d3c18f00aa00240d38483092234d41488c5e834f05b40d59219052234149718c40831f063c64f8d3d0522069c6dc4001818600020d3cc6900aa4b1c004418f80aa002428b81a718f60a5c624818f1a69069e1498295186a015400485171926063e24284be82f30c241a5416d82da09f413c8c9f00aa00240d38c9282db097c0bc92e902f2039c12f8055001205b4882818e82f3097c02a800902f209440b6910518bd0aa600591de84a30154004816f0a12094414090f31b71094602a800902de015400490f3192505e6128817918f5094662492e31a6906ae02a8009283a17dc2e98cf2834f120c89241a18e861d7c2964055a5a601520ccc5170a320e7a02ac2510d02066402a83730d1a069c15f89fd034206ac0d381991a4109462aa912d04124aa4128426197ee0ea46a9425183aa094496a41bb807a03ea0bcc2611a7a09e46864055a7ea0152065c2ad05e501560bc805525a6032c22b8cad1aa615249e380390e821c0415481d280ab06ec0e380cb090e124c2268055195a317c6d18d71009e00d41be80d505fe360c96183d9198630a4040814d0d990bfe02a8d7109920aa417f820b17ee0eac1f08d9285ff145c28a8519154a0e4c55642a983e63392130c281052633ca0ddc1bb04c2032c26e8519085e26bc96993151b3e323424a92bf055106ee13081bb0722170c96993151c890aa61408cf719fa0eb45ef4261a62a0f840dd92d304a32fdc1d58d92837701549698d7082f3145c2618c92819744940bc9219019601f40c78c5e82f3032c28a81bb02f2098412882a905fe10f4276858b17790bfe28a841714d10aa626f84e509ce29c42c58a6e84a3094427385150a32296c2768b9884c306ec0bc85150a32098427384ed08322e62130c1bb02f2032c20c82518a2a146452e84df14b505e6154825125620984234817884c331a46cf846704c10aa622d84591b3e09861f08d5c84a336bc6c7846507c2353a0ddc0cb037629942c88a39019606ec532858b0a2a094427181b706022eb435491550a2a14645c885970d5216ca128c0cb037629942c88b108377032c28a81bb14c2298a0ddc51509de13a45d5417998be31a422d846518b6113c62740cb84c2032c0dd84e504a205e418e84dd0332068428c8175012e029c4bd8b0516560d0457c8b470b162c9a130c251019605e49588261068610cc59485ed1b464b8c6d74261a562032c0dd84e504a2145c1d784bf1b4506ee1288179063a13740cc81a10a2a2c7c053833d068605d45c1851517821a8407385150a2e2ed450d81bb0ded094606581790a2a13ac26f825104c22c9419e8b8484c30d0c1a08af684a3032c26f8179063a09441a185150a322c0c9ac851505b227aa128c0cb09be13ac0bc831d0a2a0d8c9ae82d9143d032e0bc831d09ba06640d0851501962c3c053833d02ea2de407382508387070c30186ee84a314545d586ad0386145c5d286f71421032e0bc831d09ba06640d082a907f2032c58b80a7067a05d45bf825105b2285a128cb7f0a2e2ea407387370e5e1b7c17f8a16819705e415483f9063a13740d585170332068428c833b06860d045738b01161a2bcc31281c30d5a098456b825102ea025c4ba841f015a495c8b080cb16262b0c12a851d14fd09460bc8343063a0d045798517161a0aa41fc86ad06762b9c31281c304c22b5c34881a70d1a039c21082bd04be439438f858b0e562c4c39b836504a20b5c56191c714fd108628b8b0d05861cdc39786df05fe279a1fccb1106862eca154c179063a137428b819903421464270862116222e4c5d380a7222a0cf40ba8b6f16f64ac435082a90e462d7c21c81d5094610841a881a70a161a3468f82bd194a097c1fc84a10e424392251c5170a3244a495884a31ad6359c26483d31ac1128e28b8ba70a320e4c5c94439834e1a34160825f21ca1c7c39591b11425108610382f685530b64509417989ba06640d0851502f2029c154842108722c5c2708b0e887313ac26f8b248843068426e819902f2029c21084338a2e145458c8b1f08662c42210c42109ba06640d08177256205e41f48d8e88430aa426e8199034205e405383630872108458844398a2a2c7a210c51909ca2e8420d89c6875f145c28a8bb9178210cc5d943638a320d8c26f84e1172a107c4dd43638a2a14641b1841f17350d8e4da84eb13810aa626e8199034205dc9588179014e14641f483df0b160fbc4d782a88603145428c92c517210aa628a8d7d1a96363c2648459161d098630382c504c2) (q (ReplayFast.packedGroup 6 0x130a3e1c5c1075e15a23e0c6e9098900261ab800907b2126a3dfd14f1c891b161b186c48567068c15982468dd30f6437447bd838a39ea3cec79d05c2269a3cec79d13f51ed610081fb1e5d1ec6352869b178d192e3258416863715cc18d47a987de39120add0ed02b51d667728759075205fa3d2c56327a2196c32784168f472f0c27784e114d518c62a99212835b0d640d381ad0c611e7e34781a5096d0c368169041075a38ba10ec30d04391e7616589f4861f15f4187479786b60bc23cac5870c1d1e3e1ec85f48237005408d430f861e087a3c2c3c50ea51de610281f91c0d1d6e342830b05811d262c086af0c9e1cde30781a68e5b1a1418582bc8e574e547b2472980d62592391c047004d09460638c4683db09440f6472188ce1462383c51908d641f22b9c5730c6318c42a146f78c8618342a140858c0a0b2c04246f396b62e3a2f3c1c10bce19bc935461d96aa18745c446ef837a24e2374c3f909351b3674c8e95075237522d7c3d50b5d1b161fc80e48d2f1a5c233846920611a5e817846b20991a462328ef88d03128c1d0460f8c1e182c2a146618f02090a32cc5770a85046e00e811a83170314063818a861b0c340cc464d8c9e196c0d344c98992193471b83a71c6919361d583ad209d18be86e84c28c3b0b5450342cd96720b344fd45f792a226744e181cb1395157674680c5018238e20b1c55d02c50ade0ea8be106c60adc2e6c44f0a8505de0ce819502ed15c68f5842e8adf170c1c0454da0520a5c77644d98b9a4182264d0551c720ea482844c78ca60f621cec42d0739126624585fa879f0a3c7b6421381ba009a03cc0790c5d068602893d2830f084c949413d85160a3c7a2404f834204f2003c04f0586001c2c58563030e0d5c358941b0c9e0eba0c3c0070b1600fc3f5804f05860a941e79368800f0f3c249800701ce013c1e7807b0932006401f84810586436c0c3449f833e065c0ba449980320fac1c7803f06ae124c2e085bd0902002403a83d90bee1262249d3d10ac5123e04a802689031584099443b87aa134a152c2a500a601d21e7c37907c2013c00383cf07c20e3c243841b85160a3c7c143cf85163dfa1bcc58f135d0a9615f85510ac507262c7856a809f4c5402741a18dd2106c582413da82a25ea069c68909b101e614b8a20809f4d1c02781f100f2014c2b884c3009e1fac2f9404f87ae04f4003804f052e0f847ae404f834204f43f58007268e0a9402782971eb5013e1f783f706f2039c14b8f271cce0f3c79b81c9009e15340178083018a026436486b90e861adc1cb83b901aa034c24f84c71ebe43c47a341a1827a001c1c7848103410a9614b8f5883430a5c7b0413d87ae00fc09e81a117fe0f8482041a187c2411209ec3eb007e04f47e48bff1f8904f601f813d207e2ffc81e413d800e0e3c22b9347007e0fbc09e8bff08f60a947ac903520723a1401a80d50106031404d81a10d910a961fb8e870cce3d8209ed03b1eca1a047454007807e0e3c03d820b000e04f41528efb17fe3bda152c4890926412a09ec00700f6082c1c78065027a0f8477a8489025504f6003807b04160e3c09e82a507ae3bca152c48907ae40f209ec00700f6082c1c7813d1d5212247b0413d80f607c430e85470d1a001c105813d24e604fe1f78e5a827b01ec0f8861d0a8e1a34003820b07de3a1a003c13f000e0e3c09e847d0926123c244861d00f607c49a383e107de0a94146908c854b0a3474f868d018a199c293863507ee1b2484182a5210904fe003828d071e04f4249848907ae4222003c38f027a122400383d71ef9001e1f7838f027a1224735813d027e0e3c23e848f0912187422b934707c23e1c7bc8f85010613247bf8c1907ee0ee43aa87510da21b04003843a827f0e3c24984891f1104f61f0838f0cc2121c238813d1e3e0a3475a413da68e0e3c03d81f104121874330848108e219641eb8019007e1a4475c8eaf1d423ac41fb84c907de426c72b80c5010626ac326813d09aa45942b787070dd604fc1128f7b1bb91a469a3838f00f607c430e8661090e19641eb83ef0d220a3478a4691851a3c44731868187ee199e34685270ccd19663308eb30cb20e3a330cf170cc2187403d81f107de0f5c75b8f130d02149c730868d818a00c49ce86348d030fdc7308667818a020c61b86348cc34d1c7874659890e19461468f1a8a1315dc284464d87ee1b141dc84c91d6e11c475a46358062342a30ec07b04160e3c01f86350c3a12247fc8fc5051a3d0230ec6351d4a1874766463597fe124c76c46259d4a18761468edc8bef0e3c23884c3252e160c3724187830e27f22f9cfc51ec207cc7cd4571871e15c42b484710aa212e22ebcf7f211a0a0480c45cd852e3c022e2c36304d516fe1ea84d88b2f0a441498edc8af715ec14582731dcd15ee77a827f1ffd0f3e7338f63029a3aa203bc54f007e4f341e78413016e01da2a7c5a10a9d15c69098568821f472c20d8425154d00a6014810e8aaf38ec1d490568a5b02cc217406d8d4a0704036879e82af055c3798eaa823f047c3bc43c7887e0f1a28ed20d0e5244c202ec05d00b2066228dcd3b050233c228cc5190a363c7c2328f088a37116422d8f0c8a333c2c79145178c5a0cdc33245158b4210b43a9840f281d024604881988a17188c194857a8a1308a49fc44bf8be6) (ReplayFast.packedGroup 6 0x4b2c1d246e792a62734373899e894b215c42c9431129238144cc41098372148c084877d01da1e34525920b14e507a625281e90fd906fe41e832516e904263d881bf16c60422429c25910a5217e0db852290bb2ae455984ef1459216e12090ce90b3271c4c989831335215e49a893f126e260c4a048559fde3a740608e4e90a729241258a2a8f672864502912b1405185635286148d2f09641258b4a89f30d5c31284f902a9022e04586968cd73f6c7f0845b1fbd191e07c866a86270104a1d92db01b60c4a2dfd1c321aa4a1a0f5c40d081602dc0f5445188a24abc29985be848345448c6864727b20902398c19d032a05ca0f4d10b0be9079e53a8a590e62297a039c7b3149a01ca02cd0cf03ce07a402c841290a3109421189648f631ec434f86a917911bc605986f0909b136496587dc85a719fc16941558cfa0552303cb6116d2181c5dd451b8a3631e23eec7dd2005212e0068ca286fb025431f437786ee0df48364849a1164234232906e8c4f189c3324847a80e135240bc3f908a1200665f880108ca205a400c80120f5211633e87f0908704ec26a44e594e21394534437f87a60dfa3f8c6850d161bda1e4c7f1079121066ff827d1bdd20fe0418f32907b29c41938a508fbb1f7483f47f18fe23e2c13c9022907720ec41e827d190920f681082791f1120ee832900505023da240bc45b20e5136626c87e7902e3e0c14a8eb285931f9c16482e115c120e6138828518e520de7df8e2b01823a0a2aec55d018a031c6e548359cee3f3c0618e128123023c04847d7906a1f5c6fa4835874e0eb46fb421da81e0872210c0dd084120c663b827919dd1efe13e8fb6822f045c41a430d874e391a0fec20d03fa0c3454c933d09860b1e2e187be83fb0c34359820d058e07f23f3c9df059627c2163c4c3267a0b1a186c58f0b860c343f384c3267a08344184835816e4bb234bd3251352252a348c6971dde1a4477d483190622a1421289569067265c21282ce9063289453c482fa6aa25c2408c0f702be017c0134447888e4c6a3bcc1b3127518c60e081b712590b1e16388108be317c42a144b58c62150c37284b483fb07f42a885688aaf155c82941fd85ae4844408877903f908160ff82051bf119ae07b866a9047208c7ff481d8aa6104a40dc411009d0c1684f881b103a3f520fecfc51c3607f47c942039e7e38641018fc2804b00943f383051bd520b61d785429057183c15f48298aaa287215dc60f057520960979190902320444ed82cb13a920461708810904741141408f5c904313a44df480f85be289471742df901e0b7416f89f0903f09dc79a454d8a9a3d5a40ec28d1e71206e84f8fbe903349240be8408858f0b7416f82c68d3b1a7420544df887a13ac26f45398a72164a40bc2931679202e8068f7284f741c4140900a82af09ec0ab451984da1674210446390163a9222ec4630a3211a422e4815867a05ea409c44f0c92164a163c2c71405204616e82c91535203e54482e113a51f2e14b8ed6827b04f43e547db9e6e3b3413f8fb68c4b1ac43ed4567867a159a2fbc5f7139504960768124827b04f4312480d9e7a0a5c76a480b852a3d123eec27d05263d3a3e5cf370fba3f2216bc2d70f960b641708aa2842308cc10848059e7e1f5676b82971fe11c5e402897480f301e438b45bb8b761f523cfc79f0ded1cde1ad87369013417c74e814b1e31201e8a8911319311fe601c87f8900b2c442148b129007181408591f29003116484947fd9ff23f742328ff68ff71ff43fd45f792a217dc194899c8fff1ffc1268259131d1ffe4e5824b16a51ff63fe824d04b226323fecb51049627223fdcbe51569169e2d382468ff300cc73247e39fa23fe414a8ed88e171dd43859280814b10b405247b7837a4d822dac2590b691bae170940c80db10940364481803212022edc5db0dd5191e150864683eb07d43f147b18d461ec2319c1b70f6d0f1e31983c680ef01dc00345178d62145a099c019026516d621385b48ce71a8c33947f784b63f5a3fac2dd272114be1bd852e87070c9c691425584aa0e0a3f9c29105263bea172c2e514f5106e20d92508fe30a4c13e8f5282230af4a1b811088bb117439090768fdf38b41008f5c8c3b130c99b8c5885730ae415f81d10c1d12d61fc84b4859f0b3c30e44438aa2154c26284c30c7e12e4221806283eb2f840fa81f918dd1f8e3f18be08fdb05f424d47eb969e2cd45a68983167501ce0398b6c8fd30fe421d4463a0fa1c1c23185188def1bdc0d3407981ce01e23ecc7d9285a2bfa0e5c32903951f9e1828f371be207ec79347e5a0b20eac71f459b86b617042c181330c1e0d8c1604305860a166c10081ff1c051f8e66681f318ed1ed63da8e0903e637f23f0c23f2709136626c8f668fbf130c262847518b117ce185842086330c642f947dd852e3b323edc62b034d1f66196832b14891f5e1d58f6e85cb0b9457e82e313e10b96172933e81a7067c06947d58866484c2a142d785ba0b5c16f8a0a89bf137c53643bd877a130a3e9ce0d075a3eba3e8ca2309851f3e3e7800682a73a4c0a98dce8f9f453c03b47cda31a288a3e5c9d705b6276a10fd411043d1f2679c8fd5052e3b3a328c5810c4e1cda247c6110985106e9c6841b0ca1044e0cd81a30226045c1c6848e8ed31da40d187528f8f183c15e47c58866))) (q (q (ReplayFast.packedGroup 6 0x417227dc3e507a61352264c35b0991063e0cf818e87ff0b841ff40d18fae034209ac0a70269127641c883085430a842d344558cf61272227c45509ba113a052c0190149111e27d844684270d5c31241eb8af207aa0e8c1d1042513960e7865889bf00642cd44c98d5e1942252c6570c9500263598008856f074415b418f8322063a24ec6870be511561c38706889f0e1c3904443a52a137c272442b8ea60d3a20ecb2b163e13a451f4295852a27ca20ccaff26822cba1e7c1a925b63ff21bec1a916b23ff2166c2cd16850d3e9d28bfa8437086c28f433984a62c9a17ccacf1302094c59742c18336068c1be414f850a05440a78e5a8533091c330819d223d0a565988ae328622caa07cc0f901ee009a144ca2f04a62902143c41d10110a167769027029a3a0a13ec0c7018a374a134c79d1402094c9c9425f946a28fc520842b128908f64bd8b2704b62be210dc1bd0c610386135826901c2445a0f5c23d281d079e13e8f34837f076c99e41a9837e06a40f383cf1d55079e14482871d7506fe2a687f31eca0a5475441a985160a141468f06826f1d0c1dc41179f7e1efc7e440ff9e2e0a447bf40d383521a4c3a94095826e0252054c53301a61fa2045c35b0562113a02cd0b719320162000c00105ed018e20790cf03d500062c4859101260fac1f783d700c6006410382f10c1e00040df80010452022c049859107de0f841eb806306920be410585632136152c2a9840b100a26c424e85eb101a17a42f181e70152110a000c08b03e2164404983eb07de0f841eb806305864edc07f820b0ac6426c2a9840b0001022e049858900320bc430782070b220fac1f783e107ae018c0458229022e06fe19c931705821eac421821a822f0c74161834922ca082c2b181bf0aa618644fb8a09022e19e434d834f0c2e097c3cc87150f0e0a6432080ed0c422952045c09307c20f5c031808b007e01d40d089af09b1022e031809307d64edc2c883ef07c20f5c00c8563045e14cc2a9869d0116157426c89b103ce17a43f241e7936610644e5400183ce00042ae8fcb1f9e3f341fb894c800311544d8849d0c7a179473e8f430002387224ecfe70756387a22acff10c7a3fba228c5470d1900be228802f006a39a2228ceb30062397a221ce0b1cde030c7d3441d90ae10721e6ce1d018639f2031c06305ed0366957813b08a1018e2c4859101260f5c02283eb003250cc03180d910860ce410dc2f10ac6426c35a860680c7024c92f83ef040e011410583eb045e036407b90ab214a158c1e6853300c6086c96540d9840e03ec96d80d9079b0bc49218562842b463420785be81274c54049408b80e6085404543bd88ea4e0a1b4c16902c20bfa007c00f27550c2e158830b034d0c5e37884108547108c3d1427b84f63dc2116c60502164eea10bcfd9056a3cfa0f4c6671e29061e1ac826682a7009c3788784813719f43f891b680e300cc1c587410da21c0404d929303b220fa015c02b00e1042612092868127042404993e11c29024e084856b012608b42e48563213614cc2a985511c8a0a8c326818706660da419e82eb220e128420b863903d20fcc1e089af01a2054c5c684a50502030471241e989ee13120c3c0932136158c2a881090aa60a8c3268533045206fc116831d0586282488381170d9a2e3430b80c50fae1e649888c4b0f0e2d5c320861f0c46061c7d883a71f650426049822903d24e6411682c30ad617242b1909b0a66154c2a8821706ae0cfc1998369067a0bac3c783e50942069c1e9863902123f9426193c1108d04261e984150eb201f40848475108e130a084d229094a39b408487ea842f0bc42e48591042e158c2a9809321364e6400c8fe506b61ad4261861d0e6e17cc5114217812608a40f48591022e282420a82c313ee185c3d0877f26f62cfa0f4d151085d06fe84d93f5048505f63ff8a97156e094c4b44117941217a430c409382fa158c2a984c91c8a154429985910b92426c2b582070032085c18b82eb228a13141de80930456029c0f481bf1099024e26284c3045e0fcc049928f0ab20f3408b8227266e11d439143bd82fa158c2a98e45062e13142c891450ad60bac00c8e150992154429983db07e21414879938f0d3a08bc02381a3135e110c0a98b8d043617da18bc17d0b22085c2b185531c2a1324722808b05e2130c26283bd18b211d49db42178ac6154c7228551213615ac10391eb04860acc115821709864e3c25c93c112090a8e01682a3074e0eb45f442a3805a358c5f641e783ce2552112c495093a11520bec56b07a60fa42c48591085e081c8f5822f0dce0bac2b1909b0a66154c2a89145082606740ca81a3011e0dc4112867b062e05f45ac84b909864dbc15185568dcf0fa4117842f07a616242c8820723d6158c84d86b50aa6154420981a30352023c0d3822506224af230ccb4516ad0e7e9858736816b474405a80b9073d17de14a84a50182378a0dfc1bf084a108c2fb4607a2061cda189c167102107a618981e8826b141440a41098f620704291877b0e3604d430381090f65181e3bd879b0ce62d8430c41358a461dec3cd82430b2a4e6c303861914e604d49b38b68894b129437389c48abb157441a485983f607cc6fc4857829e054472f483d8c92194c20b449da46a12723f6ce5508be394a3c6cfcf1fe20a4c79f43a58552) (ReplayFast.packedGroup 6 0x12c7aa81f700ee115c01a8365203a071c4dc8e810186020c0a680990d921b2c35b86c701d600aa03bcfbd031e3e647aa81f300ee0ad4807407780ee3baca1a818f1f323d540f98365203a38a4063804b07ae405c07483ef1d0103a61bd8035038e020c31a86c90d961adc36380e880ef3d541b2901d20260e9c8078eeb075638a403b820b051640021b2cfbd031e3e647aa81f307c2403c2a48541056a1bfc367873f07d20f4c1f28e8106ca405c81182830182127423381451c52407c8108eeb05ff00f485f418f9f7a063c740924505fe38a21b2ce8106ca3d520c7c18f248a38a20c7c3ef201e0eb40c742ff9eaa080406082ff201e07641d686ff203a1b3c1e983658c6a405a17fc0c11eaa080417f836503da3baa1b2d00105163d5217fc207212a163c4ab41eda4be1224810418f87d24072028c2a900a2002c0c7816705fd062e37b84a282c71ac4357932e82671f242cb8462811b0bcc045c98500f61acc1ab80af011a0ab40458133032a4684185834a811b261404683570d6602bc3c7807b02c644b4099408b8b861acc1ab8019015e0d8c156808b01e2150c2a9881a82c701bc4c285c300f60b0c0b180e705520bbc8b791cf01e2288c0c58977130225fc498810d0c061a6c2f481b12541058e03d8a2502fd02364c2808d0aee1acc057801905661cdc9fa86610eb62d02046c0af225a090a02cc357015e1ac487d806f011a01640a3862d06c60ab40f680171929023635880af011a1e0419b8b411bcd023605782431bcd01662c580af12ae4a9c1b2870500b22a141228577011a088c00a87bb02c6113410993db04f90d96358819d032a0dc4390864c80b302bc3828661265e1ac4427858707a610bc403839f00b10c1e245932285c744b403d81fc851319ac2f2854c850700c493d932883d73d2c0f581a684c708cc0e54261807a4eb212fc34b0f7a0d1a12ac6af0c9216042de84c7105901868f58060826704cc12f87e0826704cc01281f105e60cd415882af0f56453c25c825484bf07c401287d105e5095626187e0826707c48d1856a81e31bb47c840cd83aa47aa037c9cf147e0084522869f00de290421193790ef61e6c0788a4280df290c3548945147e0084522806f14760b84055c69f037a148c3f9877a80df28fc010806f146a0b9c3f887d926b901be51f87f10b420d5c3598a3f128a01bc51387ef286228c486e933d06c6078c099406f947e0084522869f037a148c3bb876b00d20ba49ee93ff146206140108a45147e01b41c88c5923fa10c49e08a3d246e44c2010ca3f037a16840108a270fe201bc12f894504aa28d452187590d4a0ba403680ab26da4dec8c291a9072228ec2fe866f0c0217fc3bd87770efa06240c28c5904260d943a3879b0e3e1dac36a80cd086228f451983b30c2e092c26782830a8a14bc183425f9482290c51f81bd0042289c3f88f4d05d219ca055c021144e0ba451f81bd0d522212010ca3f0fe2008451a8a3f037a097c52186a526f61dec3be879b0daa4f14518876d128a02ac517425f94861ac41ab8a3f037a168441387ef28620b845188885128a1db451d828921ba4cf430886d906c60982010ca3f0fe2290c16c8a3f0d5a06f429e935d0ef6008451d87e906be1684308826306ca097a010c53d0ef64d7435681bd021a180c010425585c609523f9c6df021a4852354c7f1147d16864e78a3f128a1aa42d08a408d531aa40578595121102ae05591888b4328fc05785a1146e290c4a286a500d6485a3f8c42512891fbe17589cf286228c23f5c6a50d3e2cc23f4c1af14611f963f286a927ad1f9655886a315651f5e23a92628f7f45142b147b3805a0ad460345c991fa17242b186e5289d1ec67e082b51e6d1e8e81682b51ec11e867e08f371f8e3f2423282b48f3b3f8415a8f448f33411c8244785866a20622e9c07b101d142698a93711fca154c954449d88b230fa127c6030726093a04dc5bd0b8212041ec85d306b62ccc4fe849d1a1d01e611487850cbe026c05785ad0a1201e204dc2290caa1e140e786070c9a1e642bb81cf243a503c00a809b08251e6605a8c988f0b15dc28a92ce8eff141c0bd458d8b1a024a1ccc399096d03960ce80e48ef328944ab8a771cda386a3acc9cf147e28c4521806b24551c8e00d8ae28e4301740b147158d4a1aa45964707947e27b45948b3715b9181e32d864f0c0d13a658f84e916551bbe192832b15c91bb642c86ec8947128c1d146e79a7611ac62246cd874e3452349c3ad201d1a1e588918115e519e637284b88cb3210413c82931c51195e9328fe48af738343ba8e4889b715ec26d46518d0a19ec40945c5a46e10721e1c3c30b8918c61e186310372268a072c1a301ca1bc2325c1b10ef1190654e8a8d04a6256a31ec2b106c9102687082b1081118c61e185c5140d18965418a8509c22a2a30fca3f16560ca4574461d815e27449e4460f83b647aa2f5c5eb12fd181e2c386f68bef02bc9e4835d034d17ce43889de8bd747ec59645c583821bba0c3c1870b89179623284591fe9072e5678a2f157a072c56445e395e64d745884451a0823f147438f61207a114482545a79caa389c1408dfa8b3714342888513172d081627b91e28407080c10287ee8af30f842abc58f012504060208100879b06e4064427d90aa09f41e6454d9fe6117c7fd40ff81fe)) (q (ReplayFast.packedGroup 6 0x22044bd8b050d3606cc322851d038e237c3d780d501821d1c8ab83b10766008c1ca86be801301842de85c30b820064004800d002a00742c7858b0902054c88d805d24e60fbc1eb80a90142013c037825503f9028600a800d0afe4c5c0cb87c4813705ec027828700dd017600c80610b8216f40048015001a00742e18153090207c402e858f2236436c1ec80a106c6013c13d82b501a1017600c85c3003a005400685bd02a6162c2c785c306b20d5c5778347009e34ba004c061098a12042c5805d0b1e16f42e0809b049e0024374834d0fb20d741ac8be118d632dc1318cd0849f15842c7805d0902026c03084c300c2122c051858b0b0616f42e185c100321b940d682b70596093a04dc58b0b0601742c785610b7a170c030801908e20f5c21d8267246e07f40278caf0ea612ac05b809a84cf163c2b083d700320184238843b0b16017420e858f071a0184238858307de170c030801909860acc8cd827d12f501762b08481058e17042de80610b86163c4f1805d06260f5c15d83ef262e0e3424385830032130c3728441035a0acc8c6844b09be170c13382f5809e1af202ec01924e6017407c89050a42130a15dc5bd0b8617040308019195e034c3a993bf094e0e6c1ec819d032a03e493b849a813700642b085430b7a1704030809b012e0fbc15d91cf02e21f0215dc3ef012e00642a184c5057603e40b8409b80c2131404d80190ac2150c2de85c30b8203e417a84410cf20e8418583138dc21ba2185c38d07ae493c2bf42f58986018204dc09b00c2130c00c85610b7a170437281ad05970d141a583570c99026e00c85610a8616f42e0806101360f5416584bb0dca11241ba84d68597170400c85bd0ac2150c03082b701cb1b94261409b803215842a185bd0b82018416380e50916121c1ec809b00121e5a072c2c70ac217042c580190a8616f42e18061049e49cc238838d07ae01bc143804f01a61d4c1b180e4849f00642a184c30dca110424d81ad049e0d8c1e48ffd246e4c5430f855d12f5093e1ad91ff049d0b1e262806085770fbc05186e8856f0f541ba90ea84d7437415b933c83fb36542de85c1003209ac0bc81fc84d736542de85c10f1e07f6847930103fa36547c08281051a0a4c80d904320be0374965830b04d507f66ca83d906c6423c80d82811f01028e020874500bb11d400c81ed0082028c189805d0b0e0acc261405d83da059c0af8019014603e402e8041062612140b591ab068212240fe8492856718fc33c41fd83fa0ef48d182f0856313bc4104255a46e13a210ad375103a158a0fbcfb91faa09dc7df4117a152045a0f6c21903da4ec40f6847904aa00b404b8c0704ba1a540fb8215056200ac13c8d3a8563117c15a421584aa025c603869503ee36ac1408cfe83db025c12a869503ee301c0f6821519d907b60fb82b11b76025c12a825d005a01043d9845708be07b2158c255005a097404b8c0703ee2f842a086ff0e7e01043d9849d08ae11949318daa84bb07c403d853a84ab49cc10c424f86b20d5c577851a84832f840ea835b06ae01ec93982f503f908561408cca83ef35dc10c41eda4c636920e3cb2b104a2c7a0c7c033237d05e612a883c823738cc1408e2081d705e40d4409182360242074c67d0562061a061d375238d01862c785c301d203ac061820b0ac208642e085bd09020d8c1ec806107ae4bcc0e340e981d6030c10582190b8617042de80190902160c1fc860901d20422061c58f031e03ac10c85c30b8216f400c84810b060fe40f68845018612c20f6c18f0b8603ac2b085bd277e32bc2e0821909020f641b181c7809e175a0c7c0eb043216f42e080190ac215d42a183f907b20f5c0c781f107b6200424a8ad7162a0b2c3d1418f81d607c410c85c30b8216f400c818f0b1e12042c183f906c60f6486a87c70576064c8e1820906e61ea40e383d71c89071e2288dd1105d063e2c780190b7a03ac2b084c9043217043c782eb09020d8c30581ad068e20ea087cc6d0601042642284b081d701ec163858f0f9e453c2e183ef1ba20e1c40782c301d644b43f083d712c2258c4b38caf021e1a94127895e81d71f3c8a783ef043217042de91fd101e0064a0c912d0b761e7c3f082f503260acc3bc830f06e103a606183d700c1030e2a993bf0ed212d2030c2190b8639142a985c10b7a006407484e507f20f641b180c300c202d410a86430ae6163c88940c3a4ba39142df87e10a6e030c40583ad0fda0ad2074c5c324ba08649b88e450aa617042de80190b62090407487e10a6e030c3e9823301d609744b587110b0a1bec1ec836303b24032075d3711ba2031c72081d90df21c241ef857a81d309042e085bd0aa6216c2df91c30212081c25784ad056e0af2061c5c10b7a49749b88e450aa641bc0ec86f90e1216c40618dd1118e3ed4119877507be421a061c1d90dfa1c4c10c825d04663ed427283d906c6175a04cc5710e0901de2aa80248097121c26240358ad644b40fe402b806a38a41b2901d0d2607b4015403580560d9401e8035201e001ca21919b003200f40078316806b00ac01e8365203a0e9c8cd901280570d9480e807708ae00ac714838f201e14948108c81074e404a015c365203a1a4c0c78f9900963d540fb8eeb06ca40741eb90170056408c1f68e81018603a2015ceeb07ae405c1bd818f1f32) (ReplayFast.packedGroup 6 0xf841eb87cf000e3c0477f81f107ea02f63338eaa80e70f84780406387ea199a023c04700e6018c78040739dfa0eb46f08071801201ea031c5c3008f3c1476780471e0226bc03183df078239740bd80c500ce164415184050562271a033d3af12f9018e0238f01135e0fd477e8ecf1dfe0fcc20788c71d8e385c3aa870f0e021dd41198ebf00ce018a023cefd1e0a3b3c1f483d3085e39740bd8eff07ea020c023806f029201c41dc84e309ce25ec59380bd0b6a0ad475540719dfe020c76787550da21c040148de100f6019e0f881d91d55011e77f8efd07ea3c1476780931dda3aac041854903fe0a0c0ec82b50df2139c09b402f8f963cfa016c11703ed008e01680090432008c0d2868f0ac6154c9a9402d8432008c0d2868f229e4d4a011c02f0046097c071807106ba0d6494780471a56019c60b802d06ba0d5c12e8c790482152415a82830d1a34bc2c883e50c3213c469b4067808e00b45f08c790b1e07cc15a84570dce16440334047808e1644039404797c207541ac819706ba4aac1208015008e024c903820c81c7097c1178071812e0952011c023005e0d641ae8cb5231e155c6688071199a49f41388cca80e3155c071807102e1038e1ae8359251e3364016817118de07d42a482828047038c107802f032e067c1ae835702e2025c0b9822f00de01c495280232791038e107802f005a0d641ab81ed04ba08bc0718cd118de1fe460782410a9207649cf80810dfe1b3c96e919d19ce05145b383e5084e3372071c35d06ae09049e4407183fa30f2017c14103a600b40d2819706ba0d5c0b8825f025e163c12480930b22098413180e3005e261c15a849b19360f6c1f28b3f0a8a01c42128c88805f05c401683891862117412783e5273e0314017426386ba0d5c30c835b132209240b88097005a0d6434181970bba098c0a2849f0a920ad42f7828307b63622130c25f0b1e1644944802d06b60d741ab82491322024c13182b508ae019a12fc35d06ae4a9400493c883a7050461e81d3251233b414b8c6e83a7332c13f8c6e828309841ae8197034a04bc65a81ed181e00b4637854904ba00cc0e986ff0d9e05040a2824124fa332c1ac8357068a0d2412f82730126197c3d0426184c20906004824100c1098634183570d1e1a242fb809306b60d5c1ae89910796097493e802d17c207541068263056a115c130426397c231cc14e8c7684bf0d641ab866284ab07b40b8407386b2065c0cf835702e601ca127cc3b052e3322118c2890d0d0876378840c842311ec93441fd82963342028c1ed00a103a634580e883d318341cc41d7878618c20e3c1b70c9506b6344845482db07c4429416585ba132a0acc19523061bc2053c4ff014e159a0a9cacb2519053e0a782851d12052c77c412f8aee08a432a821c821f1ac429a40d58aa6034e004856881a3141c85240bb85de0742050c3ef012502662d4916c80b305dc1f88730808f0f2c049836a807747ac2af92248073034c78680bb007637a402380d30072024c0508ebb1e1a3c841d48f11274e083424b83e5089e0ad201cc0d11e3600ec01c8edd008e158c2aa820d013100e60508edd008e00e44c28059265d028675d8edd0402028201cc0d31e1a3aec01c854903e2074c37c8743008e034478d83e91cc60ad41f283d31e463c54041828309ce0ee41fa842e81a70f8478d80d1807637a402385630aa60eac78840a9a88a26ba023cedd008e07c401d8de903f644b47604047808e398c1f78f0d0152170c78d40478b1e025c02385c31dba3c6c062895681773c6c054c3ad014337a401dcebb00f60284786803b1e3602a49a383a71e2102a60508f0d1dba082476085410df21c248f580a91cc6231c76482330eea0f7c78a40a984120fd40508f0d1dba3b042a086ff0e7e07c401d8f1b0cce3c541d38c3f1e423c4464083db089d028601d8f1b000e1f3c1fa81f11d763b741f783d703d2398a01dc03b07c23c3201dc5c300f607c4104820b1d763b747608efb0a821be4381803b1e2237740ac8231053609a201dc07b1d763b741048ec10a821bfc39f86cf0df21d0c2a4803900ae075c9a3803b1e2a0fd47318083264e0ee404f84e707ca3c8a02ec2730055002602383f10011011e03080092686008a017cc55052e366a011c00900c20fac2e183db0b1e008c0058047262a0824261933d005e0d5c01680d322364da43668d1a805f008c00c85c10ac216f424080610012130c30481ad07b20d8c01780a10b5e0592017c0610046002c017911b0012170424085bd07d6011c98a8363041200342c5858f0ac2006402e8bd3243a0c6c12f80a18b8212042de83d906c6055a02ec58b0b1e06540d180bb06e610cc121866102da043a017c0090b8212042de83d907d6008c023931506c6160c00c858b0b1e0f6c2b085c30a2a1d4c0ce819506360dcc1a381568047120400483db0b7a170c2e0801900461d4c069819d03461b1437840238902162c2c7800900c20fac2e181f1004601240178be118d605c40278c8919ba084465d402f8b82170c2de858f09020f641b182f4804707c400c8023004e112c261402387d6131427b8505009e00bc23783770906115c26e821700de1f9c22b807f00462cc45958981164a293c8ae877b01821d1c1d982b521b637e2011c5c700462c7c87c8b22804704bc3108c5d1652)))) (q (q (ReplayFast.packedGroup 6 0x32401b8c05000a4a742538c1d091609a417f83a9179d03261e982fa810f001401b8c050916143c61182670e721d7c6479219182500de17d80050a26143c04384570192306c01b83d3183e309c2398c2328561d8c360874f0e7a0edc293838a81930f8417d408785f600140bc819680e71dcc39e8262809b144c28889948093020c289850f0ede08ca002c20f000a0d9c03981cf03b208ac60d8087189a0f946aa875d0ea21d3436086bb0092353422d8c66809303246a0804925520d9a024c5130a22152c1cb8049009a481c5f340c988ea12f2002c1d9039e07f40398545000a073422b845f08ca03241308da701be09946b99197094e14cc29f83a301b21e9a132c3a926462fe2064c08701920f941c240c98a26143c0e7800501060ee43aa86d100e615140e6845f006607641f2829f06de07e493f8355028a0bfa002c1d9039e021c064822b00e60bec602800508ca0f9461540058a1a001461584851621001617d85130a1e144428682670e721cf435c87430ebe1dcc1dc83b718ce13cc002852b184618ec1cb8265183907660e7820f045601cc0ec8d510a8a50a40e68c2684cf30fc60441d987ca08e20e7c087041e07f4064822b00e6307c1688d4518a6073c1f28d84839f143c28684cd08ca1ce439e875f0ee6319c27a8d7f028a07646af83a917d60bfc0e741d983b2119426687390ebe319c6bf863b05a23604132d197094e14cc1ce8538810f01cc11580c903fa083c04342338a1e1434a174087846609ec1328c1b183e170c1f290d918561ce439e87430ee6021c1338c0d0c764b3a132c27b0a1e14341398d4507ca43646c282650e7909ee235846907ca3552139c2730a8a0732139c50f0a1a0f943ae934f1aa909960a6933084670bec16883670a8a11ac0e6420f83fa08ac03983e105f60b4410783eb065d083e287850d0eba1d443608773041e0e14234942e841f497c23e845718ce0a7a0fec0c9045601cc1e982fb03fa0f5c1b341fd8aea143c286820f0b260f6c0308009065e07f426684650e721cf43af877318ce13d414f814d09a20e1423a8b0e841f18ec0ec83db065d0766287850d099a119439d40c9845601cc13280c907c20bec1eb82d103b207fe1aa81f981061d74869802883b3143c286838f07d6115c3ae832f0ea21b043b98c6709ea0a7c0a6847d07090326132820f0aae03241b3831f03b2163c0f881f9212a0c8a0ecc2b505f907363ae874b264d0326064855704ca01cc0e68d1307a635143ae82730ea907360648557041e09940e68072839f1514019838b0e721d0c3ae8d80839b151401983d307161ce43a1875d1a3200cc2a283d307161ce43a087430e021d740ff8c86819308ac60d85c3019215d42bb8613183e30340f8808703b21d52064c22b041e170c60d80c9274e07c40e740c98456099410781cd1836155c06441d98e02076460440c9983a170c60a805b0cee060c0c6866d0a22143413d8233176e16cc1d487910dae03244de42338b86143c28682331436158c5df855505aa245a13dc05b0cee060c0c6866d0a1a2ec41d485b30f221b5c06489b684671b9421f84b9033613ea0e7c2b5181107360e781cd060630341198c0a84e300240fe420f84ca08ac039820f06ce0f94115807304ca083c60d84571aaa11a422d8c4d04e23532139c70118fe07fe2a381ff265109c606f836707a63514041875d0eaa1b44014932317cd083e232845f041e09846d8832f1856369c01983d31b0a09c46628229192e0a4c69c42718a26020470b87550da249fc014814505fe2fe2107c20f04e609c41f2829305f909ce11483e50629083e235820f04e20f941c293b1047109c61f28352841f083c18e822e84cb01cc1b78c710af20a34667422b80e608ac13242698a1e14342808baa84cf143c28684f284cb0fa41ef83f107de0c541688367065e021c23287430e72098e61f82fc84c311942358c6084570fa4463822b0a26143c1ef840f16062b2c1f8916480e709940398c0107c2356c2e183a927c235e2039c26507c2356c1308c9d04c6362c1f283e91b7a30bc3ae87430e722f3424e80731b5a4a146db426387a60992130cd7904ca144c28883e907a630bc6c5875d0e9a1aec2e18381132a32ca12fd33b0b720b3a12ec06b03721dec3be86df0daa47a212ac32b00dd05e632f801f02f1093e05782452791061e39b818684931cac124803904fe00aa124c2810f2506d603781b5036625c2011c023082d090601185cc8123008c0484179804605e210cc02306d1062e011818a83fb008c3e14109804604220fbc0230c0d07d6011874883db008c40b41eb804610820e9c0230ca106ee01185188357008c32641a7804612920d2c0230f1d067e01187a48333008c3404197804612fa02fc02300bd05ce01184a082e3008c21c4089804602220adc02307b1052601183ae8283008c1a14137804606ea097c0230355048601181a6822f008c0cc40e3888648ec21e8baf09de2eaa039c46700e503164288963084e2ac205ec3c11931026e01186b30b4643245a080b103d5026607684ef0662048431980c502b501ce2328038808f0f94023807300463b3c02383ef1cba038c6f0801f082a026c1fa83d71dfe026404180290d921d0c1dd83b90ada31f42a185d50bb206ec2b281f10179026e20a83790135038e1f78e5d1d9e) (q (ReplayFast.packedGroup 6 0x1fc00e880f25760b944258457009a1ee473a818f1f81021e04792d880f343ec17b40738b2201e40b180af21f64cbc039833b0032021c0fa8172810f43ec2c882e505ee092203cd0fb05ee04f2039c5910266016e87d804d8b164cba011c64f004501261e386e480871a9449881bd02160b54302804300921dec28f84dd009a260487d806f01da048c95086db0bc21c6428b93a92699013628f84dd053618cc270806f12f21e144c1896e80931a940de81ae808725c402489810d4a06f40d7872f0ef6439c29e858b00850126302815c808f02940274043a7920d3c0669266806f028c080403382b6150a001c0030027154c002c0d30ac5000e0018c830006004c11d8037000635bc002803314ae35a2019c0031ade08ec00983e31a82001424e87390ebe00cc0648c5119f2122c90c403787ce35ca001c00300260fa411c4003808e00140018a57053d000e0098003006e0f8c11c40378026000c0218bff0009000e00180051aa20124626848b006d0126024800328561d8435d804d194e4fd4689828b18fd012622b8037800613146a840038026000c22c803704720f9c6d840378006116423083a90092004c01b800f00b50126009835507ce2fe201bc38507ce3182001c0030e721ae43af83a9009a50ac01b40038a1e14440248437086a000c294838a80b70c1c00240498ec21aec1d4804d009200de01b804d000a016c9228d771871016e1d481d917a101263b086bb009a0ea40248bd727ea2f8c1458bd480931d8435d804d008e4914191404787d2004a01bcbf5248a32aa019c4612855004e03983e5008e14342878013006629a403985131732035c01b89bf163e10b45de80cf070e01e42228591045210f46748cc51b0a094c38540478026143c2868037006629a402380ef1435011e01b80130a1e143406b807307a2033c1c3803314d201e42228513173210b422b800518c2069c071403781ae004c287850d00e6144c5cc89bf0306063433b866d085a2ef42cf82b5019e30cc287850d0066004c53480370296053403980050ce219b41f280471a721e2c32f87870c8a2f02023c50f0a1a004c2898b9900e6016c33b866d085a16cc5de4013802613f427b81488027004c03985130a1a10b42c78b04802700cc03980050a22143421783c1002601bc58c81d300f2134c02385d1087e1d9a009c073085e006406b8387078216442ab8005010e115c1fd8049002607c403d8076810f17e493a85cf09a5012606780d7006e0ad406c8c32808f033c03980d7070e00dc6968047088a012469c4079819e00dc0a5815118c100ce0678073006e035c019850d028a037c21683d307ca05ec03c819b027605d40e29151010e2cfc66d419b819e01cc1f2817b063a037c216805b0cee143c2868bbd137e1fdc5c18815163d052603981970009037e06f850f0a1a144c5cc813b019e01cc00285e10cea060c1e8817b02ea0c7450681c516ee2e7c1738c1081bf143c2868513173204ec2cd80050a0213fc26a843f24e9033e0fc8005019e174406f862b039e194c2c3801f0292150a067c0cf01be066c00281fd1a4a134c2e785f883fb037c27e81f9800a066c0cb80728337037c067807301ae0e1c002805b0cee1444286849108fe122c8b28d2509a6135442186850cf606440cd90ef0b36299c5dc8b71085a0ca44de8bb703a61fdc2ab8b8081bf143c2868511176a001422980cf006e076486a8d811b421d9406f41d99aee001206fcd030eba1c3406440cf81be143428980cf16ba144c2868a0d01ce14342898b9f000a17840c1866d2691033e0ec8005019e35dc8fe40cf83b2037c06787cc839b463462c40df83b201cc002850f0a1a100406f83c108a631645b240df800a037c1e0845281bf01cc20080df03b2039c0fc81cd098907e600285e10a1e060c336850d096212cc342819b09ae07e20e6c0df01ce01cc00285e10a1e060c336850d08fe122c0ec90d5039a100425884b30d0a066c26b8b6503f32efc9a48a1a839b01cc21781cd03b30f7486841cd80320014245847f01be01cc289850f0a1a10b45cc83c7077e154c08440df87a201ca067c07307a2033c90c8004819f001496687650a1e1444286847f03b101ce00281cd070a01cc24880cf24320c82067c073000a07341c2898b06a609e417e4073839a0e1406b80050a1e144428680df00e60d4c32f81cf05fa0a7c61f87390ebe10d421b8c8f0b8e033c19085f90eca4b040ecc48b21aa49245da407381be0cbc06b80370a1e14340a88072839f11fc2e8876681bf0cbc06b8459053e08e40e68385000a17448cb823b08ae037c1d4932306a9073600281cd053e17440e78477253d073e01b80d70a1e14341978467029a01ce03984f4839b00dc06b846128561d8c3a787710a1e14343ae82d107b650bc19740d9992e012464340d781ae0f5c06b803701b20f8416840d9800a498406c83e1070903661f0836f01b20e3c0ff40d9800a115c2468049065d035e06b80d9194e00dc1b38d450eba1d3435d85c3009a4f846a040d9806e335c1b380d71a8a07e42b78be681af0f4c1b340878eba434c93f4037800a00dc602808724c2306a064c5cb01ae09ba043cc27006e3014002808701921974324865f0ca630ac00f845918464a742e884a902920902043c087019300dc60280050916065c17d4087810e) (ReplayFast.packedGroup 6 0x18c033404f809e07c43e740679dea0f941f483d31de63aa472d8eef0a920ad414184570d22053c32f819680c73bbc02cc3a70065013e1f083ef07ae3bd472d8ef3000e018c754403b9dde0ea4019c0131de100969b9802500762a1c4e98957037200cc0378015017e468c545831d151217a454285e715b629fc31280a514fa107c9454033804a274c0768957150a2a2416f8874804b00cc2b5803b015e009459982f3009e18f40a3404f804a02bc01d86b3234206441808b3305e610240ca90b300f617142fa804f0fc20ab441d404f80de02bc26186110242013c18882ad048a1ed49f290f301da019a027c15721e60f22012c03b0d6642cc03d80af066e013c179802527fa20a40d282a900fd013e01d807b0d6602bc0278373101e064c396848f0241013e01d8337011900ce019806f0ad600ec3de82f3002a022a019c0330ad6025c0368a2500b2051404b824b00d2013c04a8b05015a01da04ac077031202b458482e9244d01de1e686d30dbe0592036c9f112624f940d989ed0d4a01dc4f280ad083e16ac3be8a25279d00ce01989f1126227844f693e50d4a01dc4f285ab0ef61ddc3a3876b13da24c44f88a2500da049c2db839113be27a48fe8c5915e210c44f584e30cd101de403839100d900ce0678033028a01641258069885a47942c581ca80b325fc4bd82e900d100ce00c80cf00b20ba4019897b00d303f42c58980806701a403b803b0d6601ec179941901a2130c56a84c5049602bc04a8503042600cc8be87b51592138c5634033898a5064179807b015e15548c682ad00660ef40bf40d1815e08fc2aa82ad0066169a04ac2a705e601ec0a280af069617d404a823f1d1e0ab432c4095854e50641798145098a130c56a81210c7213dc9e08af11b8207342a983a480ef01ec012880f231a130c03d8025015e0ed403b88292832025202cc03b038e01ec057897f15da2ca45848069015a107c02c85c304050166096835105860164085810d15c22c7430880fd064a049459886dd042618a40a18b22819f27bc4be91f90e0a0ba403480cf23ca2c9c1a7818080b3016496b40cfa3f210540c08b26807700ec2e1932e80774a942b4803b009e01ec51282e505ee38b2066c29303cd026e04d87ac80cf019c6eb81f31bb1023e04783ad0619032699e81e304d502fe00482c30f7a0b5a051c2cd218649e204fc1b105c24f5204ac21f0445010e021896c8123197c975408fa0e241ac1d58e4281130b0c0eb91d6810f00f49038081843203ea03fc2c901d6092203cc04103c2046486e808903a101ce0048cb1262a0b8a033c20103f63a8202dcaf515f22bf44b8872515f500560bc80148007000c05f405980061b0a00ac591002900de0e88110802b005401b819e802b016487d8037279200541824037801200da02cc507002a00dc2c880590cfe168c033805b238a076c96c800d054a083202dc059002a164405785ad0b4643ec2ca81d7085e26bc12f8fc280b3164402d858b00b1019e31692e680b7141c00a8037238e076c0aa833b0cc1016687d89fd00b20cec00a8591006e006432d864f035619840ee858701ca062c403842f00b501662c880370ac614cc0ef8299048e2d6402c405ba082014e0338425084e2c9a00ac05300b600543bf405b8b16005401b90fb0002141c02d865b02ee04cc30e82f080b7162c87d8001002a014c0bb86650c5a2b2c127813280a7162c87d8001033d01360299206802b00dc103850700e60b4c026858b002a163402d8037003243ec12393c905e201e4a2393e30d560ef48fe80f9044a18ac8f14079a84e0ef428440738b1600542c6819e809b162c00a858d033e141c02d82d3009a0f4c95c94470825013602d804d0082059c0b8404d8a0e00541f9858b0b1a016c01b81f121f601cc127804d0e2e13143fe40738a0e0b4c2c690fb02a6088490d90a1048d005692f805b07c20f5c2c583eb091200541698753135e017e82e8f7f0526423200ac47d00b6164424483eb0b160fbc1eb83e100be161c01b8019067605a40b0865b0c9e4b648c78117002a47940cc81090122076c15787950bbe0a8202fc0450b2200dc0f8801921f60514127809500f201cc0b481610282009c4d7805f043901ce169842a80b7016c1f5859121f6162c1f790a50676196c03940799fe23cfc73c8fe90a8e0a0a039c3e1008a067400c90c101ee1b8c0ac93c9135e06ec3c4405b8b1a006487d85070b16016c9e486e301720d3c9ef92b9098a212202dc58b0a0e163401b81f1003243ec02d90a5063a196c0398415257214b405b840301f207dc0f6823080e70fcc026834f016e101c9038e1480b7162c283803703e205ac1ef83e9150201341a79447081501367ec8ff11fde119410b403780f243ec2c882e5009a164401b807f0676021c32d807302de016c00c81451f8e3e8c79b8fc91cea0204018858b013e1b443a084cd1f821ccc02280dd03d64b2c11a86f10b3901fe02d80d1006d016e2c8807321f605ac0268304806f01cc2c8807f02ce01ec097805b006e203a02dc07300fe057c0b3811700f6164487d82ed00b6023a03fc07900fd023e1578a250e4d01fe2c890fb05ca43ec2c8807f011e01ec5128e10811f4cbc8a992a480ff164403980190aee01fc316921b0676037418280af02c6061a03fc59100e643ec0a292d900f6))) (q (q (ReplayFast.packedGroup 6 0x18c1f081f127c604cc17783fd243a1e7402887df01c1018e0bc849280af15ac063801b2791014606690a2809b462c061403d80f6478400a920700c608640288057009a00f43eb8019045e15dc33c84c280c70024249403984ee0a3c753402b807200ac13a824880b72acc544806d01022ae4516805b153e163c55a8b8b12cd016e036808100c60ccc036808110ba025454a89670e3a2ad459982c313b62ae434f805a812b0204036919300c502062c88a8880b7016c923406d95120294551806d0102005404a9180814b020403680170af22fca036c06d04ae1fec00a8ab923262a7c91f867f17e602040f283831556191c09a4095812a2a8a036c5a51546020400a8ab900da0cb48c04095865a2ae2040c42512cd01b65598967004a1694551801515721a8491e87830e6a46c44ed406393b62ae45518a2d0d42217409c405b93b603b451640478552008405d400d8e522762005c00d004a4f2400581db008d002e057800b0bb6037414c40478b0e00549e48025015e002c00f804725b60a640ef85f105e23ff2023c015036a01bc9e480af0016039c0818d1727be036c14c911f03aa1bbc9b48bf1018208f2020c425170d00ee2178080804300ec010403f8e6600fc40f8f44807701142ab400b808a002c010c03d008a008401a400b8aae002a010c03d00fe0832005c0250012002c9e4803d0042076c01d820c8043002c012800917e202fc065803d05e2016c10681d50209004601d93c8801b106402380ca8017002c012803d019e08340ed8009001a506c008400d819e002c01e8025041a002400686b103b6004617c804700c50036057800b004a00f4067820d03b600241b981930bd60034090861100c60b84052400d8d0a1cb40f582bc801701b4358803d004a033c004804100164434037809d059220dc6e483310529002e020803d019e002c012806d0d321ac40108009002200341a591ff01f217ec04a4021804a002419a806f013a0b246e48295017a0084383406d801600f401280cf041a15540f78009015e0104006837306da438c0ca806f048a03440698309013a0694164806c81a7003496c40d1866e4b62067c0250012033a04ac07d012a0cd401585f3008e260459787231661033e012801b85d60b0c00d40438bd602c49e1804304a62774a188aba815b163c01240ab807e208a052c4c3000d0266212825d2479011e04c85e905c2033c70280a500de02b40688ac107fe1384055897112fa25d44bc804718c902ae067809901a20ffc27082e1158202b4702806f0d3618ec21292471ca202ac9ae85e301ce025c57a8af7287215641a340d1815a02640678e0500de0b8434d831d065a25c49238e5101ce03cc04b943915e502b604c80cf0bd20b84052802501a2010c035800901590346702806f05c20bac068800721c6443426184c50cf60c7498e83ff09c22c82067c09905c217a434d802512f606e4035822d219a2b7458c86110232034c03780cf272e2b240688338819f0094067934a81a725ec035809905c217a434d80ed02510266012809901a6035c570876d0bd5035e14d80bc81a72fc404cc97f01a601bc04c8b2881a725fc012863b16521fac8de923d15c21e0c39a91b115fa034617587bc819f009400480c78586009401d82eb0037014c05880bd0d4600844bd8add003627b2010c043265a18144ef80f5248e2b8c0768020817b25fc5948ae113e21c548de40b1964e01545964089964e25f44f78adf018e200a01dcbf1047a0b0c05f803b083200540378053019603b442f92470f0625c439a832b0111016e05e896c807718ec35a82c300b6009405782f10c3a076c5ee86110162090c090857d0075016e11e85e900b6070c4bb825b1635016e4b881c100b5032e9b189ee818313b428f913726b61dec0c28ad30e360aaa04ec97f126225f44bd809d12d902fe35386a315f502f6569825b15bd008600a8020815b02b437a8b2c815b200c56f80a588464a2a04ad33526a102064d7801680e701cc2b5402f885e0f1420940179fda020400b8ff10422025200bc02f24e6025423a80170982129c70a4095812a02b47f8848b090e3b5c00980a4815b025479f80ad09121f2a056c5e1100a3cfc1468fc30bc21e243c680dd035a03a409b8093033d025604a8f3f0faa02543c48feb012a3fc49398fd908be005c056821703e2032c10140ad9fe249cc7ec845f002e03c49398216812b02546bb8ed6812b3cfc13f92191f75020600b80758026385200bc017012a3b5a00bc03d00ea4a6c2458017007a02043c640a59c2a025679f931505163f0a046c37f0821022e30d846c80e3068498c40079ec2022c717800707c20fa403883d307ca40b43d18e87207a41243cc85490506119c046407183e20c640389094811b11940a880332096073c8124007811638bc04680072059023e1eb8058811b0e1c0099036811701840328a8e80ff15540024077817a10ba036c06d25e2030473f82811ccd01b608d8df080d314c40024067811e2e32031c9ef1262277448689ec80bb46543ee403f851a0172003c019007e003c0034059a6ea45b42b1404f8a9e102a003c7cf000e0024378944480770c44111403380663bd41f0804f0076377a019c0591dde04fc019804f1bbd00ce7548ecd00b23bbc10083d71de6199c1fb8032809f3b34027807b03e2) (ReplayFast.packedGroup 6 0x1142118040800f00049398006801f00f409e40078086106a001c009000600040248009000200142b58027002601a484d800f0aaa013408a82b9000e068c00f80090002007402a83e100450076004837f009d001e00480010042481c01b801d000e02cc017804a800f26bc2178007070e391202ac00906fe3912028c0090ad5011601e804e804b16b405c8044801b003401283cb067a0cfc0be805100aa251c126895080ab1fec02a824d127a38144e14055926638144c440518ff60964125816d13f2381434b400d804a015400483cb001a0cf40284055801200941e5833f066605f402d85e90c82142c54840519452094c4a1404f809e000426d801b012203fa027d3150835010602089a480330064072404b80320c5a022c0090119010e021800980c2163c0008009003601ec012804524e604f2022c009004a011420a8074808b163c00480250b86005a021c9af07ae1054038803580022a3a018c5330aaa4ada003c0070062011493080350912017201ad26100bd001e03f8031006a000493980430f9e012c0038dd1010224ba025d08102d61d5c01c404380ca00041064035806207c43e7912d01e100c67b88001205641bc00d828d20e100a60de93071415008e00b811d13ed007e20a80a8803700cc0258073000200d200ad1c1007500460ef91ea8003005400480150066006c0008011003e014c00b401b8046024c00d4023804626bc00f808e8047000c262801f0036024c2439273004608a426c40238006006c0508093098a0e341eb84710986006416085c88037006c00a401f802a082c1e983e1085e15e400a820700ae47ac00793c9042a004c01381a3016e12dc32b4015802a15ac2e180ad002d00560148415003e26bc00a83d70045007e012801901aa0184896827100a2009c26184c505ee026c187801f07de0f5c0899352805310542ab858f07ae00544d740238aae009400fc56b0b8601ec06a8e14802b4e9c027400f80c2000e007801f002a1644001803b00460f5c1f080588047003c00f80150b22000c01d801900460f941ed93e300261a72011c01f02f2003c00f80150b22000c01d86b1033e0554169837100aa084c0c9853303d2089403e87e280070094063800300de0bac9e1809d0852010a00fc56b003e003c035855707ae02842bc82c303e200cc02c89af1efe421c74d812b211a020c01880290a8e4e7200fc00f00d6155c1eb857900b200ea007c00f0b16506c3588022801f001400f800f00c24f4200fc1c90ba5003e00f858f27c601b40198333001e0194136802a803f16242c7806d003e0dac0c9803304124f8c415837c80db01dc03680792836124a03cc06d033d01de2c793e680d701842494033801205e43df400d801a01ac55489d901e62594558869f0fea491a006c06b156e005403e89d9155228ac077805b0fea00cc1618ab7002a28ac0358aa915622764352800d229501ae4ec8ab100ee2adc035805b00f20b844ec407980f201dc55b802515621a7c4b2809913b101e64ec8a2b00f2016c5508ab100ee2adc19680c526d501e60e280790c6e2a7203cc05b00ee2adc2f48ab112ca0704311832723ee13840538aae80ef27642818ab100b61f944b2800d247a1dec36f8a870fea39440929247012e28ac073855a80d7381402d405180ee004c0048051262a009403583ef1c2901ae009800900a2009498a806b00de28947098dc50296376c9398e1480d700240354077a62a00240128a251c3501ae8d182f680cb003c0434055803e189a024c9fd000d009e2a8800480072c9c4f7800315f60b6403540038092000c0378015165e01540128019221a07148718b2d063a0cd433e867b07fe2bac270898316422b7c9c58205088e04548c180268093000c0378015165e0094161806b15f60bac59680b10bd20222001c97d13de019403b84e3164200642778b2f015e084c02a804916360434076807909ba06dc596871505c24a8c00185e10a2e2baa03cc07709c62c842778b2f00aa0094057831d00f22bec596808b28364ee427c82eb0bc2022203bc07700f22bec0db8145004a2cb438a821b0ef6025417581af15bd025618e941b06622cba045c2e1165901e61b0806a80ef01dc0c28145165a047c10d4077828a2cb410d877b0dbe027a032c07715f5015658980a5004a2cb438a80550586025457d82eb13de2b7c2f680f3046d01564be8b13165a02944f781bd0a3e1dec36f805501562b7a02acb13165a02944f781bd0a3e1dec3cd86df00aa02d457d8715004a0b842f687b701e62b34375808b000e185408380331636019488681c5276217f415f80791c6102ae128943080ab2cb44be8025084a01dc57d876d00a901de59693b300d70d7c04a80a5162601ac03784e3164202d406380ab00ee15645b3935c816b0d7c9e4406b802a2cbc2708b21279200545978025018e02ac4be8077037e2b7c4f7806b280101de0558b1b016a01dc8b3903307262c1a055c41522ce0d3a052c4ed09d602940374095a6b6025499c40a5802a2cba04ad35b002a095201cc82301564dda015c24900560a3401c408185c2016a036c009101d018e37982c505b62daa02bc0510b86067a028d31500a2002402b80510012009498a8d77144a37b470982911bb5015e0128a251bda387c1498e1280a3015c9cc8571092600542b583e5288e)) (q (ReplayFast.packedGroup 4 0x140138013213600cc2aa8007007602340d182bf06f9001e00080030012067ca0d80130016001c029842f009e00d2003c003015e00240008025011a043c9e440038006006c004800d07a610bc0008007000600140138a8f042a00f40ca81a306d60ccc018802a801b0034000800717e6000401c8047083500360038011066608a40078001000600244d79151001a39c49f3803d00561eac0018009135e162426180190026089a008c001000e2fcc0d48021079d003e0038001001e04f4182803f066647fa007c001000e000c317800117e6011c09e4007800600240008051000e16440088017002a20cc31792eb001d0056000801509324bac3ed401580120004007c00f27cd004600480070b221ad401d80510002004400a91510b5a183c0b98229034a00b2008c00926ea00242c886b500a2000c0d280110002032426140118012001c1f083e5082a01440f88011003a0b3c99d80a30052166200ec0010f41004600383e10b2201440f88001002217b42f480630f610046003800113fa3f22003c051000600240008007082a164435a8011141239c459f86190986075c0648085132100460048007085e004c012400780a2001c00180090002001400889af008a4f9a003c0090b221ad40018a091ce22cfc30c81a50bd204c4009800700ce) (ReplayFast.packedGroup 0 0x60024249805100060024000819f27c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25444 : (runProg 6 (evenMask 217) (s25444,get4 s25444 0) p25444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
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
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h22 h26 h36 h44 h72 h76 h82 h88 h90 h100 h102 h112 h116 h118 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u116 (R u113 Z2568 113) 116) 118)
  have u52 := (R u116 Z2647 116)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25444 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4062 u76 76),Z7577,(R u1 Z4 1)⟩,⟨Z982,(R Z4988 u76 76),Z982,Z982⟩,⟨Z2004,Z6027,Z2004,Z2004⟩,⟨(R u63 Z3023 63),(R Z6765 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4297 u22 22) u112 112),Z7781,(R u1 Z200 1)⟩,⟨(R u26 Z1297 26),(R Z5202 u22 22),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2173,(R Z6198 u82 82),Z2173,Z2173⟩,⟨(R u127 Z3251 127),Z6970,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4640,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1469,(R Z5390 u22 22),Z1469,Z1469⟩,⟨Z2384,(R Z6430 u44 44),Z2384,Z2384⟩,⟨Z3496,Z7121,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4798 u22 22) u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5739 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 Z2781 118),(R Z6611 u44 44),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3763,(R Z7274 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4118 u76 76),(R Z7626 u44 44),(R u65 Z30 65)⟩,⟨Z1072,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1072,Z1072⟩,⟨Z2040,Z6075,Z2040,Z2040⟩,⟨(R u63 Z3127 63),Z6806,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4354 u112 112),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1356,Z5265,Z1356,Z1356⟩,⟨Z2203,Z6242,Z2203,Z2203⟩,⟨(R u63 Z3268 63),(R Z7037 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4722 u124 124),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1503,(R Z5409 u22 22),Z1503,Z1503⟩,⟨Z2478,(R Z6474 u44 44),Z2478,Z2478⟩,⟨Z3591,(R Z7166 u44 44),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z750 79),(R Z4852 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1814 u100 100),(R Z5834 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2840 127),(R Z6655 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3863,(R Z7378 u44 44),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4176 u112 112),(R Z7668 u44 44),(R u65 Z66 65)⟩,⟨(R Z1176 u88 88),(R Z5085 u22 22),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2112,Z6120,Z2112,Z2112⟩,⟨(R Z3199 u54 54),(R Z6843 u44 44),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z365,(R Z4464 u124 124),Z365,Z365⟩,⟨Z1393,(R Z5319 u22 22),Z1393,Z1393⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z6331 u44 44),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3324,Z7067,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4750 u72 72) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1542,Z5461,Z1542,Z1542⟩,⟨(R u113 Z2539 113),Z6535,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3641,(R (R (R Z7210 u44 44) u82 82) u88 88),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z767 15),(R Z4897 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1899 102),(R Z5865 u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u118 (R u116 Z2896 116) 118),Z6713,(R u118 (R u116 Z2896 116) 118),(R u118 (R u116 Z2896 116) 118)⟩,⟨(R (R Z3974 u72 72) u76 76),(R Z7502 u88 88),(R (R Z3974 u72 72) u76 76),(R (R Z3974 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4248 u124 124),Z7717,(R u65 Z130 65)⟩,⟨(R u26 Z1236 26),Z5173,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2145,Z6155,Z2145,Z2145⟩,⟨Z3222,(R Z6896 u44 44),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z449 65),Z4512,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1410 26),(R (R Z5350 u22 22) u124 124),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2351,(R (R Z6382 u44 44) u88 88),Z2351,Z2351⟩,⟨Z3437,Z7096,Z3437,Z3437⟩⟩,⟨⟨Z703,(R Z4778 u72 72),Z703,Z703⟩,⟨Z1617,Z5640,Z1617,Z1617⟩,⟨(R u116 Z2680 116),Z6572,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3699,(R (R Z7233 u44 44) u82 82),Z3699,Z3699⟩⟩,⟨⟨Z951,(R (R Z4940 u22 22) u76 76),Z951,Z951⟩,⟨(R u118 (R u102 Z1962 102) 118),Z5982,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨Z2965,Z6737,Z2965,Z2965⟩,⟨(R Z4020 u72 72),(R Z7530 u88 88),(R Z4020 u72 72),(R Z4020 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4076 u76 76),Z7587,(R u1 Z18 1)⟩,⟨(R u116 Z1006 116),(R Z5009 u76 76),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2022,(R Z6035 u82 82),Z2022,Z2022⟩,⟨(R u127 Z3056 127),Z6775,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4304 u22 22),(R Z7811 u44 44),(R u65 Z221 65)⟩,⟨(R u26 Z1301 26),(R (R Z5206 u22 22) u124 124),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2177,(R Z6206 u82 82),Z2177,Z2177⟩,⟨(R u127 Z3256 127),Z6978,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4678 u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1478,(R (R Z5395 u22 22) u124 124),Z1478,Z1478⟩,⟨(R Z2397 u112 112),Z6436,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3517,Z7131,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4809 u72 72) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1726 36),(R (R Z5748 u112 112) u124 124),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u118 (R u102 Z2789 102) 118),Z6626,(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩,⟨Z3826,(R (R Z7286 u44 44) u82 82),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4128 u22 22),Z7642,(R u1 Z36 1)⟩,⟨(R u118 Z1111 118),Z5058,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2050,(R Z6084 u44 44),Z2050,Z2050⟩,⟨(R u127 Z3152 127),Z6817,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4362 u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1364,Z5295,Z1364,Z1364⟩,⟨Z2218,Z6267,Z2218,Z2218⟩,⟨(R u63 Z3272 63),(R Z7041 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4730 u124 124),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1510,(R (R (R Z5413 u22 22) u112 112) u124 124),Z1510,Z1510⟩,⟨(R u49 Z2511 49),Z6495,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3613,(R Z7177 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z754 79),(R Z4858 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1822 36),Z5842,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2849 127),Z6660,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3873,(R Z7407 u88 88),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z88,(R Z4184 u124 124),(R Z7678 u44 44),Z88⟩,⟨Z1187,Z5099,Z1187,Z1187⟩,⟨Z2121,Z6128,Z2121,Z2121⟩,⟨(R u118 Z3208 118),(R Z6858 u44 44),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z375,Z4472,Z375,Z375⟩,⟨(R u26 Z1397 26),(R (R Z5323 u22 22) u112 112),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2300,Z6346,Z2300,Z2300⟩,⟨Z3372,Z7081,Z3372,Z3372⟩⟩,⟨⟨Z686,(R Z4755 u72 72),Z686,Z686⟩,⟨(R Z1549 u90 90),Z5491,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2551 49),Z6543,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3656,(R Z7216 u82 82),Z3656,Z3656⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4901 u72 72) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1906 102),(R Z5872 u124 124),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2920 49),Z6719,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨(R Z3982 u72 72),(R Z7511 u88 88),(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩⟩,⟨⟨⟨Z158,(R Z4262 u22 22),(R Z7736 u44 44),Z158⟩,⟨(R Z1283 u90 90),(R Z5183 u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2155,Z6168,Z2155,Z2155⟩,⟨(R u63 Z3233 63),(R Z6910 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u26 Z462 26),Z4532,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1414,(R (R Z5359 u22 22) u112 112),Z1414,Z1414⟩,⟨Z2358,(R Z6387 u88 88),Z2358,Z2358⟩,⟨Z3454,Z7101,Z3454,Z3454⟩⟩,⟨⟨Z709,(R Z4783 u72 72),Z709,Z709⟩,⟨Z1645,(R Z5650 u124 124),Z1645,Z1645⟩,⟨(R (R u116 (R (R Z2697 u100 100) u114 114) 116) u124 124),Z6579,(R (R u116 (R (R Z2697 u100 100) u114 114) 116) u124 124),(R (R u116 (R (R Z2697 u100 100) u114 114) 116) u124 124)⟩,⟨Z3719,(R (R Z7243 u44 44) u82 82),Z3719,Z3719⟩⟩,⟨⟨Z965,(R (R Z4946 u22 22) u76 76),Z965,Z965⟩,⟨(R u118 (R u102 Z1966 102) 118),Z5994,(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨(R u26 Z2978 26),Z6747,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨(R Z4032 u72 72),(R Z7539 u88 88),(R Z4032 u72 72),(R Z4032 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4098 u76 76),Z7601,(R u65 Z22 65)⟩,⟨(R Z1046 u22 22),(R Z5037 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2028,Z6050,Z2028,Z2028⟩,⟨(R u127 Z3063 127),(R Z6794 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4312 u22 22),(R Z7833 u44 44),(R u65 Z237 65)⟩,⟨(R u26 Z1305 26),(R Z5218 u112 112),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2181,(R (R Z6214 u44 44) u82 82),Z2181,Z2181⟩,⟨(R u127 Z3260 127),Z6991,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4698,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,(R (R Z5399 u22 22) u112 112),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6454,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3546,Z7144,Z3546,Z3546⟩⟩,⟨⟨(R u79 Z742 79),(R Z4827 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,Z5818,Z1765,Z1765⟩,⟨(R u118 (R u102 Z2799 102) 118),(R Z6635 u44 44),(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,⟨Z3831,(R Z7313 u88 88),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4140,Z7651,(R u1 Z41 1)⟩,⟨Z1129,(R Z5075 u22 22),Z1129,Z1129⟩,⟨Z2083,(R Z6102 u82 82),Z2083,Z2083⟩,⟨(R u127 Z3163 127),Z6825,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4426,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1371,(R Z5307 u112 112),Z1371,Z1371⟩,⟨Z2236,Z6290,Z2236,Z2236⟩,⟨(R u127 Z3294 127),(R Z7045 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4735 u22 22) u72 72) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1519 26),(R (R Z5417 u22 22) u124 124),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2530 113),Z6507,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3617,(R Z7191 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4881 u72 72) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z5847 u112 112),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨Z2859,(R Z6675 u44 44),Z2859,Z2859⟩,⟨Z3878,Z7452,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4192 u22 22),Z7690,(R u65 Z115 65)⟩,⟨Z1191,(R Z5134 u112 112),Z1191,Z1191⟩,⟨Z2133,Z6135,Z2133,Z2133⟩,⟨Z3213,Z6868,Z3213,Z3213⟩⟩,⟨⟨(R u1 Z411 1),Z4496,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1402,(R Z5340 u22 22),Z1402,Z1402⟩,⟨Z2338,(R Z6358 u88 88),Z2338,Z2338⟩,⟨Z3380,(R Z7085 u88 88),Z3380,Z3380⟩⟩,⟨⟨Z691,(R Z4765 u72 72),Z691,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5506 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6551 u44 44),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3666,(R (R Z7222 u44 44) u82 82),Z3666,Z3666⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4919 u76 76) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1952 102),Z5959,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u113 Z2946 113),(R Z6726 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨(R Z3990 u72 72),(R (R Z7517 u44 44) u88 88),(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩,⟨⟨⟨Z162,(R Z4269 u22 22),Z7753,Z162⟩,⟨(R u26 Z1289 26),(R Z5189 u112 112),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2164,(R (R Z6179 u82 82) u88 88),Z2164,Z2164⟩,⟨(R u63 Z3239 63),(R Z6941 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u26 Z473 26),Z4544,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5365 u22 22),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2367,Z6406,Z2367,Z2367⟩,⟨Z3462,Z7109,Z3462,Z3462⟩⟩,⟨⟨Z717,(R (R Z4788 u22 22) u72 72),Z717,Z717⟩,⟨(R Z1656 u88 88),(R Z5694 u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6584 u44 44),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3745,(R Z7250 u82 82),Z3745,Z3745⟩⟩,⟨⟨Z970,(R (R (R Z4950 u22 22) u76 76) u124 124),Z970,Z970⟩,⟨(R u118 (R u102 Z1970 102) 118),Z6007,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨Z2997,(R Z6752 u82 82),Z2997,Z2997⟩,⟨(R Z4040 u72 72),(R Z7551 u88 88),(R Z4040 u72 72),(R Z4040 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4108 u76 76) u112 112),(R Z7613 u44 44),(R u65 Z26 65)⟩,⟨Z1053,(R (R Z5045 u76 76) u124 124),Z1053,Z1053⟩,⟨(R u36 Z2036 36),Z6062,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z6799 u88 88),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R Z269 u38 38),Z4326,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1311 26),Z5236,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2185,(R Z6220 u82 82),Z2185,Z2185⟩,⟨Z3264,Z7008,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z557 79),(R Z4712 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1497,(R (R Z5404 u22 22) u112 112),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6463,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3572,Z7154,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z746 79),(R Z4837 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,(R Z5828 u112 112),Z1808,Z1808⟩,⟨(R u63 Z2815 63),Z6640,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3859,Z7331,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4148,Z7656,(R u1 Z45 1)⟩,⟨Z1141,(R Z5081 u22 22),Z1141,Z1141⟩,⟨Z2107,Z6107,Z2107,Z2107⟩,⟨Z3175,Z6832,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z346 79),(R Z4456 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1388,(R Z5312 u124 124),Z1388,Z1388⟩,⟨Z2241,Z6310,Z2241,Z2241⟩,⟨Z3318,(R Z7049 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4740 u72 72) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1534,(R Z5441 u124 124),Z1534,Z1534⟩,⟨(R u113 Z2534 113),Z6519,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3632,(R (R Z7204 u82 82) u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z763 15),(R Z4886 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1893 u38 38),(R Z5859 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2884 u52 52),(R Z6688 u44 44),(R Z2884 u52 52),(R Z2884 u52 52)⟩,⟨Z3882,(R Z7490 u88 88),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4224,Z7704,(R u65 Z126 65)⟩,⟨Z1201,Z5147,Z1201,Z1201⟩,⟨Z2141,Z6146,Z2141,Z2141⟩,⟨(R u118 Z3217 118),(R Z6887 u88 88),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u65 Z434 65),Z4504,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1406 26),(R Z5346 u22 22),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2345,(R Z6370 u88 88),Z2345,Z2345⟩,⟨Z3399,(R (R Z7090 u44 44) u88 88),Z3399,Z3399⟩⟩,⟨⟨Z695,(R Z4769 u72 72),Z695,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5606 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),Z6566,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3684,(R Z7229 u82 82),Z3684,Z3684⟩⟩,⟨⟨Z941,(R Z4934 u76 76),Z941,Z941⟩,⟨(R u102 Z1957 102),Z5971,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2955 113),Z6732,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z4002 u72 72),(R Z7524 u88 88),(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4284 u22 22),(R Z7759 u44 44),(R (R Z191 u76 76) u100 100)⟩,⟨(R u26 Z1293 26),(R Z5195 u22 22),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2169,(R Z6190 u82 82),Z2169,Z2169⟩,⟨(R u63 Z3247 63),(R Z6952 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z503,Z4552,Z503,Z503⟩,⟨Z1447,(R (R Z5369 u22 22) u112 112),Z1447,Z1447⟩,⟨Z2380,Z6415,Z2380,Z2380⟩,⟨Z3488,Z7114,Z3488,Z3488⟩⟩,⟨⟨Z721,(R (R Z4794 u22 22) u72 72),Z721,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5733,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2739 113),Z6599,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3759,(R (R Z7260 u44 44) u82 82),Z3759,Z3759⟩⟩,⟨⟨Z975,(R Z4963 u76 76),Z975,Z975⟩,⟨Z1983,Z6015,Z1983,Z1983⟩,⟨(R (R Z3016 u90 90) u114 114),(R Z6757 u82 82),(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩,⟨(R Z4048 u72 72),(R (R Z7560 u44 44) u88 88),(R Z4048 u72 72),(R Z4048 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4064 u76 76),Z7581,(R u1 Z5 1)⟩,⟨Z984,(R (R Z4989 u76 76) u124 124),Z984,Z984⟩,⟨Z2013,Z6030,Z2013,Z2013⟩,⟨(R u63 Z3024 63),Z6767,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4298 u22 22) u112 112),Z7786,(R u1 Z201 1)⟩,⟨(R u26 Z1298 26),(R Z5203 u22 22),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2174,(R Z6199 u82 82),Z2174,Z2174⟩,⟨(R u127 Z3252 127),Z6971,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4648,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1470,(R Z5392 u22 22),Z1470,Z1470⟩,⟨(R u102 Z2391 102),(R Z6431 u44 44),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3498,Z7122,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z730 15),(R Z4800 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5743 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R u102 Z2782 102) 118),(R Z6612 u44 44),(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,⟨Z3764,(R Z7277 u82 82),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4120 u76 76),Z7629,(R u65 Z31 65)⟩,⟨Z1074,(R (R Z5054 u76 76) u124 124),Z1074,Z1074⟩,⟨(R u36 Z2047 36),Z6079,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z3128 63),Z6807,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4356 u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1357,(R Z5266 u124 124),Z1357,Z1357⟩,⟨Z2209,Z6246,Z2209,Z2209⟩,⟨(R u63 Z3269 63),(R Z7038 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4724 u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1504,(R (R Z5410 u22 22) u124 124),Z1504,Z1504⟩,⟨(R Z2479 u44 44),(R Z6476 u44 44),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3593,Z7169,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4855 u72 72) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1815 u100 100),(R Z5835 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2841 127),(R Z6656 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3864,(R Z7399 u88 88),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4178,Z7669,(R u65 Z68 65)⟩,⟨(R Z1177 u88 88),(R (R Z5086 u22 22) u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2113,Z6122,Z2113,Z2113⟩,⟨Z3200,Z6847,Z3200,Z3200⟩⟩,⟨⟨Z366,Z4466,Z366,Z366⟩,⟨Z1394,(R Z5320 u22 22),Z1394,Z1394⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R Z6332 u44 44),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124)⟩,⟨Z3325,(R Z7068 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z669,(R Z4751 u72 72),Z669,Z669⟩,⟨Z1546,(R Z5462 u124 124),Z1546,Z1546⟩,⟨(R (R u113 Z2540 113) u114 114),Z6538,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3642,(R (R Z7211 u82 82) u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4898 u72 72) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1900 102),Z5867,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u118 (R u116 Z2897 116) 118),(R Z6714 u82 82),(R u118 (R u116 Z2897 116) 118),(R u118 (R u116 Z2897 116) 118)⟩,⟨(R (R Z3976 u72 72) u76 76),(R Z7505 u88 88),(R (R Z3976 u72 72) u76 76),(R (R Z3976 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨Z139,Z4252,Z7722,Z139⟩,⟨Z1274,(R Z5174 u112 112),Z1274,Z1274⟩,⟨Z2146,Z6156,Z2146,Z2146⟩,⟨(R u118 Z3223 118),Z6900,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u65 Z452 65),Z4524,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1411,(R Z5351 u22 22),Z1411,Z1411⟩,⟨Z2352,(R (R Z6383 u44 44) u88 88),Z2352,Z2352⟩,⟨Z3445,Z7097,Z3445,Z3445⟩⟩,⟨⟨Z704,(R (R Z4780 u72 72) u112 112),Z704,Z704⟩,⟨Z1629,(R Z5641 u124 124),Z1629,Z1629⟩,⟨(R (R u116 (R (R Z2694 u100 100) u114 114) 116) u124 124),Z6574,(R (R u116 (R (R Z2694 u100 100) u114 114) 116) u124 124),(R (R u116 (R (R Z2694 u100 100) u114 114) 116) u124 124)⟩,⟨Z3701,(R Z7234 u82 82),Z3701,Z3701⟩⟩,⟨⟨Z952,(R (R Z4941 u22 22) u76 76),Z952,Z952⟩,⟨(R u102 Z1963 102),Z5983,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u26 Z2969 26),Z6741,(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨(R Z4024 u72 72),(R Z7532 u88 88),(R Z4024 u72 72),(R Z4024 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4078 u76 76),Z7590,(R u65 Z19 65)⟩,⟨(R u116 Z1016 116),(R (R Z5010 u76 76) u124 124),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2024,Z6039,Z2024,Z2024⟩,⟨(R u127 Z3057 127),(R Z6779 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4306 u22 22) u124 124),(R Z7823 u44 44),(R u65 Z225 65)⟩,⟨(R u26 Z1302 26),(R Z5207 u22 22),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2178,(R Z6207 u82 82),Z2178,Z2178⟩,⟨(R u127 Z3257 127),Z6981,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4680 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1480,(R Z5396 u22 22),Z1480,Z1480⟩,⟨Z2401,Z6446,Z2401,Z2401⟩,⟨Z3519,Z7133,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z737 15),(R Z4810 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1737 u38 38),(R Z5750 u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u118 (R u102 Z2793 102) 118),Z6627,(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩,⟨Z3827,(R Z7289 u82 82),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4130,Z7645,(R u1 Z38 1)⟩,⟨(R u118 Z1112 118),Z5070,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R Z2054 u38 38),Z6087,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z3153 127),Z6818,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4364 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1366,(R Z5296 u124 124),Z1366,Z1366⟩,⟨Z2224,(R Z6275 u44 44),Z2224,Z2224⟩,⟨(R u63 Z3273 63),(R Z7042 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z618,(R Z4732 u124 124),Z618,Z618⟩,⟨(R u26 Z1512 26),(R (R Z5414 u22 22) u112 112),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2514 49),Z6502,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3614,(R Z7181 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z755 79),(R Z4878 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1825 36),(R Z5843 u112 112),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2850 127),Z6670,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3874,Z7412,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4186,(R Z7681 u44 44),(R u1 Z91 1)⟩,⟨Z1188,(R Z5100 u124 124),Z1188,Z1188⟩,⟨Z2125,Z6130,Z2125,Z2125⟩,⟨Z3210,Z6862,Z3210,Z3210⟩⟩,⟨⟨Z377,Z4484,Z377,Z377⟩,⟨(R u26 Z1398 26),(R Z5324 u22 22),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2315,(R Z6350 u88 88),Z2315,Z2315⟩,⟨Z3373,(R Z7082 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z688,(R Z4757 u72 72),Z688,Z688⟩,⟨(R Z1551 u90 90),(R Z5503 u112 112),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2594,Z6544,Z2594,Z2594⟩,⟨Z3661,(R Z7217 u82 82),Z3661,Z3661⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4902 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,(R Z5935 u44 44),Z1911,Z1911⟩,⟨(R u49 Z2932 49),Z6720,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨(R Z3984 u72 72),(R Z7513 u88 88),(R Z3984 u72 72),(R Z3984 u72 72)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4264 u22 22),Z7740,(R u36 Z159 36)⟩,⟨(R Z1285 u90 90),Z5184,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2156,(R Z6170 u82 82),Z2156,Z2156⟩,⟨(R u63 Z3234 63),(R (R Z6912 u44 44) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z463,Z4536,Z463,Z463⟩,⟨Z1425,(R Z5360 u22 22),Z1425,Z1425⟩,⟨Z2360,(R Z6388 u88 88),Z2360,Z2360⟩,⟨Z3456,Z7106,Z3456,Z3456⟩⟩,⟨⟨Z714,(R (R Z4784 u22 22) u72 72),Z714,Z714⟩,⟨(R Z1653 u88 88),(R Z5652 u124 124),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R u116 (R (R Z2699 u100 100) u114 114) 116) u124 124),Z6580,(R (R u116 (R (R Z2699 u100 100) u114 114) 116) u124 124),(R (R u116 (R (R Z2699 u100 100) u114 114) 116) u124 124)⟩,⟨Z3733,(R Z7244 u82 82),Z3733,Z3733⟩⟩,⟨⟨Z966,(R (R Z4947 u22 22) u76 76),Z966,Z966⟩,⟨(R u118 (R u102 Z1967 102) 118),Z5999,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u26 Z2980 26),(R Z6748 u82 82),(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨(R (R Z4034 u72 72) u112 112),(R Z7546 u88 88),(R (R Z4034 u72 72) u112 112),(R (R Z4034 u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4100 u76 76),Z7604,(R u65 Z23 65)⟩,⟨(R Z1048 u22 22),(R (R Z5038 u76 76) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2029,Z6051,Z2029,Z2029⟩,⟨(R Z3093 u52 52),(R Z6795 u88 88),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u65 Z239 65),Z4318,(R Z7836 u44 44),(R u65 Z239 65)⟩,⟨(R u26 Z1306 26),Z5219,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2182,(R (R Z6216 u44 44) u82 82),Z2182,Z2182⟩,⟨(R u127 Z3261 127),Z6994,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4704 u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1494,(R Z5400 u22 22),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6455,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3547,(R Z7147 u44 44),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4834 u72 72) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1770 36),(R Z5819 u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u118 (R Z2801 u114 114) 118),(R Z6636 u44 44),(R u118 (R Z2801 u114 114) 118),(R u118 (R Z2801 u114 114) 118)⟩,⟨Z3832,(R (R Z7315 u44 44) u88 88),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4142,Z7653,(R u1 Z42 1)⟩,⟨Z1130,(R Z5076 u22 22),Z1130,Z1130⟩,⟨Z2084,(R Z6103 u82 82),Z2084,Z2084⟩,⟨(R u127 Z3164 127),Z6828,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4428,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1375,(R (R Z5308 u112 112) u124 124),Z1375,Z1375⟩,⟨Z2237,Z6291,Z2237,Z2237⟩,⟨(R u127 Z3299 127),(R Z7046 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z643,(R (R Z4736 u72 72) u76 76),Z643,Z643⟩,⟨Z1528,Z5432,Z1528,Z1528⟩,⟨(R u113 Z2531 113),(R Z6514 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3618,(R Z7194 u82 82),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z760 15),(R Z4882 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z5849 u112 112),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R (R Z2880 u52 52) u54 54),(R Z6676 u44 44),(R (R Z2880 u52 52) u54 54),(R (R Z2880 u52 52) u54 54)⟩,⟨Z3879,Z7460,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4204,(R Z7692 u44 44),(R u65 Z116 65)⟩,⟨Z1192,Z5137,Z1192,Z1192⟩,⟨Z2134,Z6139,Z2134,Z2134⟩,⟨(R u118 Z3214 118),(R Z6869 u44 44),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4498 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1403,(R Z5341 u22 22),Z1403,Z1403⟩,⟨Z2342,(R Z6359 u88 88),Z2342,Z2342⟩,⟨Z3394,(R Z7086 u88 88),Z3394,Z3394⟩⟩,⟨⟨Z692,(R (R Z4766 u72 72) u124 124),Z692,Z692⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5507,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6552 u44 44),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3668,(R Z7223 u82 82),Z3668,Z3668⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4921 u22 22) u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u118 (R u102 Z1953 102) 118),(R Z5962 u82 82),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R u113 Z2947 113),Z6727,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨(R Z3992 u72 72),(R Z7518 u88 88),(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4270 u22 22),(R Z7754 u44 44),(R (R Z188 u72 72) u76 76)⟩,⟨(R u26 Z1290 26),(R Z5190 u124 124),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2165,(R Z6182 u82 82),Z2165,Z2165⟩,⟨(R u63 Z3241 63),(R Z6946 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4546 u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5366 u22 22),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R Z2369 u38 38),Z6408,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3463,Z7110,Z3463,Z3463⟩⟩,⟨⟨Z718,(R (R Z4791 u22 22) u72 72),Z718,Z718⟩,⟨(R Z1657 u88 88),(R Z5700 u124 124),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6587,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3746,(R (R Z7252 u44 44) u82 82),Z3746,Z3746⟩⟩,⟨⟨Z971,(R (R Z4951 u22 22) u76 76),Z971,Z971⟩,⟨(R u102 Z1972 102),(R Z6010 u44 44),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R (R Z3012 u114 114) u124 124),(R Z6753 u82 82),(R (R Z3012 u114 114) u124 124),(R (R Z3012 u114 114) u124 124)⟩,⟨(R (R Z4042 u72 72) u124 124),(R Z7553 u88 88),(R (R Z4042 u72 72) u124 124),(R (R Z4042 u72 72) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4110 u76 76),Z7614,(R u65 Z27 65)⟩,⟨Z1057,(R (R Z5047 u76 76) u112 112),Z1057,Z1057⟩,⟨(R u36 Z2037 36),Z6063,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z3097 u44 44) u52 52),(R (R Z6801 u44 44) u88 88),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4328,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1341,(R Z5245 u124 124),Z1341,Z1341⟩,⟨Z2187,(R Z6230 u82 82),Z2187,Z2187⟩,⟨(R u63 Z3265 63),(R Z7017 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4716 u112 112) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1499,(R Z5405 u22 22),Z1499,Z1499⟩,⟨(R Z2475 u44 44),Z6466,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3575,Z7157,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4845 u72 72) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,Z5831,Z1809,Z1809⟩,⟨(R u63 Z2826 63),Z6650,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3860,(R Z7338 u44 44),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4160,Z7659,(R u65 Z62 65)⟩,⟨Z1142,(R Z5082 u22 22),Z1142,Z1142⟩,⟨Z2108,Z6110,Z2108,Z2108⟩,⟨Z3177,(R Z6834 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R Z349 u72 72),Z4458,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1389,(R Z5314 u22 22),Z1389,Z1389⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z6322,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3320,(R Z7052 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4747 u72 72) u76 76) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1536,(R Z5450 u112 112),Z1536,Z1536⟩,⟨(R u113 Z2535 113),Z6530,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3635,(R (R Z7205 u82 82) u88 88),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z764 15),(R Z4888 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1894 u38 38),(R Z5860 u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2885 u52 52) u54 54),Z6698,(R (R Z2885 u52 52) u54 54),(R (R Z2885 u52 52) u54 54)⟩,⟨Z3883,(R Z7494 u88 88),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4232,Z7711,(R u65 Z127 65)⟩,⟨Z1202,Z5167,Z1202,Z1202⟩,⟨Z2142,Z6148,Z2142,Z2142⟩,⟨(R u118 Z3218 118),Z6889,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4506 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1407 26),(R Z5347 u22 22),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2347,(R Z6371 u88 88),Z2347,Z2347⟩,⟨Z3432,(R Z7091 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z696,(R Z4772 u72 72),Z696,Z696⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5607,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),Z6567,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3686,(R Z7230 u82 82),Z3686,Z3686⟩⟩,⟨⟨Z948,(R (R Z4935 u76 76) u124 124),Z948,Z948⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z5974 u88 88),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u113 Z2956 113),(R Z6734 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z4004 u72 72),(R Z7525 u88 88),(R Z4004 u72 72),(R Z4004 u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z4288 u22 22),(R Z7762 u44 44),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u26 Z1294 26),(R Z5197 u22 22),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2170,(R Z6192 u82 82),Z2170,Z2170⟩,⟨(R u127 Z3248 127),(R (R Z6954 u44 44) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4632,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1464,(R Z5370 u22 22),Z1464,Z1464⟩,⟨Z2381,Z6423,Z2381,Z2381⟩,⟨Z3489,Z7117,Z3489,Z3489⟩⟩,⟨⟨Z722,(R (R (R Z4795 u22 22) u72 72) u112 112),Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5734 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2743 113),Z6603,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3760,(R Z7264 u82 82),Z3760,Z3760⟩⟩,⟨⟨Z976,(R (R Z4964 u76 76) u124 124),Z976,Z976⟩,⟨Z1989,Z6016,Z1989,Z1989⟩,⟨(R (R (R Z3017 u90 90) u114 114) u124 124),(R (R Z6759 u44 44) u82 82),(R (R (R Z3017 u90 90) u114 114) u124 124),(R (R (R Z3017 u90 90) u114 114) u124 124)⟩,⟨(R Z4052 u76 76),(R Z7563 u88 88),(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4070 u76 76),(R Z7583 u44 44),(R u1 Z8 1)⟩,⟨Z987,(R (R Z5000 u76 76) u124 124),Z987,Z987⟩,⟨Z2015,Z6031,Z2015,Z2015⟩,⟨(R u63 Z3025 63),Z6772,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4300 u22 22) u112 112),Z7793,(R u1 Z212 1)⟩,⟨(R u26 Z1299 26),(R (R Z5204 u22 22) u112 112),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2175,(R Z6202 u82 82),Z2175,Z2175⟩,⟨(R u127 Z3253 127),Z6973,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4658 u112 112),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1471,(R (R Z5393 u22 22) u112 112),Z1471,Z1471⟩,⟨(R u102 Z2392 102),(R Z6432 u44 44),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3500,Z7124,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z731 15),(R Z4802 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5746,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 Z2783 118),Z6615,(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3774,(R (R Z7278 u44 44) u82 82),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4124,(R Z7638 u44 44),(R u65 Z32 65)⟩,⟨Z1075,(R (R Z5056 u76 76) u124 124),Z1075,Z1075⟩,⟨(R u36 Z2048 36),(R Z6082 u44 44),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z3140 63),Z6811,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u102 Z291 102),Z4358,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1362,Z5287,Z1362,Z1362⟩,⟨(R Z2212 u44 44),Z6248,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3270 63),(R (R Z7039 u82 82) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4726,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u26 Z1506 26),(R Z5411 u22 22),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2509 49),Z6490,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3595,(R (R Z7174 u82 82) u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z752 79),(R Z4856 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1817,Z5838,Z1817,Z1817⟩,⟨(R u127 Z2846 127),Z6658,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3866,(R Z7400 u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4180,Z7672,(R u65 Z70 65)⟩,⟨(R Z1179 u88 88),(R Z5087 u22 22),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2115,Z6126,Z2115,Z2115⟩,⟨(R Z3201 u54 54),(R Z6851 u44 44),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z369,Z4468,Z369,Z369⟩,⟨(R u26 Z1395 26),(R Z5321 u22 22),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),Z6335,(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124)⟩,⟨Z3326,Z7069,Z3326,Z3326⟩⟩,⟨⟨Z671,(R (R Z4752 u22 22) u72 72),Z671,Z671⟩,⟨(R Z1547 u90 90),Z5463,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2549 49),Z6539,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3644,(R (R Z7214 u82 82) u88 88),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4899 u72 72) u112 112) u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1901 102),(R (R Z5869 u112 112) u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u116 Z2902 116),(R Z6717 u88 88),(R u116 Z2902 116),(R u116 Z2902 116)⟩,⟨(R Z3978 u72 72),(R (R Z7507 u44 44) u88 88),(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨Z141,(R Z4254 u22 22),(R Z7726 u44 44),Z141⟩,⟨Z1277,Z5177,Z1277,Z1277⟩,⟨Z2153,Z6166,Z2153,Z2153⟩,⟨Z3226,(R (R Z6903 u82 82) u88 88),Z3226,Z3226⟩⟩,⟨⟨Z455,Z4528,Z455,Z455⟩,⟨Z1412,(R Z5352 u22 22),Z1412,Z1412⟩,⟨Z2354,(R (R Z6384 u44 44) u88 88),Z2354,Z2354⟩,⟨Z3451,Z7098,Z3451,Z3451⟩⟩,⟨⟨Z707,(R Z4781 u72 72),Z707,Z707⟩,⟨Z1630,(R Z5643 u112 112),Z1630,Z1630⟩,⟨(R (R u116 (R Z2695 u114 114) 116) u124 124),Z6575,(R (R u116 (R Z2695 u114 114) 116) u124 124),(R (R u116 (R Z2695 u114 114) 116) u124 124)⟩,⟨Z3703,(R Z7237 u82 82),Z3703,Z3703⟩⟩,⟨⟨Z960,(R (R Z4944 u22 22) u76 76),Z960,Z960⟩,⟨(R u118 (R u102 Z1964 102) 118),Z5990,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨Z2976,(R Z6743 u44 44),Z2976,Z2976⟩,⟨(R Z4026 u72 72),(R (R Z7534 u44 44) u88 88),(R Z4026 u72 72),(R Z4026 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4080 u76 76),(R Z7592 u44 44),(R u65 Z20 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5032 u76 76) u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2025,Z6043,Z2025,Z2025⟩,⟨(R u127 Z3061 127),(R Z6788 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4308 u22 22) u124 124),(R Z7826 u44 44),(R u65 Z226 65)⟩,⟨(R u26 Z1303 26),Z5210,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2179,(R Z6208 u82 82),Z2179,Z2179⟩,⟨(R u127 Z3258 127),Z6985,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4694 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1481,(R Z5397 u22 22),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6448,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3524,Z7136,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4811 u72 72) u124 124),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1756 102),Z5751,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u118 Z2794 118),Z6631,(R u118 Z2794 118),(R u118 Z2794 118)⟩,⟨Z3829,(R Z7308 u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4132,(R Z7647 u44 44),(R u1 Z39 1)⟩,⟨(R u118 Z1122 118),(R Z5071 u124 124),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R u102 Z2059 102),Z6088,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z3154 127),Z6822,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4366,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1369,Z5298,Z1369,Z1369⟩,⟨Z2229,(R Z6276 u44 44),Z2229,Z2229⟩,⟨(R u63 Z3274 63),(R Z7043 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4733 u72 72) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1513 26),(R (R Z5415 u22 22) u124 124),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2518 49),Z6503,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3615,(R (R Z7183 u44 44) u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4879 u72 72) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1831 36),Z5844,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2852 127),Z6671,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3875,Z7443,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4188,Z7684,(R u1 Z92 1)⟩,⟨Z1189,Z5101,Z1189,Z1189⟩,⟨Z2130,Z6131,Z2130,Z2130⟩,⟨(R u118 Z3211 118),(R Z6864 u44 44),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z378,Z4488,Z378,Z378⟩,⟨Z1400,(R (R Z5325 u22 22) u124 124),Z1400,Z1400⟩,⟨Z2318,(R Z6354 u88 88),Z2318,Z2318⟩,⟨Z3375,(R Z7083 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z689,(R Z4760 u72 72),Z689,Z689⟩,⟨(R Z1552 u90 90),(R (R Z5504 u112 112) u124 124),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2610 49),Z6547,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3663,(R Z7218 u82 82),Z3663,Z3663⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4903 u72 72) u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1923,Z5954,Z1923,Z1923⟩,⟨(R u113 Z2940 113),Z6721,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨(R (R Z3986 u22 22) u72 72),(R Z7514 u88 88),(R (R Z3986 u22 22) u72 72),(R (R Z3986 u22 22) u72 72)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4266 u22 22),Z7748,(R u36 Z160 36)⟩,⟨(R Z1286 u90 90),Z5186,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2159 u44 44),(R Z6174 u82 82),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3235 63),(R Z6927 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4538 u112 112),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5361 u22 22) u124 124),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2361,(R Z6398 u88 88),Z2361,Z2361⟩,⟨Z3458,Z7107,Z3458,Z3458⟩⟩,⟨⟨Z715,(R (R Z4786 u22 22) u72 72),Z715,Z715⟩,⟨(R Z1654 u88 88),Z5662,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2700,(R Z6582 u44 44),Z2700,Z2700⟩,⟨Z3739,(R Z7247 u82 82),Z3739,Z3739⟩⟩,⟨⟨Z967,(R (R (R Z4948 u22 22) u76 76) u112 112),Z967,Z967⟩,⟨(R u102 Z1968 102),Z6002,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u26 Z2981 26),(R (R Z6750 u82 82) u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨(R (R Z4036 u72 72) u112 112),(R (R Z7547 u44 44) u88 88),(R (R Z4036 u72 72) u112 112),(R (R Z4036 u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4104 u76 76),Z7608,(R u65 Z24 65)⟩,⟨Z1051,(R (R Z5040 u76 76) u124 124),Z1051,Z1051⟩,⟨Z2030,Z6055,Z2030,Z2030⟩,⟨(R Z3094 u44 44),(R Z6796 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z244,Z4320,Z7839,Z244⟩,⟨(R u26 Z1307 26),(R Z5220 u124 124),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2183,(R Z6218 u82 82),Z2183,Z2183⟩,⟨(R u127 Z3262 127),Z7000,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4708,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1495,(R (R Z5401 u22 22) u124 124),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6458,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3564,Z7151,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z744 79),(R Z4835 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1772 36),Z5822,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2806,Z6638,Z2806,Z2806⟩,⟨Z3854,(R Z7319 u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4144,Z7654,(R u1 Z43 1)⟩,⟨Z1132,(R Z5077 u22 22),Z1132,Z1132⟩,⟨Z2104,(R Z6104 u82 82),Z2104,Z2104⟩,⟨(R u127 Z3165 127),Z6829,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4452,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1376,(R Z5310 u124 124),Z1376,Z1376⟩,⟨Z2238,(R Z6294 u88 88),Z2238,Z2238⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z7047 u82 82),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4738 u72 72) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1529,(R Z5439 u112 112),Z1529,Z1529⟩,⟨(R u113 Z2532 113),(R Z6516 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3619,(R (R Z7202 u82 82) u88 88),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z761 15),(R Z4884 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,(R Z5853 u112 112),Z1871,Z1871⟩,⟨(R (R Z2882 u52 52) u54 54),(R Z6686 u44 44),(R (R Z2882 u52 52) u54 54),(R (R Z2882 u52 52) u54 54)⟩,⟨Z3880,(R Z7469 u44 44),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4208,Z7698,(R u65 Z117 65)⟩,⟨Z1199,Z5143,Z1199,Z1199⟩,⟨Z2135,Z6142,Z2135,Z2135⟩,⟨Z3215,(R Z6877 u44 44),Z3215,Z3215⟩⟩,⟨⟨(R u1 Z415 1),(R Z4500 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1404,(R Z5344 u22 22),Z1404,Z1404⟩,⟨Z2343,(R Z6362 u88 88),Z2343,Z2343⟩,⟨Z3395,(R Z7087 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z693,(R Z4767 u72 72),Z693,Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5604 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6555,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3670,(R Z7226 u82 82),Z3670,Z3670⟩⟩,⟨⟨Z917,(R Z4924 u76 76),Z917,Z917⟩,⟨(R u102 Z1955 102),(R Z5963 u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2952 113),Z6730,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨(R Z3998 u72 72),(R Z7521 u88 88),(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4271 u22 22),Z7755,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u26 Z1291 26),Z5191,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2166,(R Z6184 u82 82),Z2166,Z2166⟩,⟨(R u63 Z3242 63),(R Z6947 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4548 u124 124),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z5367 u22 22),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R Z2370 u38 38),Z6410,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3465,Z7111,Z3465,Z3465⟩⟩,⟨⟨Z719,(R (R Z4792 u22 22) u72 72),Z719,Z719⟩,⟨Z1659,(R Z5704 u112 112),Z1659,Z1659⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6588,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3756,(R Z7256 u82 82),Z3756,Z3756⟩⟩,⟨⟨Z972,(R Z4953 u76 76),Z972,Z972⟩,⟨Z1977,(R Z6011 u44 44),Z1977,Z1977⟩,⟨(R (R (R Z3013 u90 90) u114 114) u124 124),(R Z6754 u82 82),(R (R (R Z3013 u90 90) u114 114) u124 124),(R (R (R Z3013 u90 90) u114 114) u124 124)⟩,⟨(R (R Z4044 u72 72) u124 124),(R Z7556 u88 88),(R (R Z4044 u72 72) u124 124),(R (R Z4044 u72 72) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4114 u76 76) u124 124),Z7617,(R u65 Z28 65)⟩,⟨Z1070,(R (R Z5049 u76 76) u124 124),Z1070,Z1070⟩,⟨Z2038,Z6067,Z2038,Z2038⟩,⟨Z3124,(R Z6802 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4348,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1343,Z5255,Z1343,Z1343⟩,⟨Z2188,(R Z6231 u82 82),Z2188,Z2188⟩,⟨(R u63 Z3266 63),Z7018,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z579,(R Z4718 u112 112),Z579,Z579⟩,⟨Z1500,(R (R Z5406 u22 22) u124 124),Z1500,Z1500⟩,⟨(R Z2476 u44 44),Z6467,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3579,Z7159,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z748 79),(R Z4846 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1812 u100 100),(R Z5832 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2834 127),Z6651,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3861,Z7352,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4168,(R Z7662 u44 44),(R u65 Z63 65)⟩,⟨Z1171,(R Z5083 u22 22),Z1171,Z1171⟩,⟨Z2109,(R Z6114 u88 88),Z2109,Z2109⟩,⟨Z3196,Z6835,Z3196,Z3196⟩⟩,⟨⟨Z356,Z4460,Z356,Z356⟩,⟨Z1390,(R Z5315 u22 22),Z1390,Z1390⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6323,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3321,Z7055,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4748 u72 72) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1540,Z5457,Z1540,Z1540⟩,⟨(R u113 Z2537 113),Z6532,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3637,(R (R Z7207 u82 82) u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4890 u72 72) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1896 u38 38),(R Z5863 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u118 (R u116 Z2886 116) 118),Z6699,(R u118 (R u116 Z2886 116) 118),(R u118 (R u116 Z2886 116) 118)⟩,⟨Z3885,(R Z7500 u88 88),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4240 u112 112),(R Z7713 u44 44),(R u65 Z128 65)⟩,⟨(R Z1205 u22 22),(R Z5168 u112 112),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2143,(R Z6150 u44 44),Z2143,Z2143⟩,⟨(R u118 Z3220 118),Z6890,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4508 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1408 26),(R (R Z5348 u22 22) u112 112),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2348,(R Z6374 u88 88),Z2348,Z2348⟩,⟨Z3433,(R Z7094 u88 88),Z3433,Z3433⟩⟩,⟨⟨Z697,(R Z4773 u72 72),Z697,Z697⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5628 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),Z6568,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3690,(R Z7231 u82 82),Z3690,Z3690⟩⟩,⟨⟨Z949,(R (R Z4937 u22 22) u76 76),Z949,Z949⟩,⟨(R u102 Z1959 102),(R Z5975 u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2958 113),Z6735,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R Z4006 u72 72),(R (R Z7526 u44 44) u88 88),(R Z4006 u72 72),(R Z4006 u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R Z4292 u22 22),Z7765,(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u26 Z1295 26),(R Z5200 u22 22),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2171,(R Z6194 u82 82),Z2171,Z2171⟩,⟨(R u127 Z3249 127),(R Z6955 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4634 u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1465,(R (R Z5371 u22 22) u124 124),Z1465,Z1465⟩,⟨(R u102 Z2382 102),Z6424,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3491,Z7118,Z3491,Z3491⟩⟩,⟨⟨Z723,(R (R Z4796 u22 22) u72 72),Z723,Z723⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5735,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2744 113),Z6604,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3761,(R (R Z7267 u44 44) u82 82),Z3761,Z3761⟩⟩,⟨⟨Z978,(R Z4980 u76 76),Z978,Z978⟩,⟨Z2001,Z6025,Z2001,Z2001⟩,⟨Z3018,(R Z6760 u82 82),Z3018,Z3018⟩,⟨(R (R Z4058 u22 22) u76 76),Z7567,(R (R Z4058 u22 22) u76 76),(R (R Z4058 u22 22) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4072 u76 76),Z7584,(R u1 Z12 1)⟩,⟨(R u116 Z1005 116),(R (R Z5008 u76 76) u112 112),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2016,(R Z6034 u82 82),Z2016,Z2016⟩,⟨(R u63 Z3037 63),(R Z6774 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4302 u22 22),(R Z7798 u44 44),(R u1 Z213 1)⟩,⟨(R u26 Z1300 26),(R Z5205 u22 22),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2176,(R Z6203 u82 82),Z2176,Z2176⟩,⟨(R u127 Z3254 127),(R Z6977 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z512,Z4676,Z512,Z512⟩,⟨Z1473,(R Z5394 u22 22),Z1473,Z1473⟩,⟨(R u102 Z2394 102),Z6434,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3505,Z7127,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z732 15),(R Z4806 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1712,(R Z5747 u112 112),Z1712,Z1712⟩,⟨(R u118 (R u102 Z2787 102) 118),Z6616,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,⟨Z3823,(R (R Z7283 u44 44) u82 82),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4126 u22 22),Z7639,(R u65 Z34 65)⟩,⟨Z1110,(R Z5057 u22 22),Z1110,Z1110⟩,⟨(R u36 Z2049 36),(R Z6083 u44 44),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z3151 127),(R Z6813 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u102 Z293 102),Z4360,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1363,(R Z5288 u112 112),Z1363,Z1363⟩,⟨Z2217,Z6255,Z2217,Z2217⟩,⟨(R u63 Z3271 63),(R Z7040 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4728,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u26 Z1507 26),(R (R Z5412 u22 22) u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2510 49),Z6494,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3596,(R Z7176 u82 82),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4857 u72 72) u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1819 36),(R Z5839 u112 112),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u127 Z2847 127),Z6659,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3868,(R Z7404 u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4182 u124 124),(R Z7673 u44 44),(R Z87 u82 82)⟩,⟨(R Z1180 u88 88),Z5091,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2116,Z6127,Z2116,Z2116⟩,⟨(R Z3203 u54 54),Z6855,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z372,Z4470,Z372,Z372⟩,⟨(R u26 Z1396 26),(R Z5322 u22 22),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2295,Z6336,Z2295,Z2295⟩,⟨Z3352,Z7071,Z3352,Z3352⟩⟩,⟨⟨Z680,(R Z4753 u72 72),Z680,Z680⟩,⟨(R Z1548 u90 90),(R Z5484 u112 112),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2550 49),Z6542,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3654,(R Z7215 u82 82),Z3654,Z3654⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4900 u72 72) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1905 102),(R Z5870 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2912,Z6718,Z2912,Z2912⟩,⟨(R Z3980 u72 72),(R Z7508 u88 88),(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨Z146,(R Z4256 u22 22),Z7729,Z146⟩,⟨(R Z1282 u90 90),(R Z5179 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2154,Z6167,Z2154,Z2154⟩,⟨(R u63 Z3232 63),(R Z6905 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z459,Z4530,Z459,Z459⟩,⟨Z1413,(R Z5356 u22 22),Z1413,Z1413⟩,⟨Z2355,(R Z6386 u88 88),Z2355,Z2355⟩,⟨Z3452,Z7100,Z3452,Z3452⟩⟩,⟨⟨Z708,(R (R Z4782 u72 72) u124 124),Z708,Z708⟩,⟨Z1631,(R (R Z5648 u112 112) u124 124),Z1631,Z1631⟩,⟨(R u116 (R (R Z2696 u100 100) u114 114) 116),Z6576,(R u116 (R (R Z2696 u100 100) u114 114) 116),(R u116 (R (R Z2696 u100 100) u114 114) 116)⟩,⟨Z3710,(R Z7241 u82 82),Z3710,Z3710⟩⟩,⟨⟨Z964,(R (R Z4945 u22 22) u76 76),Z964,Z964⟩,⟨(R u102 Z1965 102),Z5991,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2977,Z6744,Z2977,Z2977⟩,⟨(R Z4028 u72 72),(R Z7538 u88 88),(R Z4028 u72 72),(R Z4028 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4092 u76 76),Z7596,(R u65 Z21 65)⟩,⟨Z1023,(R (R Z5034 u76 76) u124 124),Z1023,Z1023⟩,⟨Z2027,(R Z6046 u88 88),Z2027,Z2027⟩,⟨(R u127 Z3062 127),(R Z6793 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4310 u22 22),Z7829,(R u65 Z232 65)⟩,⟨(R u26 Z1304 26),Z5211,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2180,(R Z6210 u82 82),Z2180,Z2180⟩,⟨(R u127 Z3259 127),(R Z6987 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4696 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1482,(R Z5398 u22 22),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6450,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3525,(R Z7140 u44 44),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z741 15),(R Z4812 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5752 u124 124),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u118 (R u102 Z2795 102) 118),Z6632,(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩,⟨Z3830,(R Z7309 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4138,Z7648,(R u1 Z40 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5073 u22 22),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),Z6099,(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨(R u127 Z3162 127),(R Z6824 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4424,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1370,Z5304,Z1370,Z1370⟩,⟨Z2230,Z6280,Z2230,Z2230⟩,⟨(R u127 Z3292 127),(R Z7044 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4734 u72 72) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1516,(R Z5416 u22 22),Z1516,Z1516⟩,⟨(R u49 Z2524 49),Z6506,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3616,(R Z7184 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z758,(R Z4880 u72 72),Z758,Z758⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z5846,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨Z2855,Z6672,Z2855,Z2855⟩,⟨Z3876,(R Z7448 u44 44),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4190 u22 22),Z7688,(R u1 Z104 1)⟩,⟨Z1190,Z5127,Z1190,Z1190⟩,⟨Z2131,Z6132,Z2131,Z2131⟩,⟨(R u118 Z3212 118),Z6865,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z406,Z4492,Z406,Z406⟩,⟨Z1401,(R Z5326 u22 22),Z1401,Z1401⟩,⟨Z2321,(R Z6355 u88 88),Z2321,Z2321⟩,⟨Z3378,(R Z7084 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z690,(R (R Z4764 u72 72) u112 112),Z690,Z690⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5505 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6548,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3665,(R Z7220 u82 82),Z3665,Z3665⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4905 u22 22) u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1951 102),Z5955,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2943 113),Z6724,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨(R (R Z3988 u22 22) u72 72),(R Z7515 u88 88),(R (R Z3988 u22 22) u72 72),(R (R Z3988 u22 22) u72 72)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4268 u22 22),(R Z7749 u44 44),(R u36 Z161 36)⟩,⟨Z1287,(R Z5187 u112 112),Z1287,Z1287⟩,⟨Z2163,(R (R Z6178 u82 82) u88 88),Z2163,Z2163⟩,⟨(R u63 Z3237 63),(R Z6932 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z472,(R Z4540 u112 112),Z472,Z472⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5362 u22 22),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2364,Z6402,Z2364,Z2364⟩,⟨Z3460,Z7108,Z3460,Z3460⟩⟩,⟨⟨Z716,(R (R Z4787 u22 22) u72 72),Z716,Z716⟩,⟨Z1655,(R Z5689 u112 112),Z1655,Z1655⟩,⟨(R u49 Z2719 49),(R Z6583 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3742,(R Z7248 u82 82),Z3742,Z3742⟩⟩,⟨⟨Z969,(R (R Z4949 u22 22) u76 76),Z969,Z969⟩,⟨(R u118 (R u102 Z1969 102) 118),Z6003,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u26 Z2984 26),(R Z6751 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨(R Z4038 u72 72),(R Z7548 u88 88),(R Z4038 u72 72),(R Z4038 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4106 u76 76) u112 112),Z7611,(R u65 Z25 65)⟩,⟨Z1052,(R Z5041 u76 76),Z1052,Z1052⟩,⟨(R u36 Z2035 36),Z6058,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z6797 u88 88),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨Z247,Z4322,(R Z7845 u44 44),Z247⟩,⟨(R u26 Z1308 26),Z5221,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2184,(R Z6219 u82 82),Z2184,Z2184⟩,⟨(R u127 Z3263 127),Z7002,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4710 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1496,(R Z5402 u22 22),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6460,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3566,(R Z7153 u44 44),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4836 u72 72) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1791,(R Z5824 u112 112),Z1791,Z1791⟩,⟨(R u63 Z2814 63),Z6639,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3858,Z7321,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4146,(R Z7655 u44 44),(R u1 Z44 1)⟩,⟨Z1133,(R Z5080 u22 22),Z1133,Z1133⟩,⟨Z2105,Z6106,Z2105,Z2105⟩,⟨(R u127 Z3166 127),Z6830,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4454 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1382,Z5311,Z1382,Z1382⟩,⟨Z2240,Z6306,Z2240,Z2240⟩,⟨Z3317,(R (R Z7048 u44 44) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4739 u72 72) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1530,Z5440,Z1530,Z1530⟩,⟨(R u113 Z2533 113),Z6518,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3620,(R (R Z7203 u82 82) u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4885 u72 72) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1892 u38 38),(R Z5857 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2883 u54 54),(R Z6687 u44 44),(R Z2883 u54 54),(R Z2883 u54 54)⟩,⟨Z3881,(R Z7489 u88 88),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4212,(R Z7700 u44 44),(R u65 Z118 65)⟩,⟨Z1200,Z5145,Z1200,Z1200⟩,⟨Z2136,Z6143,Z2136,Z2136⟩,⟨Z3216,(R Z6884 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u1 Z426 1),Z4502,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1405 26),(R Z5345 u22 22),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2344,(R Z6363 u88 88),Z2344,Z2344⟩,⟨Z3397,(R Z7088 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z694,(R (R Z4768 u22 22) u72 72),Z694,Z694⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5605,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),Z6556,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3680,(R Z7227 u82 82),Z3680,Z3680⟩⟩,⟨⟨Z940,(R Z4926 u76 76),Z940,Z940⟩,⟨(R u118 (R u102 Z1956 102) 118),Z5967,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u113 Z2953 113),(R Z6731 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R Z4000 u72 72),(R Z7522 u88 88),(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z4272 u22 22),Z7758,(R (R Z190 u72 72) u100 100)⟩,⟨(R u26 Z1292 26),(R Z5193 u22 22),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2168,(R Z6186 u82 82),Z2168,Z2168⟩,⟨(R u63 Z3244 63),(R Z6948 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z492,Z4550,Z492,Z492⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z5368 u22 22),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u102 Z2379 102),Z6412,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3467,(R Z7113 u44 44),Z3467,Z3467⟩⟩,⟨⟨Z720,(R (R Z4793 u22 22) u72 72),Z720,Z720⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5728 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6598,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3758,(R Z7258 u82 82),Z3758,Z3758⟩⟩,⟨⟨Z973,(R Z4955 u76 76),Z973,Z973⟩,⟨Z1978,(R Z6012 u44 44),Z1978,Z1978⟩,⟨(R (R (R Z3015 u90 90) u114 114) u124 124),(R Z6755 u82 82),(R (R (R Z3015 u90 90) u114 114) u124 124),(R (R (R Z3015 u90 90) u114 114) u124 124)⟩,⟨(R Z4046 u72 72),(R (R Z7557 u44 44) u88 88),(R Z4046 u72 72),(R Z4046 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4116 u76 76) u124 124),Z7622,(R u65 Z29 65)⟩,⟨Z1071,(R Z5050 u76 76),Z1071,Z1071⟩,⟨Z2039,Z6071,Z2039,Z2039⟩,⟨(R u63 Z3126 63),(R Z6805 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4350,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1355,(R Z5256 u124 124),Z1355,Z1355⟩,⟨Z2189,(R Z6232 u82 82),Z2189,Z2189⟩,⟨(R u63 Z3267 63),(R Z7030 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z586,(R Z4720 u112 112),Z586,Z586⟩,⟨(R u26 Z1501 26),(R (R Z5408 u22 22) u112 112),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2477 u44 44),Z6472,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3589,Z7162,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4847 u72 72) u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1813 u100 100),(R (R Z5833 u112 112) u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2837 127),Z6652,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3862,(R Z7357 u44 44),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4172,Z7666,(R u65 Z65 65)⟩,⟨Z1174,(R (R Z5084 u22 22) u112 112),Z1174,Z1174⟩,⟨Z2110,Z6118,Z2110,Z2110⟩,⟨(R Z3198 u54 54),Z6838,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z359,(R Z4462 u124 124),Z359,Z359⟩,⟨Z1392,(R Z5316 u22 22),Z1392,Z1392⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),(R Z6330 u44 44),(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,⟨Z3323,Z7057,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4749 u72 72) u76 76) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1541,(R Z5460 u112 112),Z1541,Z1541⟩,⟨(R u113 Z2538 113),Z6534,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3639,(R (R Z7208 u82 82) u88 88),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4894 u72 72) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1897,(R (R Z5864 u112 112) u124 124),Z1897,Z1897⟩,⟨(R u116 Z2891 116),Z6700,(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨Z3886,(R Z7501 u88 88),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4244,Z7714,(R u65 Z129 65)⟩,⟨Z1235,Z5171,Z1235,Z1235⟩,⟨Z2144,(R Z6152 u44 44),Z2144,Z2144⟩,⟨(R u118 Z3221 118),Z6894,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u65 Z441 65),Z4510,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1409 26),(R Z5349 u22 22),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2349,(R Z6375 u88 88),Z2349,Z2349⟩,⟨Z3434,Z7095,Z3434,Z3434⟩⟩,⟨⟨Z702,(R Z4776 u72 72),Z702,Z702⟩,⟨Z1606,(R Z5634 u112 112),Z1606,Z1606⟩,⟨(R u113 Z2636 113),Z6571,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3697,(R Z7232 u82 82),Z3697,Z3697⟩⟩,⟨⟨Z950,(R (R Z4939 u22 22) u76 76),Z950,Z950⟩,⟨(R u118 (R u102 Z1960 102) 118),Z5980,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨Z2961,Z6736,Z2961,Z2961⟩,⟨(R Z4008 u72 72),(R Z7527 u88 88),(R Z4008 u72 72),(R Z4008 u72 72)⟩⟩⟩,⟨⟨⟨Z194,(R Z4296 u22 22),(R Z7777 u44 44),Z194⟩,⟨(R u26 Z1296 26),(R Z5201 u22 22),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2172,(R Z6195 u82 82),Z2172,Z2172⟩,⟨(R u127 Z3250 127),Z6959,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4636 u112 112),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1468,(R Z5372 u22 22),Z1468,Z1468⟩,⟨(R u102 Z2383 102),Z6426,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3495,Z7120,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4797 u22 22) u72 72) u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5737,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2745 113),Z6607,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3762,(R (R Z7273 u44 44) u82 82),Z3762,Z3762⟩⟩,⟨⟨Z981,(R (R Z4987 u76 76) u112 112),Z981,Z981⟩,⟨Z2002,Z6026,Z2002,Z2002⟩,⟨(R u63 Z3019 63),(R Z6763 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨(R (R Z4060 u22 22) u76 76),Z7571,(R (R Z4060 u22 22) u76 76),(R (R Z4060 u22 22) u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25444 ok25444)
